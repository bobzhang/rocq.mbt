// Port of kernel/vmlambda.ml: the instance of the lambda IR (genlambda.mbt)
// used by the bytecode compiler, whose precomputed values are VM
// structured values together with their hash.
//
// Deviations:
// - The functor instances [Lambda = Genlambda.Make(Val)] and
//   [UnsharedLambda = Genlambda.Make(UnsharedVal)] are the records
//   [vm_lambda_val(share)] passed to [lambda_of_constr] (genlambda.mbt).
// - [lambda_of_constr ~share] is [vm_lambda_of_constr(share~, ...)]
//   ([lambda_of_constr] is Genlambda's here).
// - [block_table] (a weak [Hashset] upstream, whose entries die with their
//   block) is a strong table: a shared block lives as long as the program.
//   Its equality compares the fields as [==] does on OCaml values:
//   immediates ([VInt]) by value, the other values physically.
// - [Hashtbl.hash (i : int)] of [hash_block] is [i] itself (any hash will
//   do: it only indexes [block_table]).

///|
/// Vmlambda.lval: a structured value and its hash.
pub type VmLval = (Int32, Value)

///|
/// Vmlambda.lambda
pub type VmLambda = Lambda[(Int32, Value)]

///|
/// Vmlambda.get_lval
pub fn get_lval(v : (Int32, Value)) -> Value {
  v.1
}

///|
/// Vmlambda.is_value
fn vml_is_value(lc : Lambda[(Int32, Value)]) -> Bool {
  match lc.node {
    Lval(_) | Lint(_) | Luint(_) | Lfloat(_) | Lstring(_) => true
    _ => false
  }
}

///|
/// Vmlambda.get_value
fn vml_get_value(lc : Lambda[(Int32, Value)]) -> Value {
  match lc.node {
    Luint(i) => val_of_uint(i)
    Lval((_, v)) => v
    Lint(i) => val_of_int(i)
    Lfloat(f) => val_of_float(f)
    Lstring(s) => val_of_string(s)
    _ => abort("Vmlambda.get_value")
  }
}

///|
/// Vmlambda.hash_block
fn vml_hash_block(tag : Int32, args : Array[Lambda[(Int32, Value)]]) -> Int32 {
  let mut accu = 0
  for v in args {
    let h = match v.node {
      Luint(i) => uint63_hash(i)
      Lint(i) => i
      Lfloat(f) => float64_hash(f)
      Lstring(s) => pstring_hash(s)
      Lval((h, _)) => h
      _ => abort("Vmlambda.hash_block")
    }
    accu = @clib.Combine::combine(accu, h)
  }
  @clib.Combine::combine(tag, accu)
}

///|
/// [==] on the fields of a block (see the header). Upstream's float and
/// string values are the (hash-consed) OCaml values themselves, so [==] can
/// identify them; here [val_of_float]/[val_of_string] allocate a fresh
/// [VFloat]/[VString] wrapper on every call, so they are compared by value
/// (bitwise for floats, so that 0.0/-0.0 and NaN payloads are never
/// merged). Comparing them physically would never share a block holding a
/// float or a string, and [vml_block_table] would grow without bound.
fn vml_field_eq(v1 : Value, v2 : Value) -> Bool {
  match (v1, v2) {
    (VInt(a), VInt(b)) => a == b
    (VFloat(a), VFloat(b)) =>
      a.reinterpret_as_int64() == b.reinterpret_as_int64()
    (VString(a), VString(b)) => pstring_equal(a, b)
    _ => physical_equal(v1, v2)
  }
}

///|
/// Vmlambda.HashBlock.eq: same tag, same size, physically equal fields.
fn vml_block_eq(v1 : Value, v2 : Value) -> Bool {
  match (v1, v2) {
    (VBlock(t1, f1), VBlock(t2, f2)) => {
      if t1 != t2 || f1.length() != f2.length() {
        return false
      }
      for i in 0..<f1.length() {
        if !vml_field_eq(f1[i], f2[i]) {
          return false
        }
      }
      true
    }
    _ => physical_equal(v1, v2)
  }
}

///|
/// Vmlambda.block_table (buckets indexed by the hash).
let vml_block_table : @hashmap.HashMap[Int32, Array[Value]] = @hashmap.HashMap(
  [],
  capacity=97,
)

///|
/// HashsetBlock.repr h block block_table
fn vml_block_repr(h : Int32, block : Value) -> Value {
  match vml_block_table.get(h) {
    Some(bucket) => {
      for v in bucket {
        if vml_block_eq(v, block) {
          return v
        }
      }
      bucket.push(block)
      block
    }
    None => {
      vml_block_table.set(h, [block])
      block
    }
  }
}

///|
/// Vmlambda.as_value: the structured value of the block [tag] with fields
/// [args], when they are all values (shared through [block_table] when
/// [share]).
pub fn as_value(
  share~ : Bool,
  tag : Int32,
  args : Array[Lambda[(Int32, Value)]],
) -> (Int32, Value)? {
  if args.iter().all(vml_is_value) {
    let h = vml_hash_block(tag, args)
    let vals = FixedArray::make(args.length(), crazy_val)
    for i, v in args {
      vals[i] = vml_get_value(v)
    }
    if tag < LAST_NON_CONSTANT_CONSTRUCTOR_TAG {
      let block = val_of_block(tag, vals)
      let block = if share { vml_block_repr(h, block) } else { block }
      Some((h, block))
    } else {
      let args = FixedArray::make(vals.length() + 1, crazy_val)
      args[0] = val_of_int(tag - LAST_NON_CONSTANT_CONSTRUCTOR_TAG)
      for i, v in vals {
        args[i + 1] = v
      }
      let block = val_of_block(LAST_NON_CONSTANT_CONSTRUCTOR_TAG, args)
      let block = if share { vml_block_repr(h, block) } else { block }
      Some((h, block))
    }
  } else {
    None
  }
}

///|
/// Vmlambda.Val.check_inductive (and UnsharedVal.check_inductive)
fn vml_check_inductive(
  ind : Inductive,
  mb : MutualInductiveBody,
) -> Unit raise CompileError {
  let p = mb.mind_packets[ind.idx]
  check_compilable_ind(
    name=p.mind_typename,
    mind_nb_args=p.mind_nb_args,
    mind_nb_constant=p.mind_nb_constant,
  )
}

///|
/// Vmlambda.Val (when [share]) and Vmlambda.UnsharedVal (otherwise).
pub fn vm_lambda_val(share : Bool) -> GenlambdaVal[(Int32, Value)] {
  {
    as_value: (tag, args) => as_value(share~, tag, args),
    check_inductive: (ind, mb) => vml_check_inductive(ind, mb),
  }
}

///|
/// The two instances of [vm_lambda_val], built once.
let vml_shared_val : GenlambdaVal[(Int32, Value)] = vm_lambda_val(true)

///|
let vml_unshared_val : GenlambdaVal[(Int32, Value)] = vm_lambda_val(false)

///|
/// Vmlambda.dump_lambda_flag, dump_lambda
let vmlambda_dump : (@lib.CDebugFlag, @lib.CDebugT) = @lib.CDebug::create_full(
  name="vmlambda",
) catch {
  _ => abort("CDebug.create vmlambda")
}

///|
/// Vmlambda.dump_lambda_flag
pub fn dump_lambda_flag() -> @lib.CDebugFlag {
  vmlambda_dump.0
}

///|
/// Vmlambda.lambda_of_constr: the optimized lambda term of a kernel term.
pub fn vm_lambda_of_constr(
  share~ : Bool,
  env : Env,
  sigma : GenlambdaEvars,
  c : Constr,
) -> Lambda[(Int32, Value)] raise {
  let lam = if share {
    lambda_of_constr(vml_shared_val, env, sigma, c)
  } else {
    lambda_of_constr(vml_unshared_val, env, sigma, c)
  }
  let lam = optimize(lam)
  (vmlambda_dump.1)(() => pp_lam(lam))
  lam
}
