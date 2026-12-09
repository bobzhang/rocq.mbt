// Port of kernel/primred.ml: registration of primitive types/inductives in
// the retroknowledge, and reduction of primitive operations.

///|
/// Primred.IncompatibleDeclarations: registering a primitive type (resp.
/// inductive) twice with different constants (resp. inductives).
pub suberror IncompatibleDeclarations {
  IncompatTypes(PrimType, Constant, Constant)
  IncompatInd(PrimInd, Inductive, Inductive)
}

///|
fn primred_check_same_types(
  typ : PrimType,
  c1 : Constant,
  c2 : Constant,
) -> Unit raise IncompatibleDeclarations {
  if c1 != c2 {
    raise IncompatTypes(typ, c1, c2)
  }
}

///|
fn primred_check_same_inds(
  ind : PrimInd,
  i1 : Inductive,
  i2 : Inductive,
) -> Unit raise IncompatibleDeclarations {
  if i1 != i2 {
    raise IncompatInd(ind, i1, i2)
  }
}

///|
fn primred_cstr(ind : Inductive, idx : Int32) -> Constructor {
  { ind, idx, }
}

///|
/// Primred.add_retroknowledge on the retroknowledge itself.
pub fn retroknowledge_add(
  retro : Retroknowledge,
  action : RetroAction,
) -> Retroknowledge raise IncompatibleDeclarations {
  match action {
    Register_type(typ, c) =>
      match typ {
        PT_int63 =>
          match retro.retro_int63 {
            None => { ..retro, retro_int63: Some(c), }
            Some(c_) => {
              primred_check_same_types(typ, c, c_)
              retro
            }
          }
        PT_float64 =>
          match retro.retro_float64 {
            None => { ..retro, retro_float64: Some(c), }
            Some(c_) => {
              primred_check_same_types(typ, c, c_)
              retro
            }
          }
        PT_string =>
          match retro.retro_string {
            None => { ..retro, retro_string: Some(c), }
            Some(c_) => {
              primred_check_same_types(typ, c, c_)
              retro
            }
          }
        PT_array =>
          match retro.retro_array {
            None => { ..retro, retro_array: Some(c), }
            Some(c_) => {
              primred_check_same_types(typ, c, c_)
              retro
            }
          }
      }
    Register_ind(pit, ind) =>
      match pit {
        PIT_bool => {
          let r = match retro.retro_bool {
            None => (primred_cstr(ind, 1), primred_cstr(ind, 2))
            Some(t) => {
              primred_check_same_inds(pit, ind, t.0.ind)
              t
            }
          }
          { ..retro, retro_bool: Some(r), }
        }
        PIT_carry => {
          let r = match retro.retro_carry {
            None => (primred_cstr(ind, 1), primred_cstr(ind, 2))
            Some(t) => {
              primred_check_same_inds(pit, ind, t.0.ind)
              t
            }
          }
          { ..retro, retro_carry: Some(r), }
        }
        PIT_pair => {
          let r = match retro.retro_pair {
            None => primred_cstr(ind, 1)
            Some(t) => {
              primred_check_same_inds(pit, ind, t.ind)
              t
            }
          }
          { ..retro, retro_pair: Some(r), }
        }
        PIT_cmp => {
          let r = match retro.retro_cmp {
            None =>
              (primred_cstr(ind, 1), primred_cstr(ind, 2), primred_cstr(ind, 3))
            Some(t) => {
              primred_check_same_inds(pit, ind, t.0.ind)
              t
            }
          }
          { ..retro, retro_cmp: Some(r), }
        }
        PIT_f_cmp => {
          let r = match retro.retro_f_cmp {
            None =>
              (
                primred_cstr(ind, 1),
                primred_cstr(ind, 2),
                primred_cstr(ind, 3),
                primred_cstr(ind, 4),
              )
            Some(t) => {
              primred_check_same_inds(pit, ind, t.0.ind)
              t
            }
          }
          { ..retro, retro_f_cmp: Some(r), }
        }
        PIT_f_class => {
          let r = match retro.retro_f_class {
            None => Array::makei(9, i => primred_cstr(ind, i + 1))
            Some(t) => {
              primred_check_same_inds(pit, ind, t[0].ind)
              t
            }
          }
          { ..retro, retro_f_class: Some(r), }
        }
      }
  }
}

///|
/// Primred.add_retroknowledge
pub fn add_retroknowledge(
  env : Env,
  action : RetroAction,
) -> Env raise IncompatibleDeclarations {
  env.set_retroknowledge(retroknowledge_add(env.retroknowledge, action))
}

///|
pub fn get_int_type(env : Env) -> Constant {
  match env.retroknowledge.retro_int63 {
    Some(c) => c
    None => abort("Reduction of primitive: int63 not registered")
  }
}

///|
pub fn get_float_type(env : Env) -> Constant {
  match env.retroknowledge.retro_float64 {
    Some(c) => c
    None => abort("Reduction of primitive: float64 not registered")
  }
}

///|
pub fn get_string_type(env : Env) -> Constant {
  match env.retroknowledge.retro_string {
    Some(c) => c
    None => abort("Reduction of primitive: string not registered")
  }
}

///|
/// Primred.get_cmp_type: the constant named like the comparison inductive.
pub fn get_cmp_type(env : Env) -> Constant {
  match env.retroknowledge.retro_cmp {
    Some((c, _, _)) => c.ind.mind
    None => abort("Reduction of primitive: comparison not registered")
  }
}

///|
pub fn get_bool_constructors(env : Env) -> (Constructor, Constructor) {
  match env.retroknowledge.retro_bool {
    Some(r) => r
    None => abort("Reduction of primitive: bool not registered")
  }
}

///|
pub fn get_carry_constructors(env : Env) -> (Constructor, Constructor) {
  match env.retroknowledge.retro_carry {
    Some(r) => r
    None => abort("Reduction of primitive: carry not registered")
  }
}

///|
pub fn get_pair_constructor(env : Env) -> Constructor {
  match env.retroknowledge.retro_pair {
    Some(c) => c
    None => abort("Reduction of primitive: pair not registered")
  }
}

///|
pub fn get_cmp_constructors(
  env : Env,
) -> (Constructor, Constructor, Constructor) {
  match env.retroknowledge.retro_cmp {
    Some(r) => r
    None => abort("Reduction of primitive: cmp not registered")
  }
}

///|
pub fn get_f_cmp_constructors(
  env : Env,
) -> (Constructor, Constructor, Constructor, Constructor) {
  match env.retroknowledge.retro_f_cmp {
    Some(r) => r
    None => abort("Reduction of primitive: fcmp not registered")
  }
}

///|
/// Primred.get_f_class_constructors: PNormal, NNormal, PSubn, NSubn, PZero,
/// NZero, PInf, NInf, NaN (in that order).
pub fn get_f_class_constructors(env : Env) -> Array[Constructor] {
  match env.retroknowledge.retro_f_class {
    Some(r) => r
    None => abort("Reduction of primitive: fclass not registered")
  }
}

///|
/// Primred.RedNativeEntries, as a record of closures. The OCaml [evd] is
/// captured by the closures, [lft] is an Int, and the [get_*] functions
/// return None where OCaml raises NativeDestKO.
pub(all) struct NativeEntries[E] {
  get_int : (E) -> Int64?
  get_float : (E) -> Double?
  get_string : (E) -> Bytes?
  get_parray : (E) -> (Int32, Parray[E])?
  trivial_lift : (Int32) -> Bool
  lift : (Int32, E) -> E
  mk_int : (Env, Int64) -> E
  mk_float : (Env, Double) -> E
  mk_string : (Env, Bytes) -> E
  mk_bool : (Env, Bool) -> E
  /// true if carry
  mk_carry : (Env, Bool, E) -> E
  mk_int_pair : (Env, E, E) -> E
  mk_float_int_pair : (Env, E, E) -> E
  mk_lt : (Env) -> E
  mk_eq : (Env) -> E
  mk_gt : (Env) -> E
  mk_flt : (Env) -> E
  mk_feq : (Env) -> E
  mk_fgt : (Env) -> E
  mk_fnot_comparable : (Env) -> E
  mk_pnormal : (Env) -> E
  mk_nnormal : (Env) -> E
  mk_psubn : (Env) -> E
  mk_nsubn : (Env) -> E
  mk_pzero : (Env) -> E
  mk_nzero : (Env) -> E
  mk_pinf : (Env) -> E
  mk_ninf : (Env) -> E
  mk_nan : (Env) -> E
  mk_array : (Env, Instance, Parray[E], E) -> E
}

///|
/// Primred.NativeDestKO
priv suberror PrimredNativeDestKO

///|
fn[E] primred_arg(args : Array[E], i : Int32) -> E raise PrimredNativeDestKO {
  if i < args.length() {
    args[i]
  } else {
    raise PrimredNativeDestKO
  }
}

///|
fn[E] primred_get_int(
  entries : NativeEntries[E],
  args : Array[E],
  i : Int32,
) -> Int64 raise PrimredNativeDestKO {
  match (entries.get_int)(primred_arg(args, i)) {
    Some(x) => x
    None => raise PrimredNativeDestKO
  }
}

///|
fn[E] primred_get_float(
  entries : NativeEntries[E],
  args : Array[E],
  i : Int32,
) -> Double raise PrimredNativeDestKO {
  match (entries.get_float)(primred_arg(args, i)) {
    Some(x) => x
    None => raise PrimredNativeDestKO
  }
}

///|
fn[E] primred_get_string(
  entries : NativeEntries[E],
  args : Array[E],
  i : Int32,
) -> Bytes raise PrimredNativeDestKO {
  match (entries.get_string)(primred_arg(args, i)) {
    Some(x) => x
    None => raise PrimredNativeDestKO
  }
}

///|
fn[E] primred_get_parray(
  entries : NativeEntries[E],
  args : Array[E],
  i : Int32,
) -> (Int32, Parray[E]) raise PrimredNativeDestKO {
  match (entries.get_parray)(primred_arg(args, i)) {
    Some(x) => x
    None => raise PrimredNativeDestKO
  }
}

///|
fn[E] primred_red_prim_aux(
  e : NativeEntries[E],
  env : Env,
  op : CPrimitive,
  u : Instance,
  args : Array[E],
) -> E raise PrimredNativeDestKO {
  fn int1() raise PrimredNativeDestKO {
    primred_get_int(e, args, 0)
  }

  fn int2() raise PrimredNativeDestKO {
    (primred_get_int(e, args, 0), primred_get_int(e, args, 1))
  }

  fn float1() raise PrimredNativeDestKO {
    primred_get_float(e, args, 0)
  }

  fn float2() raise PrimredNativeDestKO {
    (primred_get_float(e, args, 0), primred_get_float(e, args, 1))
  }

  fn mk_int(i : Int64) {
    (e.mk_int)(env, i)
  }

  fn mk_float(f : Double) {
    (e.mk_float)(env, f)
  }

  fn mk_bool(b : Bool) {
    (e.mk_bool)(env, b)
  }

  fn mk_cmp(c : Int32) {
    if c < 0 {
      (e.mk_lt)(env)
    } else if c == 0 {
      (e.mk_eq)(env)
    } else {
      (e.mk_gt)(env)
    }
  }

  match op {
    Int63head0 => mk_int(uint63_head0(int1()))
    Int63tail0 => mk_int(uint63_tail0(int1()))
    Int63add => {
      let (i1, i2) = int2()
      mk_int(uint63_add(i1, i2))
    }
    Int63sub => {
      let (i1, i2) = int2()
      mk_int(uint63_sub(i1, i2))
    }
    Int63mul => {
      let (i1, i2) = int2()
      mk_int(uint63_mul(i1, i2))
    }
    Int63div => {
      let (i1, i2) = int2()
      mk_int(uint63_div(i1, i2))
    }
    Int63mod => {
      let (i1, i2) = int2()
      mk_int(uint63_rem(i1, i2))
    }
    Int63divs => {
      let (i1, i2) = int2()
      mk_int(uint63_divs(i1, i2))
    }
    Int63mods => {
      let (i1, i2) = int2()
      mk_int(uint63_rems(i1, i2))
    }
    Int63lsr => {
      let (i1, i2) = int2()
      mk_int(uint63_l_sr(i1, i2))
    }
    Int63lsl => {
      let (i1, i2) = int2()
      mk_int(uint63_l_sl(i1, i2))
    }
    Int63asr => {
      let (i1, i2) = int2()
      mk_int(uint63_a_sr(i1, i2))
    }
    Int63land => {
      let (i1, i2) = int2()
      mk_int(uint63_l_and(i1, i2))
    }
    Int63lor => {
      let (i1, i2) = int2()
      mk_int(uint63_l_or(i1, i2))
    }
    Int63lxor => {
      let (i1, i2) = int2()
      mk_int(uint63_l_xor(i1, i2))
    }
    Int63addc => {
      let (i1, i2) = int2()
      let s = uint63_add(i1, i2)
      (e.mk_carry)(env, uint63_lt(s, i1), mk_int(s))
    }
    Int63subc => {
      let (i1, i2) = int2()
      let s = uint63_sub(i1, i2)
      (e.mk_carry)(env, uint63_lt(i1, i2), mk_int(s))
    }
    Int63addCarryC => {
      let (i1, i2) = int2()
      let s = uint63_add(uint63_add(i1, i2), uint63_one)
      (e.mk_carry)(env, uint63_le(s, i1), mk_int(s))
    }
    Int63subCarryC => {
      let (i1, i2) = int2()
      let s = uint63_sub(uint63_sub(i1, i2), uint63_one)
      (e.mk_carry)(env, uint63_le(i1, i2), mk_int(s))
    }
    Int63mulc => {
      let (i1, i2) = int2()
      let (h, l) = uint63_mulc(i1, i2)
      (e.mk_int_pair)(env, mk_int(h), mk_int(l))
    }
    Int63diveucl => {
      let (i1, i2) = int2()
      let q = uint63_div(i1, i2)
      let r = uint63_rem(i1, i2)
      (e.mk_int_pair)(env, mk_int(q), mk_int(r))
    }
    Int63div21 => {
      let i1 = primred_get_int(e, args, 0)
      let i2 = primred_get_int(e, args, 1)
      let i3 = primred_get_int(e, args, 2)
      let (q, r) = uint63_div21(i1, i2, i3)
      (e.mk_int_pair)(env, mk_int(q), mk_int(r))
    }
    Int63addMulDiv => {
      let p = primred_get_int(e, args, 0)
      let i = primred_get_int(e, args, 1)
      let j = primred_get_int(e, args, 2)
      mk_int(
        uint63_l_or(
          uint63_l_sl(i, p),
          uint63_l_sr(j, uint63_sub(uint63_uint_size.to_int64(), p)),
        ),
      )
    }
    Int63eq => {
      let (i1, i2) = int2()
      mk_bool(uint63_equal(i1, i2))
    }
    Int63lt => {
      let (i1, i2) = int2()
      mk_bool(uint63_lt(i1, i2))
    }
    Int63le => {
      let (i1, i2) = int2()
      mk_bool(uint63_le(i1, i2))
    }
    Int63lts => {
      let (i1, i2) = int2()
      mk_bool(uint63_lts(i1, i2))
    }
    Int63les => {
      let (i1, i2) = int2()
      mk_bool(uint63_les(i1, i2))
    }
    Int63compare => {
      let (i1, i2) = int2()
      mk_cmp(uint63_compare(i1, i2))
    }
    Int63compares => {
      let (i1, i2) = int2()
      mk_cmp(uint63_compares(i1, i2))
    }
    Float64opp => mk_float(float64_opp(float1()))
    Float64abs => mk_float(float64_abs(float1()))
    Float64eq => {
      let (f1, f2) = float2()
      mk_bool(float64_eq(f1, f2))
    }
    Float64lt => {
      let (f1, f2) = float2()
      mk_bool(float64_lt(f1, f2))
    }
    Float64le => {
      let (f1, f2) = float2()
      mk_bool(float64_le(f1, f2))
    }
    Float64compare => {
      let (f1, f2) = float2()
      match float64_compare(f1, f2) {
        FEq => (e.mk_feq)(env)
        FLt => (e.mk_flt)(env)
        FGt => (e.mk_fgt)(env)
        FNotComparable => (e.mk_fnot_comparable)(env)
      }
    }
    Float64equal => {
      let (f1, f2) = float2()
      mk_bool(float64_equal(f1, f2))
    }
    Float64classify =>
      match float64_classify(float1()) {
        PNormal => (e.mk_pnormal)(env)
        NNormal => (e.mk_nnormal)(env)
        PSubn => (e.mk_psubn)(env)
        NSubn => (e.mk_nsubn)(env)
        PZero => (e.mk_pzero)(env)
        NZero => (e.mk_nzero)(env)
        PInf => (e.mk_pinf)(env)
        NInf => (e.mk_ninf)(env)
        NaN => (e.mk_nan)(env)
      }
    Float64add => {
      let (f1, f2) = float2()
      mk_float(float64_add(f1, f2))
    }
    Float64sub => {
      let (f1, f2) = float2()
      mk_float(float64_sub(f1, f2))
    }
    Float64mul => {
      let (f1, f2) = float2()
      mk_float(float64_mul(f1, f2))
    }
    Float64div => {
      let (f1, f2) = float2()
      mk_float(float64_div(f1, f2))
    }
    Float64sqrt => mk_float(float64_sqrt(float1()))
    Float64ofUint63 => mk_float(float64_of_uint63(int1()))
    Float64normfr_mantissa => mk_int(float64_normfr_mantissa(float1()))
    Float64frshiftexp => {
      let (m, ex) = float64_frshiftexp(float1())
      (e.mk_float_int_pair)(env, mk_float(m), mk_int(ex))
    }
    Float64ldshiftexp => {
      let f = primred_get_float(e, args, 0)
      let ex = primred_get_int(e, args, 1)
      mk_float(float64_ldshiftexp(f, ex))
    }
    Float64next_up => mk_float(float64_next_up(float1()))
    Float64next_down => mk_float(float64_next_down(float1()))
    Arraymake => {
      let ty = primred_arg(args, 0)
      let i = primred_get_int(e, args, 1)
      let d = primred_arg(args, 2)
      (e.mk_array)(env, u, Parray::make(i, d), ty)
    }
    Arrayget => {
      let (lft, t) = primred_get_parray(e, args, 1)
      let i = primred_get_int(e, args, 2)
      (e.lift)(lft, t.get(i))
    }
    Arraydefault => {
      let (lft, t) = primred_get_parray(e, args, 1)
      (e.lift)(lft, t.default())
    }
    Arrayset => {
      let ty = primred_arg(args, 0)
      let (lft, t) = primred_get_parray(e, args, 1)
      let t = if (e.trivial_lift)(lft) {
        t
      } else {
        t.map(x => (e.lift)(lft, x))
      }
      let i = primred_get_int(e, args, 2)
      let a = primred_arg(args, 3)
      let t_ = t.set(i, a)
      (e.mk_array)(env, u, t_, ty)
    }
    Arraycopy => {
      let ty = primred_arg(args, 0)
      let (lft, t) = primred_get_parray(e, args, 1)
      let t_ = if (e.trivial_lift)(lft) {
        t.copy()
      } else {
        t.map(x => (e.lift)(lft, x))
      }
      (e.mk_array)(env, u, t_, ty)
    }
    Arraylength => {
      let (_, t) = primred_get_parray(e, args, 1)
      mk_int(t.length())
    }
    Stringmake => {
      let i = primred_get_int(e, args, 0)
      let c = primred_get_int(e, args, 1)
      (e.mk_string)(env, pstring_make(i, c))
    }
    Stringlength => {
      let s = primred_get_string(e, args, 0)
      mk_int(pstring_length(s))
    }
    Stringget => {
      let s = primred_get_string(e, args, 0)
      let i = primred_get_int(e, args, 1)
      mk_int(pstring_get(s, i))
    }
    Stringsub => {
      let s = primred_get_string(e, args, 0)
      let off = primred_get_int(e, args, 1)
      let len = primred_get_int(e, args, 2)
      (e.mk_string)(env, pstring_sub(s, off, len))
    }
    Stringcat => {
      let s1 = primred_get_string(e, args, 0)
      let s2 = primred_get_string(e, args, 1)
      (e.mk_string)(env, pstring_cat(s1, s2))
    }
    Stringcompare => {
      let s1 = primred_get_string(e, args, 0)
      let s2 = primred_get_string(e, args, 1)
      mk_cmp(pstring_compare(s1, s2))
    }
  }
}

///|
/// Primred.RedNative(E).red_prim: reduce the primitive [op] applied to
/// [args] (parameters included); None if an argument is not a value of the
/// expected kind (OCaml's NativeDestKO).
pub fn[E] red_prim(
  entries : NativeEntries[E],
  env : Env,
  op : CPrimitive,
  u : Instance,
  args : Array[E],
) -> E? {
  try primred_red_prim_aux(entries, env, op, u, args) catch {
    PrimredNativeDestKO => None
  } noraise {
    r => Some(r)
  }
}
