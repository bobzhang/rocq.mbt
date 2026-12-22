// Not in upstream: the printing context, global names, types and the
// conversions between the typed and the universal representations of the
// MoonBit backend (see PORTING.md, "Extraction to MoonBit").

///|
/// The printing context of a file.
priv struct Ctx {
  table : @extraction.State
  /// fresh names ([x__N])
  mut fresh : Int32
  /// the variables of the arguments bound for the evaluation order
  /// ([o__N], their own counter: the other names do not change)
  mut ord : Int32
  /// printing the conversions of a typed inductive: a custom type without
  /// universal representation converts by aborting (see [mb_no_box])
  mut in_conv : Bool
}

///|
fn Ctx::Ctx(table : @extraction.State) -> Ctx {
  { table, fresh: 0, ord: 0, in_conv: false, }
}

///|
fn Ctx::fresh(self : Ctx, base : String) -> String {
  self.fresh = self.fresh + 1
  base + "__" + self.fresh.to_string()
}

///|
/// A fresh [o__N] (see [Ctx::ord]).
fn Ctx::fresh_ord(self : Ctx) -> String {
  self.ord = self.ord + 1
  "o__" + self.ord.to_string()
}

///|
fn mb_nl(ind : Int32) -> String {
  "\n" + " ".repeat(ind)
}

///|
fn mb_err(s : String) -> @lib.Pp raise {
  @lib.user_err(@lib.str("MoonBit extraction: " + s))
}

///|
fn[A] mb_fail(s : String) -> A raise {
  ignore(mb_err(s))
  abort("unreachable")
}

///|
/// The module (file) name of the definition of [r], used as a prefix of
/// the names of a modular extraction (the files of a modular extraction
/// form one MoonBit package).
fn mb_module_prefix(c : Ctx, r : @extraction.Global) -> String {
  match @extraction.base_mp(@extraction.modpath_of_r(r)) {
    MPfile(dp) => mb_id(@extraction.string_of_modfile(c.table.get_table(), dp))
    _ => ""
  }
}

///|
/// The MoonBit name of a global reference (not an inline custom).
fn mb_global(
  c : Ctx,
  k : @extraction.Kind,
  r : @extraction.Global,
) -> String raise {
  let s = @extraction.pp_global(c.table, k, r)
  // the modular printer of [common] qualifies the names of the other
  // files: [Mod.name]
  let s = match s.find(".") {
    Some(i) if c.table.get_modular() => s.clamped_view(start=i + 1).to_owned()
    _ => s
  }
  // the modular renaming of [common] prefixes with [Rocq_] / [rocq_] the
  // names of the wrong case: the prefix is dropped, keeping the case (the
  // module prefix added below makes a valid name, and [Foo] / [foo] stay
  // distinct)
  let s = if c.table.get_modular() && !(k is Cons) {
    mb_unprefix(k, s)
  } else {
    s
  }
  let s = mb_id(s)
  let s = match k {
    Term =>
      match s.get_char(0) {
        Some(ch) if ch >= 'A' && ch <= 'Z' => "_" + s
        // a Rocq name [_Foo] stays distinct from [Foo]
        Some('_') if c.table.get_modular() && mb_is_under_upper(c, r, s) =>
          "_" + s
        _ => s
      }
    _ if c.table.get_modular() => s
    _ => mb_upper_id(s)
  }
  if c.table.get_modular() && !(k is Cons) {
    let p = mb_module_prefix(c, r)
    let n = match k {
      Term => mb_uncapitalize(p) + "_" + s
      _ => mb_upper_id(p) + "_" + s
    }
    mb_own_name(p, n)
  } else {
    s
  }
}

///|
/// Is [s], the printed name of [r], the name [_Foo] that [r] has in Rocq
/// (underscores then an uppercase letter; not in a submodule)?
fn mb_is_under_upper(c : Ctx, r : @extraction.Global, s : String) -> Bool {
  s == @extraction.safe_basename_of_global(c.table.get_table(), r) &&
  s.iter().find_first(ch => ch != '_') is Some('A'..<='Z')
}

///|
/// The name of the inductive type of a packet or a constructor.
fn mb_type_name(c : Ctx, ind : @extraction.Global) -> String raise {
  mb_global(c, Type, mb_canon(ind))
}

///|
/// Is [r] (a packet) a custom inductive ([Extract Inductive])?
fn mb_custom(r : @extraction.Global) -> String? {
  if @extraction.is_custom(r) {
    Some(@extraction.find_custom(r)) catch {
      _ => None
    }
  } else {
    None
  }
}

///|
/// A custom type with arguments: [$0], [$1], ... are replaced by the
/// arguments; otherwise the arguments are appended in brackets.
fn mb_custom_type(s : String, args : Array[String]) -> String {
  if s.contains("$") {
    let mut r = s
    for i = args.length() - 1; i >= 0; i = i - 1 {
      r = r.replace_all(old="$" + i.to_string(), new=args[i])
    }
    r
  } else if args.is_empty() {
    s
  } else {
    s + "[" + args.join(", ") + "]"
  }
}

///|
fn mb_is_uonly(r : @extraction.Global) -> Bool {
  match mb_inds.val.get(r) {
    Some(i) => i.uonly
    None => false
  }
}

///|
/// [pp_type]: the MoonBit type of [t], [vl] naming the type variables.
fn mb_type(c : Ctx, vl : Array[String], t : @extraction.MlType) -> String raise {
  match t {
    Tvar(i) =>
      if i >= 1 && i <= vl.length() {
        vl[i - 1]
      } else {
        mb_schema_var(i)
      }
    TvarPrime(i) => mb_schema_var(i) + "_"
    Tmeta({ contents: Some(t), .. }) => mb_type(c, vl, t)
    Tmeta(_) => "Unit"
    Tglob(r, l) => {
      // type abbreviations are expanded (MoonBit forbids an alias of a
      // type parameter)
      match mb_alias(r) {
        Some(u) => return mb_type(c, vl, mb_subst(l.to_array(), u))
        None => ()
      }
      let args = l.map(t => mb_type(c, vl, t)).to_array()
      if @extraction.is_inline_custom(r) {
        mb_custom_type(@extraction.find_custom(r), args)
      } else if mb_is_uonly(r) {
        "RocqObj"
      } else {
        let n = mb_global(c, Type, r)
        let n = mb_custom_type(n, args)
        if mb_is_coind(c, r) {
          "RocqLazy[" + n + "]"
        } else {
          n
        }
      }
    }
    Tarr(t1, t2) => "(" + mb_type(c, vl, t1) + ") -> " + mb_type(c, vl, t2)
    Tdummy(_) => "Unit"
    Tunknown => "RocqObj"
    Taxiom => "Unit"
  }
}

///|
/// The type variables occurring in [t].
fn mb_type_vars(t : @extraction.MlType, acc : Array[Int32]) -> Unit {
  match t {
    Tvar(i) => if !acc.contains(i) { acc.push(i) }
    Tglob(r, l) =>
      match mb_alias(r) {
        Some(u) => mb_type_vars(mb_subst(l.to_array(), u), acc)
        None =>
          for t in l {
            mb_type_vars(t, acc)
          }
      }
    Tarr(a, b) => {
      mb_type_vars(a, acc)
      mb_type_vars(b, acc)
    }
    Tmeta({ contents: Some(t), .. }) => mb_type_vars(t, acc)
    _ => ()
  }
}

///|
/// [fn[A, B]] for the type variables of [t] ("" if none).
fn mb_generics(t : @extraction.MlType) -> String {
  let vs = []
  mb_type_vars(t, vs)
  vs.sort()
  if vs.is_empty() {
    ""
  } else {
    "[" + vs.map(mb_schema_var).join(", ") + "]"
  }
}

///|
fn mb_has_tvar(t : @extraction.MlType) -> Bool {
  let vs = []
  mb_type_vars(t, vs)
  !vs.is_empty()
}

///|
/// The [n] first argument types of [t] and the rest (fewer if [t] has
/// fewer arrows).
fn mb_decomp(
  t : @extraction.MlType,
  n : Int32,
) -> (Array[@extraction.MlType], @extraction.MlType) {
  let args = []
  let mut t = t
  while args.length() < n {
    match mb_expand(t) {
      Tarr(a, b) => {
        args.push(a)
        t = b
      }
      Tmeta({ contents: Some(u), .. }) => t = u
      _ => break
    }
  }
  (args, t)
}

///|
/// The number of arrows of [t].
fn mb_nb_arrows(t : @extraction.MlType) -> Int32 {
  match mb_expand(t) {
    Tarr(_, b) => 1 + mb_nb_arrows(b)
    Tmeta({ contents: Some(u), .. }) => mb_nb_arrows(u)
    _ => 0
  }
}

///|
/// [type_subst_list]: [Tvar i] becomes [l[i-1]].
fn mb_subst(
  l : Array[@extraction.MlType],
  t : @extraction.MlType,
) -> @extraction.MlType {
  match t {
    Tvar(i) if i >= 1 && i <= l.length() => l[i - 1]
    Tglob(r, a) => Tglob(r, a.map(x => mb_subst(l, x)))
    Tarr(a, b) => Tarr(mb_subst(l, a), mb_subst(l, b))
    Tmeta({ contents: Some(u), .. }) => mb_subst(l, u)
    t => t
  }
}

// Conversions between the typed and the universal representations
// ([RocqObj]). [vc i] is the conversion function of the type variable [i]
// (none: the variable stands for [RocqObj], the identity).

///|
/// The boxing variant of a custom MoonBit type.
fn mb_box_variant(s : String) -> String? {
  match s {
    "Bool" => Some("B")
    "Int" => Some("I")
    "Int64" => Some("L")
    "Double" => Some("D")
    "BigInt" => Some("Z")
    "String" => Some("S")
    "Char" => Some("C")
    "Bytes" => Some("By")
    _ => None
  }
}

///|
/// The base name of a custom type string ([Option[A]] gives [Option]).
fn mb_type_base(s : String) -> String {
  match s.find("[") {
    Some(i) => s.clamped_view(end=i).to_owned().trim(chars=" ").to_owned()
    None => s.trim(chars=" ").to_owned()
  }
}

///|
/// The base name of a custom type string applied to its only argument
/// ([Option], [Option[$0]]); the string itself for another instance
/// ([Option[($0, $0)]]), which has no conversion.
fn mb_container_base(s : String) -> String {
  let base = mb_type_base(s)
  let rest = s.trim(chars=" ")[base.length():].to_owned()
  if rest == "" || rest.replace_all(old=" ", new="") == "[$0]" {
    base
  } else {
    s
  }
}

///|
/// [e] (typed, of type [t]) as a [RocqObj].
fn mb_box(
  c : Ctx,
  vc : (Int32, Bool) -> String?,
  t : @extraction.MlType,
  e : String,
) -> String raise {
  match t {
    Tvar(i) =>
      match vc(i, true) {
        Some(f) => f + "(" + e + ")"
        None => e
      }
    Tmeta({ contents: Some(u), .. }) => mb_box(c, vc, u, e)
    Tunknown | TvarPrime(_) | Tmeta(_) => e
    Tdummy(_) | Taxiom => mb_ignore(e, "RocqObj::U")
    // a function between [RocqObj]s
    Tarr(a, b) if mb_conv_is_id(vc, a) && mb_conv_is_id(vc, b) =>
      "RocqObj::Fun(" + e + ")"
    Tarr(a, b) => {
      let f = c.fresh("f")
      let x = c.fresh("x")
      let body = mb_box(c, vc, b, f + "(" + mb_unbox(c, vc, a, x) + ")")
      "{ let " +
      f +
      " = " +
      e +
      "; RocqObj::Fun(fn(" +
      x +
      ") { " +
      body +
      " }) }"
    }
    Tglob(r, l) => {
      let l = l.to_array()
      match mb_alias(r) {
        Some(u) => return mb_box(c, vc, mb_subst(l, u), e)
        None => ()
      }
      if mb_is_uonly(r) {
        return e
      }
      match mb_custom_of_type(r) {
        Some(s) => mb_box_custom(c, vc, s, l, e)
        None => {
          let fns = mb_conv_fns(c, vc, l)
          let conv = mb_conv_name(c, r, true) + "("
          if fns.is_empty() && mb_is_shared(e) {
            mb_share(conv, [e], ")", "RocqObj")
          } else {
            conv + ([e] + fns).join(", ") + ")"
          }
        }
      }
    }
  }
}

///|
/// [e] (a [RocqObj]) in the typed representation of [t].
fn mb_unbox(
  c : Ctx,
  vc : (Int32, Bool) -> String?,
  t : @extraction.MlType,
  e : String,
) -> String raise {
  match t {
    Tvar(i) =>
      match vc(i, false) {
        Some(f) => f + "(" + e + ")"
        None => e
      }
    Tmeta({ contents: Some(u), .. }) => mb_unbox(c, vc, u, e)
    Tunknown | TvarPrime(_) | Tmeta(_) => e
    Tdummy(_) | Taxiom => mb_ignore(e, "()")
    Tarr(a, b) => {
      let f = c.fresh("f")
      let x = c.fresh("x")
      let body = mb_unbox(
        c,
        vc,
        b,
        "rocq_app(" + f + ", " + mb_box(c, vc, a, x) + ")",
      )
      "{ let " + f + " = " + e + "; fn(" + x + ") { " + body + " } }"
    }
    Tglob(r, l) => {
      let l = l.to_array()
      match mb_alias(r) {
        Some(u) => return mb_unbox(c, vc, mb_subst(l, u), e)
        None => ()
      }
      if mb_is_uonly(r) {
        return e
      }
      match mb_custom_of_type(r) {
        Some(s) => mb_unbox_custom(c, vc, s, l, e)
        None => {
          let fns = mb_conv_fns(c, vc, l)
          let conv = mb_conv_name(c, r, false) + "("
          if fns.is_empty() && mb_is_shared(e) && !mb_is_coind(c, r) {
            mb_share_conv(mb_conv_name(c, r, false), e, mb_type_name(c, r))
          } else {
            conv + ([e] + fns).join(", ") + ")"
          }
        }
      }
    }
  }
}

///|
/// Are the conversions of [t] the identity ([t] stands for [RocqObj])?
fn mb_conv_is_id(vc : (Int32, Bool) -> String?, t : @extraction.MlType) -> Bool {
  match t {
    Tvar(i) => vc(i, true) is None && vc(i, false) is None
    Tmeta({ contents: Some(u), .. }) => mb_conv_is_id(vc, u)
    Tunknown | TvarPrime(_) | Tmeta(_) => true
    Tdummy(_) | Taxiom | Tarr(_, _) => false
    Tglob(r, l) =>
      match mb_alias(r) {
        Some(u) => mb_conv_is_id(vc, mb_subst(l.to_array(), u))
        None => mb_is_uonly(r)
      }
  }
}

///|
/// [x] if [e] is the call [f(x)].
fn mb_unwrap_call(e : String, f : String) -> String? {
  if e.has_prefix(f + "(") && mb_simple_head(e) {
    Some(e[f.length() + 1:e.length() - 1].to_owned())
  } else {
    None
  }
}

///|
/// The conversion function of [t] (to [RocqObj] if [to]).
fn mb_conv_fn(
  c : Ctx,
  vc : (Int32, Bool) -> String?,
  t : @extraction.MlType,
  to : Bool,
) -> String raise {
  match t {
    Tvar(i) =>
      match vc(i, to) {
        Some(f) => f
        None => "fn(x) { x }"
      }
    _ => {
      let x = c.fresh("x")
      let body = if to { mb_box(c, vc, t, x) } else { mb_unbox(c, vc, t, x) }
      "fn(" + x + ") { " + body + " }"
    }
  }
}

///|
/// The body of a type abbreviation (Dtype or singleton inductive).
fn mb_alias(r : @extraction.Global) -> @extraction.MlType? {
  match mb_aliases.val.get(r) {
    Some((_, t)) => Some(t)
    None => None
  }
}

///|
/// The custom type string of an inductive or a type ([Extract
/// Inductive], [Extract Constant] on a type).
fn mb_custom_of_type(r : @extraction.Global) -> String? {
  match mb_prim_type(r) {
    Some(s) if !@extraction.is_custom(r) => return Some(s)
    _ => ()
  }
  if @extraction.is_inline_custom(r) {
    Some(@extraction.find_custom(r)) catch {
      _ => None
    }
  } else {
    // [RocqPArray[A]] for the parameter ['a]: [RocqPArray[$0]]
    let (ids, s) = @extraction.find_type_custom(r) catch {
      _ => return mb_custom(r)
    }
    let base = mb_type_base(s)
    match mb_tvars(ids, custom=true) {
      [a] if s.trim(chars=" ") == base + "[" + a + "]" => Some(base + "[$0]")
      _ => Some(s)
    }
  }
}

///|
/// The names of the conversion functions of a typed inductive.
fn mb_conv_name(c : Ctx, r : @extraction.Global, to : Bool) -> String raise {
  let n = mb_uncapitalize(mb_type_name(c, r))
  n + (if to { "__to_obj" } else { "__of_obj" })
}

///|
/// The conversion of [e], of the custom type [s] that has no universal
/// representation (a type with parameters): an error, except in the
/// conversions of a typed inductive ([c.in_conv]), which a modular
/// extraction prints for every inductive (another file may use them):
/// there, the conversion aborts.
fn mb_no_box(c : Ctx, s : String, e : String) -> String raise {
  let msg = "the custom type \"" +
    s +
    "\" has no universal representation (supported: Bool, Int, Int64, Double, BigInt, String, Char, Bytes, Unit, Option, RocqPArray, tuples, types without parameters)"
  if c.in_conv {
    "{ ignore(" + e + "); " + mb_abort("MoonBit extraction: " + msg) + " }"
  } else {
    mb_fail(msg)
  }
}

///|
/// The custom types without parameters boxed by [RocqObj::Foreign] in the
/// current output (their cells are printed with the runtime).
let mb_foreign_types : Ref[@sorted_set.SortedSet[String]] = Ref(
  @sorted_set.SortedSet::empty(),
)

///|
/// [s] is a type name, possibly qualified ([T], [@pkg.T]): a custom type
/// that gets a cell of its own.
fn mb_is_foreign_type(s : String) -> Bool {
  let s = s.trim(chars=" ").to_owned()
  s.length() > 0 &&
  s
  .iter()
  .all(ch => {
    ch.is_ascii_alphabetic() ||
    ch.is_ascii_digit() ||
    ch == '_' ||
    ch == '@' ||
    ch == '.' ||
    ch == '/'
  })
}

///|
/// The name of the cell of the custom type [s] (recorded as used).
fn mb_foreign_cell(s : String) -> String {
  let s = s.trim(chars=" ").to_owned()
  mb_foreign_types.val = mb_foreign_types.val.insert(s)
  "rocq_foreign_cell__" + mb_foreign_mangle(s)
}

///|
fn mb_foreign_mangle(s : String) -> String {
  let buf = StringBuilder()
  for ch in s {
    if ch.is_ascii_alphabetic() || ch.is_ascii_digit() {
      buf.write_char(ch)
    } else if ch == '_' {
      buf.write_string("__")
    } else {
      buf.write_string("_" + ch.to_int().to_string(radix=16))
    }
  }
  buf.to_string()
}

///|
/// The definition of the cell of the custom type [s].
fn mb_foreign_cell_def(s : String) -> String {
  "let rocq_foreign_cell__" +
  mb_foreign_mangle(s) +
  " : RocqForeignCell[" +
  s +
  "] = { v: None }\n"
}

///|
fn mb_box_custom(
  c : Ctx,
  vc : (Int32, Bool) -> String?,
  s : String,
  l : Array[@extraction.MlType],
  e : String,
) -> String raise {
  let base = mb_container_base(s)
  match mb_box_variant(base) {
    Some(v) => "RocqObj::" + v + "(" + e + ")"
    None =>
      match base {
        "Unit" | "()" => "{ ignore(" + e + "); RocqObj::U }"
        "Option" if l.length() == 1 && mb_conv_is_id(vc, l[0]) =>
          match mb_unwrap_call(e, "rocq_of_obj_Opt") {
            Some(x) => x
            None => "RocqObj::Opt(" + e + ")"
          }
        "Option" if l.length() == 1 =>
          "RocqObj::Opt((" + e + ").map(" + mb_conv_fn(c, vc, l[0], true) + "))"
        "RocqPArray" if l.length() == 1 && mb_conv_is_id(vc, l[0]) =>
          match mb_unwrap_call(e, "rocq_of_obj_PA") {
            Some(x) => x
            None => "RocqObj::PA(" + e + ")"
          }
        "RocqPArray" if l.length() == 1 =>
          "rocq_parray_to_obj(" + e + ", " + mb_conv_fn(c, vc, l[0], true) + ")"
        _ if mb_is_tuple_custom(s, l.length()) => {
          let xs = l.mapi((i, _) => c.fresh("t" + i.to_string()))
          let items = l.mapi((i, t) => mb_box(c, vc, t, xs[i]))
          "{ let (" +
          xs.join(", ") +
          ") = " +
          e +
          "; RocqObj::Tup([" +
          items.join(", ") +
          "]) }"
        }
        _ if l.length() == 0 && mb_is_foreign_type(s) =>
          "rocq_foreign_to_obj(" + mb_foreign_cell(s) + ", " + e + ")"
        _ => mb_no_box(c, s, e)
      }
  }
}

///|
fn mb_unbox_custom(
  c : Ctx,
  vc : (Int32, Bool) -> String?,
  s : String,
  l : Array[@extraction.MlType],
  e : String,
) -> String raise {
  let base = mb_container_base(s)
  match mb_box_variant(base) {
    Some(v) => "rocq_of_obj_" + v + "(" + e + ")"
    None =>
      match base {
        "Unit" | "()" => "{ ignore(" + e + "); () }"
        "Option" if l.length() == 1 && mb_conv_is_id(vc, l[0]) =>
          match mb_unwrap_call(e, "RocqObj::Opt") {
            Some(x) => mb_paren(x)
            None => "rocq_of_obj_Opt(" + e + ")"
          }
        "Option" if l.length() == 1 =>
          "rocq_of_obj_Opt(" +
          e +
          ").map(" +
          mb_conv_fn(c, vc, l[0], false) +
          ")"
        "RocqPArray" if l.length() == 1 && mb_conv_is_id(vc, l[0]) =>
          match mb_unwrap_call(e, "RocqObj::PA") {
            Some(x) => mb_paren(x)
            None => "rocq_of_obj_PA(" + e + ")"
          }
        "RocqPArray" if l.length() == 1 =>
          "rocq_parray_of_obj(" +
          e +
          ", " +
          mb_conv_fn(c, vc, l[0], false) +
          ")"
        _ if mb_is_tuple_custom(s, l.length()) => {
          let a = c.fresh("a")
          let items = l.mapi((i, t) => {
            mb_unbox(c, vc, t, a + "[" + i.to_string() + "]")
          })
          "{ let " +
          a +
          " = rocq_of_obj_Tup(" +
          e +
          "); (" +
          items.join(", ") +
          ") }"
        }
        _ if l.length() == 0 && mb_is_foreign_type(s) =>
          "rocq_foreign_of_obj(" + mb_foreign_cell(s) + ", " + e + ")"
        _ => mb_no_box(c, s, e)
      }
  }
}

///|
fn mb_unprefix(k : @extraction.Kind, s : String) -> String {
  let pre = match k {
    Term => "rocq_"
    _ => "Rocq_"
  }
  if s.has_prefix(pre) && s.length() > pre.length() {
    s.clamped_view(start=pre.length()).to_owned()
  } else {
    s
  }
}

///|
/// The name of a constructor (always qualified by its type: no module
/// prefix).
fn mb_ctor_name(c : Ctx, r : @extraction.Global) -> String raise {
  let r = mb_canon(r)
  let s = @extraction.pp_global(c.table, Cons, r)
  let s = match s.find(".") {
    Some(i) if c.table.get_modular() => s.clamped_view(start=i + 1).to_owned()
    _ => s
  }
  // modular renaming: [Rocq_nil] becomes [Nil] unless another constructor
  // of the type is named [Nil]
  if c.table.get_modular() && s.has_prefix("Rocq_") && s.length() > 5 {
    let n = mb_upper_id(mb_id(s.clamped_view(start=5).to_owned()))
    let clash = match mb_ctors.val.get(r) {
      Some((ind, i, _)) =>
        // (the constructor itself has the wrong case)
        ind.ind_packets[i].ip_consnames
        .iter()
        .any(x => mb_upper_id(mb_id(x)) == n && "Rocq_" + x != s)
      None => true
    }
    if !clash && !moonbit_keywords.contains(n) {
      return n
    }
  }
  mb_upper_id(mb_id(s))
}

///|
/// Is [r] a coinductive type?
fn mb_is_coind(c : Ctx, r : @extraction.Global) -> Bool {
  match r.glob {
    IndRef(_) => @extraction.is_coinductive(c.table.get_table(), r)
    _ => false
  }
}

///|
/// The conversion functions given to the conversions of an inductive
/// for its arguments [l]: both directions for each argument.
fn mb_conv_fns(
  c : Ctx,
  vc : (Int32, Bool) -> String?,
  l : Array[@extraction.MlType],
) -> Array[String] raise {
  let res = []
  for a in l {
    res.push(mb_conv_fn(c, vc, a, true))
    res.push(mb_conv_fn(c, vc, a, false))
  }
  res
}

///|
/// Is [t] a coinductive type?
fn mb_is_coind_type(c : Ctx, t : @extraction.MlType) -> Bool {
  match mb_expand(t) {
    Tglob(r, _) => mb_is_coind(c, r)
    _ => false
  }
}

///|
/// The MoonBit type of a primitive type of Rocq without custom extraction
/// (the types of the literals [MLuint], [MLfloat], [MLstring],
/// [MLparray]).
fn mb_prim_type(r : @extraction.Global) -> String? {
  guard r.glob is ConstRef(kn) else { None }
  let env = @library.Global::env()
  if env.is_int63_type(kn) {
    Some("Int64")
  } else if env.is_float64_type(kn) {
    Some("Double")
  } else if env.is_string_type(kn) {
    Some("Bytes")
  } else if env.is_array_type(kn) {
    Some("RocqPArray[$0]")
  } else {
    None
  }
}

///|
/// [t] with its type abbreviations (and singleton inductives) expanded at
/// the head.
fn mb_expand(t : @extraction.MlType) -> @extraction.MlType {
  match t {
    Tglob(r, l) =>
      match mb_alias(r) {
        Some(u) => mb_expand(mb_subst(l.to_array(), u))
        None => t
      }
    Tmeta({ contents: Some(u), .. }) => mb_expand(u)
    _ => t
  }
}

///|
/// [v], after evaluating [e] (unless it is a variable or a literal).
fn mb_ignore(e : String, v : String) -> String {
  if mb_is_path(e) || e == "()" {
    v
  } else {
    "{ ignore(" + e + "); " + v + " }"
  }
}

///|
/// Is the custom type [s] the tuple of its [n] arguments ([($0, $1)])?
fn mb_is_tuple_custom(s : String, n : Int32) -> Bool {
  n >= 2 &&
  s.replace_all(old=" ", new="") ==
  "(" + Array::makei(n, i => "$" + i.to_string()).join(",") + ")"
}
