// Not in upstream: names, keywords and the global tables of the MoonBit
// backend (see PORTING.md, "Extraction to MoonBit").

///|
/// The reserved words of MoonBit, the names of the prelude that an
/// extracted name must not shadow, and the names of the runtime
/// ([moonbit_runtime]).
let moonbit_keywords : @sorted_set.SortedSet[String] = @sorted_set.SortedSet([
  // keywords
  "as", "else", "extern", "fn", "fnalias", "if", "let", "const", "match", "using",
  "mut", "type", "typealias", "struct", "enum", "trait", "traitalias", "derive",
  "while", "break", "continue", "import", "return", "throw", "raise", "try", "catch",
  "pub", "priv", "readonly", "true", "false", "_", "test", "loop", "for", "in", "impl",
  "with", "guard", "async", "is", "suberror", "and", "letrec", "enumview", "noraise",
  "defer", "init", "main", "lexmatch", "where", "nobreak", "declare", "extend",
  // reserved words
   "module", "move", "ref", "static", "super", "unsafe", "use", "await", "dyn", "abstract",
  "do", "final", "macro", "override", "typeof", "virtual", "yield", "local", "method",
  "alias", "assert", "package", "recur", "isnot", "define", "downcast", "inherit",
  "member", "namespace", "upcast", "void", "lazy", "include", "mixin", "protected",
  "sealed", "constructor", "atomic", "volatile", "anyframe", "anytype", "asm", "comptime",
  "errdefer", "export", "opaque", "orelse", "resume", "threadlocal", "unreachable",
  "dynclass", "dynobj", "dynrec", "var", "finally", "sizeof", "self", "Self", "it",
  "then", "of",
  // prelude names
   "Option", "Result", "Unit", "Bool", "Int", "Int16", "Int64", "UInt", "UInt16",
  "UInt64", "Float", "Double", "Byte", "Char", "String", "Bytes", "Array", "FixedArray",
  "ArrayView", "Ref", "Error", "Map", "Set", "Json", "BigInt", "Iter", "Iter2", "StringBuilder",
  "Show", "Eq", "Compare", "Hash", "Default", "Debug", "Lazy", "Logger", "Failure",
  "abort", "panic", "ignore", "not", "fail", "println", "print", "physical_equal",
  "tuple", "repr", "inspect",
  // the runtime
   "RocqObj", "RocqLazy", "RocqPArray", "RocqForeignCell", "rocq_app", "rocq_app2",
  "rocq_app3", "rocq_con", "rocq_tup", "rocq_fields", "rocq_force", "rocq_of_obj_B",
  "rocq_of_obj_I", "rocq_of_obj_L", "rocq_of_obj_D", "rocq_of_obj_Z", "rocq_of_obj_S",
  "rocq_of_obj_C", "rocq_of_obj_By", "rocq_of_obj_Opt", "rocq_of_obj_PA", "rocq_lazy_of_obj_back",
  "rocq_foreign_to_obj", "rocq_foreign_of_obj", "rocq_parray_to_obj", "rocq_parray_of_obj",
  "rocq_parray_max_length", "rocq_parray_of_array", "rocq_parray_make", "rocq_parray_get",
  "rocq_parray_set", "rocq_parray_length", "rocq_parray_default", "rocq_parray_copy",
])

///|
/// Is [c] a character of a MoonBit identifier?
fn mb_is_ident_char(c : Char) -> Bool {
  (c >= 'a' && c <= 'z') ||
  (c >= 'A' && c <= 'Z') ||
  (c >= '0' && c <= '9') ||
  c == '_'
}

///|
/// A valid MoonBit identifier for the (already renamed) Rocq name [s], by
/// an injective encoding: after an underscore of the output, [_] is
/// written [U_] and [U] is written [UU] (so the output never contains
/// [__] otherwise); a prime is [__q], a dot [_] (qualified paths), another
/// character outside [A-Za-z0-9_] is [__u<hex>_]. The generated names
/// ([x__1], [f__u], [t__to_obj], [t__of_obj]) can therefore neither
/// capture nor clash with a Rocq name, nor two Rocq names with each other.
fn mb_id(s : String) -> String {
  let buf = StringBuilder()
  let mut us = false // the output ends with an underscore
  for c in s {
    if c == '_' || c == '.' {
      buf.write_string(if us { "U_" } else { "_" })
      us = true
    } else if c == 'U' && us {
      buf.write_string("UU")
      us = false
    } else if mb_is_ident_char(c) {
      buf.write_char(c)
      us = false
    } else if c == '\'' {
      buf.write_string("__q")
      us = false
    } else {
      buf.write_string("__u" + c.to_int().to_string(radix=16) + "_")
      us = true
    }
  }
  buf.to_string()
}

///|
/// [s] made a valid name of type, type variable or constructor (starting
/// with an uppercase letter).
fn mb_upper_id(s : String) -> String {
  let s = mb_capitalize(s)
  match s.get_char(0) {
    Some(c) if c >= 'A' && c <= 'Z' => s
    _ => "T" + s
  }
}

///|
fn mb_capitalize(s : String) -> String {
  match s.get_char(0) {
    Some(c) if c >= 'a' && c <= 'z' =>
      (c.to_int() - 32).unsafe_to_char().to_string() +
      s.clamped_view(start=1).to_owned()
    _ => s
  }
}

///|
fn mb_uncapitalize(s : String) -> String {
  match s.get_char(0) {
    Some(c) if c >= 'A' && c <= 'Z' =>
      (c.to_int() + 32).unsafe_to_char().to_string() +
      s.clamped_view(start=1).to_owned()
    _ => s
  }
}

///|
/// Is [s] an identifier, possibly qualified ([@pkg.f], [T::f])? Custom
/// constructors of this shape are applied as [s(args)].
fn mb_is_path(s : String) -> Bool {
  if s.length() == 0 {
    return false
  }
  for c in s {
    if !(mb_is_ident_char(c) || c == ':' || c == '.' || c == '@' || c == '/') {
      return false
    }
  }
  true
}

///|
/// Is [s] a path whose value does not change: not the read of a field
/// ([counter.val] given by an [Extract Constant]), which may be mutable?
fn mb_is_stable_path(s : String) -> Bool {
  mb_is_path(s) &&
  (!s.contains(".") || (s.has_prefix("@") && s.split(".").count() == 2))
}

///|
/// In a modular extraction, the prefixes ([Datatypes] gives [datatypes])
/// of the names of the files printed so far, that share a package.
let mb_module_prefixes : Ref[@sorted_set.SortedSet[String]] = Ref(
  @sorted_set.SortedSet::empty(),
)

///|
/// The MoonBit name of a local variable. The core renames the variables
/// apart from the global names of the file, but does not know the names
/// [datatypes_negb] of a modular extraction: a variable of that shape would
/// capture the calls of [negb]. It gets the suffix [__v], which [mb_id]
/// never prints.
fn mb_local(id : String) -> String {
  let s = mb_id(id)
  if mb_has_module_prefix(s) {
    s + "__v"
  } else {
    s
  }
}

///|
/// Has [s] the shape of a global name of a modular extraction?
fn mb_has_module_prefix(s : String) -> Bool {
  if !mb_module_prefixes.val.is_empty() {
    for i, c in s {
      if c == '_' &&
        mb_module_prefixes.val.contains(s.clamped_view(end=i).to_owned()) {
        return true
      }
    }
  }
  false
}

///|
/// The prefix of the file that has each global name of a modular
/// extraction: [b_c] of the file A and [c] of the file A_b are both
/// [a_b_c].
let mb_name_owners : Ref[@hashmap.HashMap[String, String]] = Ref(
  @hashmap.HashMap([]),
)

///|
/// The global name [n] for the file of prefix [p]: with the suffix [__m] if
/// another file has it.
fn mb_own_name(p : String, n : String) -> String {
  match mb_name_owners.val.get(n) {
    Some(q) if q != p => mb_own_name(p, n + "__m")
    Some(_) => n
    None => {
      mb_name_owners.val.set(n, p)
      n
    }
  }
}

///|
/// The names of the extracted types, before their renaming: a type variable
/// must not hide them (in OCaml, ['a] and [a] are different things).
let mb_type_labels : Ref[@sorted_set.SortedSet[String]] = Ref(
  @sorted_set.SortedSet::empty(),
)

///|
/// Record the name of the type [label] (not in a modular extraction: the
/// types have the prefix of their file).
fn mb_add_type_label(label : String) -> Unit {
  if mb_output.val is None {
    mb_type_labels.val = mb_type_labels.val.insert(mb_upper_id(mb_id(label)))
  }
}

///|
/// The type variable [n], renamed if it is the name of an extracted type,
/// maybe with the digits of its renaming ([A0]).
fn mb_fresh_tvar(n : String) -> String {
  let base = n.trim_end(chars="0123456789").to_owned()
  if mb_type_labels.val.contains(n) ||
    mb_type_labels.val.contains(base) ||
    mb_has_module_prefix(mb_uncapitalize(n)) {
    n + "__t"
  } else {
    n
  }
}

///|
/// The names of the type variables [vl] of an inductive or a type
/// definition: capitalized, distinct, not keywords. [custom]: the
/// parameters of an [Extract Constant], which the user's text refers to:
/// not renamed apart from the extracted types.
fn mb_tvars(vl : @list.List[String], custom~ : Bool = false) -> Array[String] {
  let fresh = if custom { n => n } else { mb_fresh_tvar }
  let res : Array[String] = []
  for v in vl {
    let v = if v.has_prefix("'") {
      v.clamped_view(start=1).to_owned()
    } else {
      v
    }
    let mut n = if v == "" || v == "_" { "T" } else { mb_upper_id(mb_id(v)) }
    let base = n
    let mut i = 0
    while moonbit_keywords.contains(n) || res.contains(fresh(n)) {
      i = i + 1
      n = base + i.to_string()
    }
    res.push(fresh(n))
  }
  res
}

///|
/// The name of the [i]-th type variable of a declaration schema.
fn mb_schema_var(i : Int32) -> String {
  mb_fresh_tvar(
    if i >= 1 && i <= 26 {
      ('A'.to_int() + i - 1).unsafe_to_char().to_string()
    } else {
      "T" + i.to_string()
    },
  )
}

///|
/// The largest number of arguments with a constructor of [RocqObj] of its
/// own.
const MB_CON_MAX : Int32 = 8

///|
/// The universal constructor of tag [tag] with [n] arguments (value or
/// pattern): what is printed before and after the arguments. Up to
/// [MB_CON_MAX] arguments, the value is one object ([Con2(tag, a, b)]).
fn mb_con_parts(tag : Int32, n : Int32) -> (String, String) {
  if n == 0 {
    ("RocqObj::Con0(" + tag.to_string(), ")")
  } else if n <= MB_CON_MAX {
    ("RocqObj::Con" + n.to_string() + "(" + tag.to_string() + ", ", ")")
  } else {
    ("RocqObj::ConN(" + tag.to_string() + ", [", "])")
  }
}

///|
fn mb_con(tag : Int32, l : Array[String]) -> String {
  let (pre, suf) = mb_con_parts(tag, l.length())
  pre + l.join(", ") + suf
}

///|
/// The same for a tuple of [n] components.
fn mb_tup_parts(n : Int32) -> (String, String) {
  if n == 2 || n == 3 {
    ("RocqObj::Tup" + n.to_string() + "(", ")")
  } else {
    ("RocqObj::TupN([", "])")
  }
}

///|
fn mb_tup(l : Array[String]) -> String {
  let (pre, suf) = mb_tup_parts(l.length())
  pre + l.join(", ") + suf
}

// The global tables. They are filled by the collect pass of [pp_struct]
// (moonbit_decl.mbt), which runs on each file in dependency order (and
// before the printing of a file, in the [Pre] phase), so that the
// declarations of the files printed before are known.

///|
/// What is known of a constant.
priv struct GInfo {
  /// number of parameters of the MoonBit function
  arity : Int32
  /// a constant with no parameter that is a function [name()] (not a
  /// [let]): polymorphic, recursive, or possibly failing
  thunk : Bool
  /// printed in the universal representation ([name__u] over [RocqObj])
  univ : Bool
  /// the universal declaration has a typed facade [name]
  facade : Bool
  /// the extracted type
  typ : @extraction.MlType
}

///|
/// What is known of an inductive packet.
priv struct IInfo {
  ind : @extraction.MlInd
  packet : Int32
  /// a non-regular (nested) inductive, only in the universal
  /// representation
  uonly : Bool
}

///|
let mb_ginfo : Ref[@sorted_map.SortedMap[@extraction.Global, GInfo]] = Ref(
  @sorted_map.SortedMap::empty(),
)

///|
let mb_inds : Ref[@sorted_map.SortedMap[@extraction.Global, IInfo]] = Ref(
  @sorted_map.SortedMap::empty(),
)

///|
/// Constructors: the inductive, the packet, the 0-based index.
let mb_ctors : Ref[
  @sorted_map.SortedMap[@extraction.Global, (@extraction.MlInd, Int32, Int32)],
] = Ref(@sorted_map.SortedMap::empty())

///|
/// Type abbreviations (Dtype, singletons): the number of parameters and
/// the body.
let mb_aliases : Ref[
  @sorted_map.SortedMap[@extraction.Global, (Int32, @extraction.MlType)],
] = Ref(@sorted_map.SortedMap::empty())

///|
/// The inductives equal to another one (whose canonical kernel name is
/// not their user name: in a copy of a module, e.g. [Module L := LAT] in a
/// functor application expanded by extract_env; what [ind_equiv] gives in
/// OCaml): their packets and constructors, mapped to those of the
/// original inductive, whose MoonBit type and constructors they use (see
/// [mb_canon]).
let mb_equivs : Ref[
  @sorted_map.SortedMap[@extraction.Global, @extraction.Global],
] = Ref(@sorted_map.SortedMap::empty())

///|
/// The original of a packet or constructor [r] of an inductive equal to
/// another one, if that one is extracted; [r] otherwise.
fn mb_canon(r : @extraction.Global) -> @extraction.Global {
  match mb_equivs.val.get(r) {
    Some(r1) => {
      let ind = match r1.glob {
        ConstructRef(c) =>
          (
            { glob: @kernel.GlobRef::IndRef(c.ind), inst: r1.inst, } :
            @extraction.Global)
        _ => r1
      }
      if mb_inds.val.contains(ind) {
        r1
      } else {
        r
      }
    }
    None => r
  }
}

///|
/// The global of the inductive type of a constructor.
fn mb_ind_of_ctor(r : @extraction.Global) -> @extraction.Global? {
  match r.glob {
    ConstructRef(c) => Some({ glob: IndRef(c.ind), inst: r.inst, })
    _ => None
  }
}

///|
fn mb_min(a : Int32, b : Int32) -> Int32 {
  if a < b {
    a
  } else {
    b
  }
}
