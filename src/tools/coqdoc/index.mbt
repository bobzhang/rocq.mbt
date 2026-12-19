// Port of tools/coqdoc/index.ml (+ index.mli): the globalization tables
// and the indexes.
//
// Deviations:
// - [find] and [find_string] return an option instead of raising
//   [Not_found].
// - [deftable], [modules] and the per-kind table of [all_entries] are
//   OCaml hash tables (ocaml_hashtbl.mbt): their iteration order decides
//   the order of the entries with the same name and of the per-kind
//   indexes. [reftable], [byidtable] and [local_modules] are MoonBit maps
//   (only looked up; [Hashtbl.add] shadowing a binding is a replacement).
// - Lists of entries are arrays (head first); the sorts are stable, as
//   OCaml's [List.sort].
// - [prepare_entry]'s [assert false] (an ill-formed notation) aborts; its
//   [exit 1] is [@boot.exit(1)].

///|
#derive(Eq)
priv enum EntryType {
  Library
  Module
  Definition
  Inductive
  Constructor
  Lemma
  Record
  Projection
  Instance
  Class
  Method
  Variable
  Axiom
  TacticDefinition
  Abbreviation
  Notation
  Section
  Binder
}

///|
/// The index of the constructor (its OCaml representation).
fn EntryType::tag(self : EntryType) -> Int32 {
  match self {
    Library => 0
    Module => 1
    Definition => 2
    Inductive => 3
    Constructor => 4
    Lemma => 5
    Record => 6
    Projection => 7
    Instance => 8
    Class => 9
    Method => 10
    Variable => 11
    Axiom => 12
    TacticDefinition => 13
    Abbreviation => 14
    Notation => 15
    Section => 16
    Binder => 17
  }
}

///|
#derive(Eq)
priv enum IndexEntry {
  Def(Array[(String, EntryType)])
  Ref(String, String, EntryType)
}

///|
/// Refers to the file being parsed.
let current_library : Ref[String] = Ref("")

///|
/// [deftable] stores only definitions and is used to build the index.
let deftable : OHashtbl[String, (String, EntryType)] = OHashtbl::create(
  97, caml_hash_string,
)

///|
/// [byidtable] is used to interpolate idents inside comments, which are
/// not globalized otherwise.
let byidtable : Map[String, (String, String, EntryType)] = Map([])

///|
/// [reftable] stores references and definitions.
let reftable : Map[(String, Int32), IndexEntry] = Map([])

///|
fn full_ident(sp : String, id : String) -> String {
  if sp != "<>" {
    if id != "<>" {
      sp + "." + id
    } else {
      sp
    }
  } else if id != "<>" {
    id
  } else {
    ""
  }
}

///|
fn hashtbl_append_def(
  t : Map[(String, Int32), IndexEntry],
  k : (String, Int32),
  v : (String, EntryType),
) -> Unit {
  match t.get(k) {
    Some(Def(l)) => {
      let l2 = l.copy()
      l2.push(v)
      t.set(k, Def(l2))
    }
    Some(Ref(_, _, _)) => t.set(k, Def([v]))
    None => t.set(k, Def([v]))
  }
}

///|
/// [add_def loc1 loc2 entry_type sp id]
fn add_def(
  loc1 : Int32,
  loc2 : Int32,
  ty : EntryType,
  sp : String,
  id : String,
) -> Unit {
  let fullid = full_ident(sp, id)
  let def = (fullid, ty)
  for loc in loc1..<=loc2 {
    hashtbl_append_def(reftable, (current_library.val, loc), def)
  }
  deftable.add(current_library.val, (fullid, ty))
  byidtable.set(id, (current_library.val, fullid, ty))
}

///|
/// [add_ref cur_mod loc lib_dp sp id entry_type]
fn add_ref(
  m : String,
  loc : Int32,
  m2 : String,
  sp : String,
  id : String,
  ty : EntryType,
) -> Unit {
  let fullid = full_ident(sp, id)
  if !reftable.contains((m, loc)) {
    reftable.set((m, loc), Ref(m2, fullid, ty))
  }
  let idx = if id == "<>" { m2 } else { id }
  if !byidtable.contains(idx) {
    byidtable.set(idx, (m2, fullid, ty))
  }
}

///|
/// [find m l]: what symbol coqtop said is located at [l] in [m].
fn find(m : String, l : Int32) -> IndexEntry? {
  reftable.get((m, l))
}

///|
/// [find_string s]: what data is referred to by some string.
fn find_string(s : String) -> IndexEntry? {
  match byidtable.get(s) {
    Some((m, s, t)) => Some(Ref(m, s, t))
    None => None
  }
}

// Rocq modules

///|
fn split_sp(s : String) -> (String, String) {
  let mut i = s.length() - 1
  while i >= 0 && bch(s, i) != '.' {
    i -= 1
  }
  if i < 0 {
    ("", s)
  } else {
    (bsub(s, 0, i), bsub(s, i + 1, s.length() - i - 1))
  }
}

///|
let modules : OHashtbl[String, String] = OHashtbl::create(97, caml_hash_string)

///|
let local_modules : Map[String, Unit] = Map([])

///|
/// [add_module m]
fn add_module(m : String) -> Unit {
  let (_, id) = split_sp(m)
  modules.add(id, m)
  local_modules.set(m, ())
}

///|
priv enum ModuleKind {
  Local
  External(String)
  Unknown
}

///|
let external_libraries : Ref[Array[(String, String)]] = Ref([])

///|
/// [add_external_library logicalpath url]
fn add_external_library(logicalpath : String, url : String) -> Unit {
  external_libraries.val = [(logicalpath, url)] + external_libraries.val
}

///|
fn find_external_library(logicalpath : String) -> String? {
  for e in external_libraries.val {
    let (l, u) = e
    if logicalpath.length() > l.length() &&
      bsub(logicalpath, 0, l.length() + 1) == l + "." {
      return Some(u)
    }
  }
  None
}

///|
fn init_coqlib_library() -> Unit {
  add_external_library("Corelib", prefs.val.corelib_url)
}

///|
fn find_module(m : String) -> ModuleKind {
  if local_modules.contains(m) {
    Local
  } else {
    match find_external_library(m) {
      Some(u) => External(u + "/" + m)
      None => Unknown
    }
  }
}

// Building indexes

///|
/// [type 'a index]
priv struct Idx[A] {
  idx_name : String
  idx_entries : Array[(Char, Array[(String, A)])]
  idx_size : Int32
}

///|
/// [Index.map]
fn[A, B] idx_map(f : (String, A) -> B, i : Idx[A]) -> Idx[B] {
  {
    idx_name: i.idx_name,
    idx_entries: i.idx_entries.map(cl => {
      (cl.0, cl.1.map(sx => (sx.0, f(sx.0, sx.1))))
    }),
    idx_size: i.idx_size,
  }
}

///|
/// A stable merge sort (OCaml's [List.sort]).
fn[A] stable_sort(l : Array[A], cmp : (A, A) -> Int32) -> Array[A] {
  let n = l.length()
  if n <= 1 {
    return l.copy()
  }
  let mid = n / 2
  let a = stable_sort(l[0:mid].to_owned(), cmp)
  let b = stable_sort(l[mid:n].to_owned(), cmp)
  let res = []
  let mut i = 0
  let mut j = 0
  while i < a.length() && j < b.length() {
    if cmp(a[i], b[j]) <= 0 {
      res.push(a[i])
      i += 1
    } else {
      res.push(b[j])
      j += 1
    }
  }
  while i < a.length() {
    res.push(a[i])
    i += 1
  }
  while j < b.length() {
    res.push(b[j])
    j += 1
  }
  res
}

///|
fn caml_hash_char(c : Char) -> Int32 {
  caml_hash_int(c.to_int())
}

///|
fn[A] sort_entries(
  el : Array[(String, A)],
) -> Array[(Char, Array[(String, A)])] raise {
  let t : OHashtbl[Char, Array[(String, A)]] = OHashtbl::create(
    97, caml_hash_char,
  )
  for c in "ABCDEFGHIJKLMNOPQRSTUVWXYZ_*" {
    t.add(c, [])
  }
  for e in el {
    let s = e.0
    if s.length() == 0 {
      raise @clib.InvalidArgument("index out of bounds")
    }
    let c = norm_char(bch(s, 0))
    let (c, l) = match t.find_opt(c) {
      Some(l) => (c, l)
      None => ('*', t.find_opt('*').unwrap())
    }
    t.replace(c, [e] + l)
  }
  let res = []
  t.iter((c, l) => {
    res.insert(0, (c, stable_sort(l, (a, b) => compare_string(a.0, b.0))))
  })
  stable_sort(res, (a, b) => compare_char(a.0, b.0))
}

///|
fn display_letter(c : Char) -> String {
  if c == '*' {
    "other"
  } else {
    c.to_string()
  }
}

///|
fn type_name(t : EntryType) -> String {
  match t {
    Library => {
      let ln = prefs.val.lib_name
      if ln != "" {
        lowercase_ascii(ln)
      } else {
        "library"
      }
    }
    Module => "module"
    Definition => "definition"
    Inductive => "inductive"
    Constructor => "constructor"
    Lemma => "lemma"
    Record => "record"
    Projection => "projection"
    Instance => "instance"
    Class => "class"
    Method => "method"
    Variable => "variable"
    Axiom => "axiom"
    TacticDefinition => "tactic"
    Abbreviation => "abbreviation"
    Notation => "notation"
    Section => "section"
    Binder => "binder"
  }
}

///|
/// [prepare_entry s t]: decodes the encoding of notations done by
/// [Dumpglob.cook_notation] (see upstream for the format).
fn prepare_entry(s : String, t : EntryType) -> String {
  match t {
    Notation => {
      let err = () => {
        eprint("Invalid notation in globalization file\n")
        @boot.exit(1)
      }
      let h = match bindex_from(s, 0, ':') {
        Some(h) => h
        None => err()
      }
      let i = match bindex_from(s, h + 1, ':') {
        Some(i) => i
        None => err()
      }
      let m = match bindex_from(s, i + 1, ':') {
        Some(m) => m
        None => err()
      }
      let entry = bsub(s, h + 1, i - h - 1)
      let sc = bsub(s, i + 1, m - i - 1)
      let ntn = StringBuilder()
      let mut j = m + 1
      let mut quoted = false
      let l = s.length() - 1
      while j <= l {
        if !quoted {
          match bch(s, j) {
            '_' => ntn.write_char(' ')
            'x' => ntn.write_char('_')
            '\'' => quoted = true
            _ => abort("assert false (Index.prepare_entry)")
          }
        } else if bch(s, j) == '\'' {
          if j == l || bch(s, j + 1) == '_' {
            quoted = false
          } else {
            j += 1
            ntn.write_char(bch(s, j))
          }
        } else {
          ntn.write_char(bch(s, j))
        }
        j += 1
      }
      let ntn = ntn.to_string()
      let ntn = if sc == "" { ntn } else { ntn + " (" + sc + ")" }
      if entry == "" {
        ntn
      } else {
        entry + ":" + ntn
      }
    }
    _ => s
  }
}

///|
fn include_entry(t : EntryType) -> Bool {
  match t {
    Binder => prefs.val.binder_index
    _ => true
  }
}

///|
fn caml_hash_entry_type(t : EntryType) -> Int32 {
  caml_hash_int(t.tag())
}

///|
/// [all_entries ()]: the global index and the per-kind indexes.
fn all_entries() -> (Idx[(String, EntryType)], Array[(EntryType, Idx[String])]) raise {
  let gl : Array[(String, (String, EntryType))] = []
  let add_g = (s : String, m : String, t : EntryType) => {
    gl.insert(0, (s, (m, t)))
  }
  let bt : OHashtbl[EntryType, Array[(String, String)]] = OHashtbl::create(
    11, caml_hash_entry_type,
  )
  let add_bt = (t : EntryType, s : String, m : String) => {
    let l = match bt.find_opt(t) {
      Some(l) => l
      None => []
    }
    bt.replace(t, [(s, m)] + l)
  }
  deftable.iter((m, st) => {
    let (s, t) = st
    if include_entry(t) {
      add_g(s, m, t)
      add_bt(t, s, m)
    }
  })
  modules.iter((id, m) => {
    add_g(id, m, Library)
    add_bt(Library, id, m)
  })
  let glob = {
    idx_name: "global",
    idx_entries: sort_entries(gl),
    idx_size: gl.length(),
  }
  let items : Array[(EntryType, Array[(String, String)])] = bt.fold(
    (t, e, l) => [(t, e)] + l,
    [],
  )
  let bytype = []
  for te in items {
    let (t, e) = te
    bytype.push(
      (
        t,
        {
          idx_name: type_name(t),
          idx_entries: sort_entries(e),
          idx_size: e.length(),
        },
      ),
    )
  }
  (glob, bytype)
}
