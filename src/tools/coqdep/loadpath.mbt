// Port of tools/coqdep/lib/loadpath.ml
//
// Deviations:
// - [Loadpath.Filename.t] is [LFilename], whose [Compare] is
//   [Filename.compare] (OCaml's [String.compare]); [FileSet] is an
//   immutable sorted set, added to as OCaml's [Set.add] (an element equal
//   to one already there is not added).
// - The four tables of [State.t] are hash maps keyed by the pair
//   [(from, suffix)] encoded as a string ([tbl_key]); OCaml's
//   [Hashtbl.add] shadows the previous binding and only [Hashtbl.find] is
//   used, so replacing the binding is equivalent.
// - The table of [register_dir_logpath] / [find_dir_logpath] is emptied at
//   the start of each run ([reset_dir_logpath]), as in a fresh process.
// - The [add_file] functions given to [add_directory] are closures of type
//   [(Bool, (String, Array[String]), String, Array[String], String) -> Unit] (the first
//   argument being the [recur] flag OCaml applies partially).
// - Logical paths ([dirpath]) are arrays; a [root] is a pair
//   [(String, Array[String])].

///|
/// [absolute_dir dir]
fn absolute_dir(dir : String) -> String raise SysErr {
  let current = sys_getcwd()
  sys_chdir(dir)
  let dir2 = sys_getcwd()
  sys_chdir(current)
  dir2
}

///|
/// [absolute_file_name ~filename_concat basename odir]
fn absolute_file_name(
  filename_concat~ : (String, String) -> String,
  basename : String,
  odir : String?,
) -> String raise SysErr {
  let dir = match odir {
    Some(dir) => dir
    None => "."
  }
  // XXX: Attention to System.(//) which does weird things and it is
  // not the same than Filename.concat ; using Filename.concat here
  // makes the windows build fail
  filename_concat(absolute_dir(dir), basename)
}

///|
let dir_logpath_tbl : @hashmap.HashMap[String, Array[String]] = @hashmap.HashMap([],
)

///|
fn reset_dir_logpath() -> Unit {
  dir_logpath_tbl.clear()
}

///|
/// [register_dir_logpath physdir logpath]
fn register_dir_logpath(
  physdir : String,
  logpath : Array[String],
) -> Unit raise SysErr {
  dir_logpath_tbl.set(absolute_dir(physdir), logpath)
}

///|
/// [find_dir_logpath physdir]: the logical path of directory [physdir] if
/// it has been given one, [Not_found] otherwise.
fn find_dir_logpath(physdir : String) -> Array[String] raise {
  match dir_logpath_tbl.get(absolute_dir(physdir)) {
    Some(l) => l
    None => raise @clib.NotFound
  }
}

///|
/// ['a subdir]
priv enum Subdir[A] {
  SubEmpty
  SubNode(Subdir[A], Subdir[A], Array[A])
}

///|
/// [iter_subdir f]
fn[A] iter_subdir(f : (A) -> Unit raise, s : Subdir[A]) -> Unit raise {
  match s {
    SubEmpty => ()
    SubNode(hd, tl, cur) => {
      iter_subdir(f, hd)
      iter_subdir(f, tl)
      cur.each(f)
    }
  }
}

///|
/// [add_directory recur add_file phys_dir log_dir]: visit all the
/// directories under [phys_dir], including it, in the same order as for
/// coqc in [System.all_subdirs] (see loadpath.ml).
fn add_directory(
  recur_ : Bool,
  add_file : ((String, Array[String]), String, Array[String], String) -> Unit raise,
  phys_dir : String,
  log_dir : Array[String],
) -> Unit raise {
  let root = (phys_dir, log_dir)
  let (curdirfiles, subdirfiles) = add_directory_aux(recur_, phys_dir, log_dir)
  iter_subdir(
    (x : (String, Array[String], String)) => add_file(root, x.0, x.1, x.2),
    subdirfiles,
  )
  curdirfiles.each(x => add_file(root, x.0, x.1, x.2))
}

///|
/// [aux] of [add_directory]; the files of the directory are in reverse
/// order (OCaml's [curdirfiles] list, prepended).
fn add_directory_aux(
  recur_ : Bool,
  phys_dir : String,
  log_dir : Array[String],
) -> (
  Array[(String, Array[String], String)],
  Subdir[(String, Array[String], String)],
) raise {
  if exists_dir(phys_dir) {
    register_dir_logpath(phys_dir, log_dir)
    let curdirfiles = []
    let mut subdirfiles = SubEmpty
    let f = (k : FileKind) => {
      match k {
        FileDir(phys_f, f) =>
          if recur_ {
            let (ncurdirfiles, nsubdirfiles) = add_directory_aux(
              recur_,
              phys_f,
              [..log_dir, f],
            )
            subdirfiles = SubNode(subdirfiles, nsubdirfiles, ncurdirfiles)
          }
        FileRegular(f) => curdirfiles.insert(0, (phys_dir, log_dir, f))
      }
    }
    // [all_files]: extra dependencies need not be named like modules
    process_directory(all_files=true, f, phys_dir)
    (curdirfiles, subdirfiles)
  } else {
    warn_cannot_open_dir.warn(phys_dir)
    ([], SubEmpty)
  }
}

///|
/// [get_extension f l]: whether [f] has one of the extensions listed in
/// [l]: [f] without its extension, and the extension; [(f, "")] when none
/// matches.
fn get_extension(f : String, l : Array[String]) -> (String, String) {
  for s in l {
    if @boot.Filename::check_suffix(f, s) {
      return (filename_chop_suffix(f, s), s)
    }
  }
  (f, "")
}

///|
/// [suffixes full l]: the suffixes of a logical path together with the
/// length of the missing part.
fn suffixes(full : Bool, l : ArrayView[String]) -> Array[(Bool, Array[String])] {
  match l {
    [] => abort("assert false")
    [name] => [(full, [name])]
    [_, .. suffix] => [(full, l.to_owned()), ..suffixes(false, suffix)]
  }
}

///|
/// [cuts recur l]: all the pairs [(from, suffs)] such that a logical path
/// decomposes into [from @ ... @ suff] for some [suff] in [suffs].
fn cuts(
  recur_ : Bool,
  l : ArrayView[String],
) -> Array[(Array[String], Array[(Bool, Array[String])])] {
  match l {
    [] => []
    [dir] => [([], [(true, [dir])])]
    [dir, .. tail] => {
      let first = (
        [],
        if recur_ {
          suffixes(true, l)
        } else {
          [(true, l.to_owned())]
        },
      )
      [first, ..cuts(true, tail).map(x => ([dir, ..x.0], x.1))]
    }
  }
}

///|
/// [Loadpath.Filename.t]
#derive(Eq, Debug)
struct LFilename {
  user : String
  dir : String // absolute path, normalized through absolute_dir
  basename : String
}

///|
/// [Filename.make s]
fn LFilename::make(s : String) -> LFilename raise SysErr {
  let dir = absolute_dir(@boot.Filename::dirname(s))
  // See the proviso in {!absolute_file_name}
  let basename = @boot.Filename::basename(s)
  { user: s, dir, basename, }
}

///|
/// [Filename.compare]
impl Compare for LFilename with fn compare(f1, f2) {
  let c = @clib.CString::compare(f1.basename, f2.basename)
  if c != 0 {
    c
  } else {
    @clib.CString::compare(f1.dir, f2.dir)
  }
}

///|
/// [Filename.repr]
fn LFilename::repr(f : LFilename) -> String {
  f.user
}

///|
/// [Filename.dirname]
fn LFilename::dirname(f : LFilename) -> String {
  f.dir
}

///|
/// [FileSet.add f s] (OCaml's [Set.add]: [s] if an equal element is there).
fn fileset_add(
  f : LFilename,
  s : @sorted_set.SortedSet[LFilename],
) -> @sorted_set.SortedSet[LFilename] {
  if s.contains(f) {
    s
  } else {
    s.insert(f)
  }
}

///|
/// [fileset]
priv struct Fileset {
  point : LFilename
  files : @sorted_set.SortedSet[LFilename] // guaranteed to contain [point]
}

///|
/// [result]
priv enum LpResult {
  ExactMatches(Fileset)
  PartialMatchesInSameRoot((String, Array[String]), Fileset)
}

///|
/// [State.t]
priv struct LpState {
  vfiles : @hashmap.HashMap[String, LpResult]
  coqlib : @hashmap.HashMap[String, LpResult]
  other : @hashmap.HashMap[String, LpResult]
  coqlibother : @hashmap.HashMap[String, LpResult]
  boot : Bool
  mut worker : String?
}

///|
/// [State.make ~worker ~boot]
fn LpState::make(worker~ : String?, boot~ : Bool) -> LpState {
  {
    vfiles: @hashmap.HashMap([]),
    coqlib: @hashmap.HashMap([]),
    other: @hashmap.HashMap([]),
    coqlibother: @hashmap.HashMap([]),
    boot,
    worker,
  }
}

///|
/// The key of [(from, s)] in the tables.
fn tbl_key(from : Array[String], s : Array[String]) -> String {
  from.join("\u{0}") + "\u{1}" + s.join("\u{0}")
}

///|
/// [get_worker_path st]
fn get_worker_path(st : LpState) -> String raise {
  match st.worker {
    Some(w) => w
    None => {
      let w = get_worker_path_internal()
      st.worker = Some(w)
      w
    }
  }
}

///|
/// [singleton f]
fn fs_singleton(f : LFilename) -> Fileset {
  { point: f, files: @sorted_set.SortedSet::singleton(f), }
}

///|
/// [add_set f l]
fn fs_add_set(f : LFilename, l : Fileset) -> Fileset {
  { point: f, files: fileset_add(f, l.files), }
}

///|
/// [root = root']
fn root_equal(
  r1 : (String, Array[String]),
  r2 : (String, Array[String]),
) -> Bool {
  r1.0 == r2.0 && r1.1 == r2.1
}

///|
/// [insert_key root (full, f) m]
fn insert_key(
  root : (String, Array[String]),
  full : Bool,
  f : LFilename,
  m : LpResult,
) -> LpResult {
  // An exact match takes precedence over non-exact matches
  match (full, m) {
    (true, ExactMatches(l)) => ExactMatches(fs_add_set(f, l)) // We add a conflict
    (true, PartialMatchesInSameRoot(_, _)) => ExactMatches(fs_singleton(f)) // We give priority to exact match
    (false, ExactMatches(_)) => m // We keep the exact match
    (false, PartialMatchesInSameRoot(root2, l)) =>
      PartialMatchesInSameRoot(
        root,
        if root_equal(root, root2) {
          fs_add_set(f, l)
        } else {
          fs_singleton(f)
        },
      )
  }
}

///|
/// [safe_add_key q root key (full, f)]
fn safe_add_key(
  q : @hashmap.HashMap[String, LpResult],
  root : (String, Array[String]),
  key : String,
  full : Bool,
  f : LFilename,
) -> Unit {
  match q.get(key) {
    Some(l) => q.set(key, insert_key(root, full, f, l))
    None =>
      q.set(
        key,
        if full {
          ExactMatches(fs_singleton(f))
        } else {
          PartialMatchesInSameRoot(root, fs_singleton(f))
        },
      )
  }
}

///|
/// [safe_add q root ((from, suffixes), file)]
fn safe_add(
  q : @hashmap.HashMap[String, LpResult],
  root : (String, Array[String]),
  from : Array[String],
  suffixes : Array[(Bool, Array[String])],
  file : LFilename,
) -> Unit {
  for x in suffixes {
    let (full, suff) = x
    safe_add_key(q, root, tbl_key(from, suff), full, file)
  }
}

///|
/// [search_table table ?from s]
fn search_table(
  table : @hashmap.HashMap[String, LpResult],
  from? : Array[String],
  s : Array[String],
) -> LpResult raise @clib.NotFound {
  let from = match from {
    Some(f) => f
    None => []
  }
  match table.get(tbl_key(from, s)) {
    Some(r) => r
    None => raise @clib.NotFound
  }
}

///|
/// [search_v_known st ?from s]
fn search_v_known(
  st : LpState,
  from? : Array[String],
  s : Array[String],
) -> LpResult? {
  Some(search_table(st.vfiles, from?, s)) catch {
    _ => None
  }
}

///|
/// [search_other_known st ?from s]
fn search_other_known(
  st : LpState,
  from? : Array[String],
  s : Array[String],
) -> LpResult? {
  Some(search_table(st.other, from?, s)) catch {
    _ => None
  }
}

///|
/// [is_in_coqlib st ?from s]
fn is_in_coqlib(st : LpState, from? : Array[String], s : Array[String]) -> Bool {
  if st.coqlib.get(tbl_key(from.unwrap_or([]), s)) is Some(_) {
    return true
  }
  match from {
    Some(_) => false
    None => st.coqlib.get(tbl_key(["Stdlib"], s)) is Some(_)
  }
}

///|
/// [is_other_in_coqlib st ~from s]
fn is_other_in_coqlib(
  st : LpState,
  from~ : Array[String],
  s : Array[String],
) -> Bool {
  st.coqlibother.get(tbl_key(from, s)) is Some(_)
}

///|
/// [add_paths recur root table phys_dir log_dir basename]
fn add_paths(
  recur_ : Bool,
  root : (String, Array[String]),
  table : @hashmap.HashMap[String, LpResult],
  phys_dir : String,
  log_dir : Array[String],
  basename : String,
) -> Unit raise SysErr {
  let name = [..log_dir, basename]
  let file = sys_slash(phys_dir, basename)
  let paths = cuts(recur_, name)
  let file = LFilename::make(file)
  for n in paths {
    safe_add(table, root, n.0, n.1, file)
  }
}

///|
/// [add_coqlib_known st recur root phys_dir log_dir f]
fn add_coqlib_known(
  st : LpState,
) -> (Bool, (String, Array[String]), String, Array[String], String) -> Unit raise SysErr {
  fn(recur_, _root, phys_dir, log_dir, f) raise SysErr {
    let root = (phys_dir, log_dir)
    match get_extension(f, [".vo", ".vos"]) {
      (basename, ".vo" | ".vos") =>
        add_paths(recur_, root, st.coqlib, phys_dir, log_dir, basename)
      (f, _) => add_paths(recur_, root, st.coqlibother, phys_dir, log_dir, f)
    }
  }
}

///|
/// [add_known st recur root phys_dir log_dir f]
fn add_known(
  st : LpState,
) -> (Bool, (String, Array[String]), String, Array[String], String) -> Unit raise SysErr {
  fn(recur_, root, phys_dir, log_dir, f) raise SysErr {
    match get_extension(f, [".v", ".vo", ".vos"]) {
      (basename, ".v") =>
        add_paths(recur_, root, st.vfiles, phys_dir, log_dir, basename)
      (basename, ".vo" | ".vos") if !st.boot =>
        add_paths(recur_, root, st.vfiles, phys_dir, log_dir, basename)
      (f, _) => add_paths(recur_, root, st.other, phys_dir, log_dir, f)
    }
  }
}

///|
/// [add_norec_dir_import add_file phys_dir log_dir]: simply add this
/// directory and imports it, no subdirs. This is used by the implicit
/// adding of the current path (which is not recursive).
fn add_norec_dir_import(
  add_file : (Bool, (String, Array[String]), String, Array[String], String) -> Unit raise SysErr,
  phys_dir : String,
  log_dir : Array[String],
) -> Unit raise {
  add_directory(
    false,
    (r, p, l, f) => add_file(true, r, p, l, f),
    phys_dir,
    log_dir,
  )
}

///|
/// [add_rec_dir_no_import add_file phys_dir log_dir]: -Q semantic: go in
/// subdirs but only full logical paths are known.
fn add_rec_dir_no_import(
  add_file : (Bool, (String, Array[String]), String, Array[String], String) -> Unit raise SysErr,
  phys_dir : String,
  log_dir : Array[String],
) -> Unit raise {
  add_directory(
    true,
    (r, p, l, f) => add_file(false, r, p, l, f),
    phys_dir,
    log_dir,
  )
}

///|
/// [add_rec_dir_import add_file phys_dir log_dir]: -R semantic: go in
/// subdirs and suffixes of logical paths are known.
fn add_rec_dir_import(
  add_file : (Bool, (String, Array[String]), String, Array[String], String) -> Unit raise SysErr,
  phys_dir : String,
  log_dir : Array[String],
) -> Unit raise {
  add_directory(
    true,
    (r, p, l, f) => add_file(true, r, p, l, f),
    phys_dir,
    log_dir,
  )
}

///|
/// [split_period]: [Str.split (Str.regexp_string ".")] (no empty pieces).
fn split_period(s : String) -> Array[String] {
  s.split(".").filter(x => x != "").map(x => x.to_owned()).to_array()
}

///|
/// [add_current_dir st dir]
fn add_current_dir(st : LpState, dir : String) -> Unit raise {
  add_norec_dir_import(add_known(st), dir, [])
}

///|
/// [add_q_include st path l]
fn add_q_include(st : LpState, path : String, l : String) -> Unit raise {
  add_rec_dir_no_import(add_known(st), path, split_period(l))
}

///|
/// [add_r_include st path l]
fn add_r_include(st : LpState, path : String, l : String) -> Unit raise {
  add_rec_dir_import(add_known(st), path, split_period(l))
}
