// Port of checker/checkLibrary.ml: load paths, location and interning of
// compiled libraries, and the re-checking loop.
//
// Validation of compiled libraries. Upstream reads the segments of a .vo
// file with its own unmarshaller ([Analyze.parse_channel]), checks their
// MD5, then checks the shape of the data against a description of the
// types ([Validate.validate] with [Values.v_libsum], [v_lib],
// [v_opaquetable]) before trusting the OCaml values ([Analyze.instantiate]
// and [Obj.obj]): [Marshal] would otherwise happily build ill-typed values
// from a crafted file. In this port the segments are VoCodec-encoded
// (PORTING.md, "Compiled libraries (.vo): VoCodec instead of Marshal"):
// their decoders check every tag, index, length and string and build only
// well-typed values, so decoding a segment IS its validation, and
// values.ml, validate.ml and analyze.ml have no counterpart (their role is
// played by the decoders of src/clib, src/kernel and src/vernac). A segment
// whose MD5 does not match is upstream's "Corrupted file" user error; a
// segment that does not decode is upstream's validation failure
// ([Failure "Validation failed: MSG"], MSG being the decoder's message). As
// upstream, what is validated is only the shape of the data: the meaning
// (the declarations) is re-checked by the kernel ([Safe_checking]).
//
// Deviations:
// - The libraries of the "Dep" mode are decoded all the same (there is no
//   cheaper unchecked way to read them); a decoding error there is the
//   corrupted-file error of [System.marshal_in].
// - The "library" segment is decoded whole, library objects included,
//   through the decoders registered by the linked packages (vernac and the
//   plugins: the rocq executable links all of them), as Library does.
// - Opaque proofs: as upstream, the "opaques" segment is read and decoded
//   (hence validated), kept in [library_opaques] and registered in
//   [opaque_tables], where [indirect_accessor] (mod_checking.mbt) finds the
//   proofs of the loaded libraries. Proofs cooked by discharge are stored
//   in the "library" segment (discharge is eager in the port, see
//   PORTING.md, Kernel: Opaque proofs).
// - [LibrarySet]/[LibraryMap] are sorted sets/maps of [ChkLib], whose order
//   is upstream's [LibraryOrdered.compare] (lexicographic on the outermost
//   first identifiers, with OCaml's string order).
// - [section_path.dirpath] is stored outermost first (upstream: innermost
//   first), as the port's [DirPath] (PORTING.md, Library).
// - The file system is reached through moonbitlang/x/fs (reading .vo
//   files) and the file system hook of src/vernac ([CUnix.canonical_path_
//   name], [System.where_in_path], [all_subdirs]), installed by the driver.
// - [NewProfile.profile] wrappers are dropped.

///|
fn chk_pp(pp : @lib.Pp) -> Unit {
  @lib.Feedback::msg_notice(pp)
}

///|
fn chk_pr_dirpath(dp : @kernel.DirPath) -> @lib.Pp {
  @lib.str(dp.to_string_ocaml())
}

///|
/// [default_root_prefix]
pub fn default_root_prefix() -> @kernel.DirPath {
  @kernel.DirPath::empty()
}

///|
/// [split_dirpath d]: the prefix and the last identifier ([List.hd],
/// evaluated first, fails on an empty path).
fn chk_split_dirpath(d : @kernel.DirPath) -> (@kernel.DirPath, String) raise {
  let n = d.ids.length()
  if n == 0 {
    raise Failure("hd")
  }
  (@kernel.DirPath::make(d.ids[0:n - 1].to_owned()), d.ids[n - 1])
}

///|
/// [extend_dirpath p id]
fn chk_extend_dirpath(p : @kernel.DirPath, id : String) -> @kernel.DirPath {
  let ids = p.ids.copy()
  ids.push(id)
  @kernel.DirPath::make(ids)
}

///|
/// [section_path] ([dirpath] outermost first, see the header).
#derive(Debug)
pub(all) struct SectionPath {
  dirpath : Array[String]
  basename : String
}

///|
/// [object_file]
#derive(Debug)
pub(all) enum ObjectFile {
  PhysicalFile(String)
  LogicalFile(SectionPath)
}

///|
/// [dir_of_path p] ([List.map Id.of_string] on the innermost first list:
/// the identifiers are checked from the last one).
fn chk_dir_of_path(p : SectionPath) -> @kernel.DirPath raise {
  for i = p.dirpath.length() - 1; i >= 0; i = i - 1 {
    chk_id_of_string(p.dirpath[i]) |> ignore
  }
  @kernel.DirPath::make(p.dirpath)
}

///|
fn chk_path_of_dirpath(dir : @kernel.DirPath) -> SectionPath raise {
  let n = dir.ids.length()
  if n == 0 {
    raise Failure("path_of_dirpath")
  }
  { dirpath: dir.ids[0:n - 1].to_owned(), basename: dir.ids[n - 1], }
}

///|
fn chk_pr_dirlist(dp : Array[String]) -> @lib.Pp {
  @lib.prlist_with_sep(() => @lib.str("."), @lib.str, @list.List(dp))
}

///|
fn chk_pr_path(sp : SectionPath) -> @lib.Pp {
  if sp.dirpath.is_empty() {
    @lib.str(sp.basename)
  } else {
    chk_pr_dirlist(sp.dirpath) + @lib.str(".") + @lib.str(sp.basename)
  }
}

// ---------------------------------------------------------------------------
// Modules loaded in memory

///|
/// [library_t]
pub(all) struct LibraryT {
  library_name : @kernel.DirPath
  library_filename : String
  library_compiled : @kernel.CompiledLibrary
  library_opaques : @vernac.OpaqueDisk
  library_deps : Array[(@kernel.DirPath, @kernel.VoDigest)]
  library_digest : @kernel.VoDigest
}

///|
/// A library name ordered by [LibraryOrdered.compare].
#derive(Eq)
priv struct ChkLib(@kernel.DirPath)

///|
impl Compare for ChkLib with fn compare(a, b) {
  let a = a.0.ids
  let b = b.0.ids
  let n = if a.length() < b.length() { a.length() } else { b.length() }
  for i in 0..<n {
    let c = @clib.CString::compare(a[i], b[i])
    if c != 0 {
      return c
    }
  }
  a.length().compare(b.length())
}

///|
/// [libraries_table]: a map from names to loaded libraries.
let chk_libraries_table : Ref[@sorted_map.SortedMap[ChkLib, LibraryT]] = Ref(
  @sorted_map.SortedMap::empty(),
)

///|
/// [opaque_tables]: a map from library names to their tables of opaque
/// terms.
let chk_opaque_tables : Ref[@sorted_map.SortedMap[ChkLib, @vernac.OpaqueDisk]] = Ref(
  @sorted_map.SortedMap::empty(),
)

///|
/// [access_opaque_table dp i]: the entry [i] of the table of [dp] (a handle
/// outside the table of a validated library is an anomaly, upstream's
/// [assert]).
fn chk_access_opaque_table(
  dp : @kernel.DirPath,
  i : Int32,
) -> ((@kernel.Constr, @kernel.DelayedUniverses), Bool)? {
  match chk_opaque_tables.val.get(ChkLib(dp)) {
    None => abort("CheckLibrary.access_opaque_table: assert false")
    Some(t) => {
      guard 0 <= i && i < t.length() else {
        abort("CheckLibrary.access_opaque_table: assert false")
      }
      @vernac.get_opaque_disk(i, t)
    }
  }
}

///|
fn chk_find_library(dir : @kernel.DirPath) -> LibraryT? {
  chk_libraries_table.val.get(ChkLib(dir))
}

///|
fn chk_register_loaded_library(m : LibraryT) -> Unit {
  chk_libraries_table.val = chk_libraries_table.val.insert(
    ChkLib(m.library_name),
    m,
  )
}

///|
/// [check_one_lib ~output_context admit (senv, axioms) (dir, m)]
fn chk_check_one_lib(
  output_context~ : Bool,
  admit : @sorted_set.SortedSet[ChkLib],
  acc : (@kernel.SafeEnvironment, Axioms),
  dm : (@kernel.DirPath, LibraryT),
) -> (@kernel.SafeEnvironment, Axioms) raise {
  let (senv, axioms) = acc
  let (dir, m) = dm
  let md = m.library_compiled
  let dig = m.library_digest
  // Look up if the library is to be admitted correct. We could also check
  // if it carries a validation certificate (yet to be implemented).
  let senv = if admit.contains(ChkLib(dir)) {
    chk_if_verbose(() => @lib.str("Admitting library: ") + chk_pr_dirpath(dir))
    unsafe_import(senv, md, dig)
  } else {
    chk_if_verbose(() => @lib.str("Checking library: ") + chk_pr_dirpath(dir))
    import_(senv, md, dig)
  }
  let axioms = if output_context {
    collect_library_axioms(axioms, md)
  } else {
    axioms
  }
  chk_register_loaded_library(m)
  (senv, axioms)
}

// ---------------------------------------------------------------------------
// Load path. Mapping from physical to logical paths etc.

///|
/// [load_paths]: the physical and logical paths (most recent first).
let chk_load_paths : Ref[(@list.List[String], @list.List[@kernel.DirPath])] = Ref(
  (@list.List([]), @list.List([])),
)

///|
/// [List.filter2 p physical logical]
fn chk_filter2(
  p : (String, @kernel.DirPath) -> Bool,
) -> (@list.List[String], @list.List[@kernel.DirPath]) {
  let (physical, logical) = chk_load_paths.val
  let ps = []
  let ls = []
  for pd in physical.zip(logical) {
    if p(pd.0, pd.1) {
      ps.push(pd.0)
      ls.push(pd.1)
    }
  }
  (@list.List(ps), @list.List(ls))
}

///|
/// [find_logical_path phys_dir]
fn chk_find_logical_path(phys_dir : String) -> @kernel.DirPath raise {
  let phys_dir = @vernac.canonical_path_name(phys_dir)
  let (_, l) = chk_filter2((p, _) => p == phys_dir)
  match l {
    More(dir, tail=Empty) => dir
    Empty => default_root_prefix()
    _ =>
      @lib.anomaly(
        @lib.str("Two logical paths are associated to " + phys_dir + "."),
      )
  }
}

///|
/// [remove_load_path dir]
fn chk_remove_load_path(dir : String) -> Unit {
  chk_load_paths.val = chk_filter2((p, _) => p != dir)
}

///|
/// [add_load_path (phys_path, rocq_path)]
pub fn add_load_path(
  phys_path : String,
  rocq_path : @kernel.DirPath,
) -> Unit raise {
  if @lib.CDebug::get_flag(@lib.CDebug::misc()) {
    @lib.Feedback::msg_notice(
      @lib.str("path: ") +
      chk_pr_dirpath(rocq_path) +
      @lib.str(" ->") +
      @lib.spc() +
      @lib.str(phys_path),
    )
  }
  let phys_path = @vernac.canonical_path_name(phys_path)
  let (_, l) = chk_filter2((p, _) => p == phys_path)
  match l {
    More(dir, tail=Empty) =>
      if rocq_path != dir &&
        // If this is not the default -I . to coqtop
        !(phys_path == @vernac.canonical_path_name(".") &&
        rocq_path == default_root_prefix()) {
        // Assume the user is concerned by library naming
        if dir != default_root_prefix() {
          @lib.Feedback::msg_warning(
            @lib.str(phys_path) +
            @lib.strbrk(" was previously bound to ") +
            chk_pr_dirpath(dir) +
            @lib.strbrk("; it is remapped to ") +
            chk_pr_dirpath(rocq_path),
          )
        }
        chk_remove_load_path(phys_path)
        let (ps, ls) = chk_load_paths.val
        chk_load_paths.val = (ps.prepend(phys_path), ls.prepend(rocq_path))
      }
    Empty => {
      let (ps, ls) = chk_load_paths.val
      chk_load_paths.val = (ps.prepend(phys_path), ls.prepend(rocq_path))
    }
    _ =>
      @lib.anomaly(
        @lib.str("Two logical paths are associated to " + phys_path + "."),
      )
  }
}

///|
/// [load_paths_of_dir_path dir]
fn chk_load_paths_of_dir_path(dir : @kernel.DirPath) -> @list.List[String] {
  chk_filter2((_, d) => d == dir).0
}

// ---------------------------------------------------------------------------
// Locate absolute or partially qualified library names in the path

///|
priv suberror ChkLocateError {
  LibUnmappedDir
  LibNotFound
}

///|
/// [locate_absolute_library dir]
fn chk_locate_absolute_library(
  dir : @kernel.DirPath,
) -> (@kernel.DirPath, String) raise {
  // Search in loadpath
  let (pref, base) = chk_split_dirpath(dir)
  let loadpath = chk_load_paths_of_dir_path(pref)
  if loadpath.is_empty() {
    raise LibUnmappedDir
  }
  let name = base + ".vo"
  match @vernac.system_where_in_path(warn=false, loadpath, name) {
    Some((_, file)) => (dir, file)
    None =>
      // Last chance, removed from the file system but still in memory
      match chk_find_library(dir) {
        Some(m) => (dir, m.library_filename)
        None => raise LibNotFound
      }
  }
}

///|
/// [locate_qualified_library qid]
fn chk_locate_qualified_library(
  qid : SectionPath,
) -> (@kernel.DirPath, String) raise {
  // we assume qid is an absolute dirpath
  let loadpath = chk_load_paths_of_dir_path(chk_dir_of_path(qid))
  if loadpath.is_empty() {
    raise LibUnmappedDir
  }
  let name = qid.basename + ".vo"
  match @vernac.system_where_in_path(loadpath, name) {
    None => raise LibNotFound
    Some((path, file)) => {
      // (right to left: [Id.of_string qid.basename] first)
      let base = chk_id_of_string(qid.basename)
      let dir = chk_extend_dirpath(chk_find_logical_path(path), base)
      // Look if loaded
      match chk_find_library(dir) {
        Some(m) => (dir, m.library_filename)
        None => (dir, file)
      }
    }
  }
}

///|
fn[T] chk_error_unmapped_dir(qid : SectionPath) -> T raise {
  let prefix = qid.dirpath
  @lib.user_err(
    @lib.str("Cannot load ") +
    chk_pr_path(qid) +
    @lib.str(":") +
    @lib.spc() +
    @lib.str("no physical path bound to") +
    @lib.spc() +
    chk_pr_dirlist(prefix) +
    @lib.str(".") +
    @lib.fnl(),
  )
}

///|
fn[T] chk_error_lib_not_found(qid : SectionPath) -> T raise {
  @lib.user_err(
    @lib.str("Cannot find library ") +
    chk_pr_path(qid) +
    @lib.str(" in loadpath."),
  )
}

///|
/// [try_locate_absolute_library dir]
fn chk_try_locate_absolute_library(
  dir : @kernel.DirPath,
) -> (@kernel.DirPath, String) raise {
  chk_locate_absolute_library(dir) catch {
    LibUnmappedDir => chk_error_unmapped_dir(chk_path_of_dirpath(dir))
    LibNotFound => chk_error_lib_not_found(chk_path_of_dirpath(dir))
    e => raise e
  }
}

///|
/// [Id.of_string]: an invalid identifier is the user error of
/// [Id.check_valid] (the message of [Unicode.ident_refutation]).
fn chk_id_of_string(s : String) -> String raise {
  match @clib.Unicode::ident_refutation(s) {
    None => s
    Some((_, msg)) => @lib.user_err(@lib.str(msg))
  }
}

///|
/// [try_locate_qualified_library lib]
fn chk_try_locate_qualified_library(
  lib : ObjectFile,
) -> (@kernel.DirPath, String) raise {
  match lib {
    PhysicalFile(f) => {
      if !@fs.path_exists(f) {
        @lib.user_err(@lib.str(f) + @lib.str(": file not found."))
      }
      let dir = @boot.Filename::dirname(f)
      let base = @boot.Filename::chop_extension(@boot.Filename::basename(f))
      // (right to left: [Id.of_string base] first)
      let base = chk_id_of_string(base)
      let dir = chk_extend_dirpath(chk_find_logical_path(dir), base)
      (dir, f)
    }
    LogicalFile(qid) =>
      chk_locate_qualified_library(qid) catch {
        LibUnmappedDir => chk_error_unmapped_dir(qid)
        LibNotFound => chk_error_lib_not_found(qid)
        e => raise e
      }
  }
}

// ---------------------------------------------------------------------------
// Internalise libraries

///|
fn chk_name_clash_message(
  dir : @kernel.DirPath,
  mdir : @kernel.DirPath,
  f : String,
) -> @lib.Pp {
  @lib.str("The file " + f + " contains library") +
  @lib.spc() +
  chk_pr_dirpath(mdir) +
  @lib.spc() +
  @lib.str("and not library") +
  @lib.spc() +
  chk_pr_dirpath(dir)
}

///|
/// [intern_mode]: [Rec] = standard, [Root] = -norec, [Dep] = dependency of
/// norec.
#derive(Eq)
priv enum ChkInternMode {
  Rec
  Root
  Dep
}

///|
/// [depgraph]: the dependencies of the interned libraries.
let chk_depgraph : Ref[
  @sorted_map.SortedMap[ChkLib, Array[(@kernel.DirPath, @kernel.VoDigest)]],
] = Ref(@sorted_map.SortedMap::empty())

///|
/// [marshal_in_segment ~validate ~value ~segment f ch]: the data of a
/// segment, decoded (see the header).
fn[T : @clib.VoCodec] chk_marshal_in_segment(
  validate~ : Bool,
  ch : @lib.ObjFileIn,
  segment : String,
  f : String,
) -> (T, String) raise {
  if validate {
    let (data, hash) = ch.get_segment(segment) catch {
      e =>
        if @lib.CErrors::noncritical(e) {
          @lib.user_err(@lib.str("Corrupted file ") + @lib.quote(@lib.str(f)))
        } else {
          raise e
        }
    }
    let v : T = @clib.vo_of_bytes(data) catch {
      @clib.VoDecodeError(msg) => raise Failure("Validation failed: " + msg)
    }
    (v, hash)
  } else {
    let (data, hash) = ch.get_segment(segment)
    let v : T = @clib.vo_of_bytes(data) catch {
      @clib.VoDecodeError(msg) => @lib.ObjFile::error_corrupted(f, msg)
    }
    (v, hash)
  }
}

///|
/// [System.check_caml_version ~caml ~file]
fn chk_check_caml_version(caml~ : String, file~ : String) -> Unit raise {
  if @vernac.lib_caml_version != caml {
    @lib.user_err(
      @lib.str("The file " + file + " was compiled with OCaml") +
      @lib.spc() +
      @lib.str(caml) +
      @lib.spc() +
      @lib.str("while this instance of Rocq was compiled with OCaml") +
      @lib.spc() +
      @lib.str(@vernac.lib_caml_version) +
      @lib.str(".") +
      @lib.spc() +
      @lib.str(
        "Rocq object files need to be compiled with the same OCaml toolchain to be compatible.",
      ),
    )
  }
}

///|
/// [raw_intern_library f] ([ObjFile.open_in ~file:f]): the [Sys_error] of
/// reading the file is a corrupted file, as upstream.
fn chk_raw_intern_library(f : String) -> @lib.ObjFileIn raise {
  let data = @fs.read_file_to_bytes(f) catch {
    @fs.IOError(msg) => @lib.ObjFile::error_corrupted(f, chk_io_message(f, msg))
  }
  @lib.ObjFile::open_in(file=f, data)
}

///|
/// The OCaml [Sys_error] message ("FILE: strerror(errno)") of a
/// moonbitlang/x/fs error on [f]: its message is "operation path:
/// strerror (errno)" (as in src/toplevel/os_hooks.mbt).
fn chk_io_message(f : String, msg : String) -> String {
  if msg.has_suffix(")") {
    match msg.rev_find(" (") {
      Some(i) => {
        let code = msg.unsafe_substring(start=i + 2, end=msg.length() - 1)
        let mut errno = 0
        for c in code {
          guard c >= '0' && c <= '9' && errno < 100000 else {
            errno = 0
            break
          }
          errno = errno * 10 + (c.to_int() - '0'.to_int())
        }
        if errno > 0 {
          return f + ": " + @sysio.strerror(errno)
        }
      }
      None => ()
    }
  }
  f + ": " + msg
}

///|
/// [intern_from_file ~intern_mode ~validated (dir, f)]
fn chk_intern_from_file(
  intern_mode~ : ChkInternMode,
  validated~ : @sorted_set.SortedSet[ChkLib],
  dir : @kernel.DirPath,
  f : String,
) -> LibraryT raise {
  let validate = intern_mode != Dep || validated.contains(ChkLib(dir))
  chk_if_verbose(() => @lib.str("[intern ") + @lib.str(f) + @lib.str(" ..."))
  let (sd, md, table, digest) = try {
    // Read the metadata of the file, then the data
    let ch = @lib.ObjFile::with_magic_number_check(() => {
      chk_raw_intern_library(f)
    })
    let (sd, _) : (@vernac.LibrarySummaryDisk, String) = chk_marshal_in_segment(
      validate~,
      ch,
      "summary",
      f,
    )
    let (md, md_hash) : (@vernac.LibraryDisk, String) = chk_marshal_in_segment(
      validate~,
      ch,
      "library",
      f,
    )
    let (table, _) : (@vernac.OpaqueDisk, String) = chk_marshal_in_segment(
      validate~,
      ch,
      "opaques",
      f,
    )
    chk_check_caml_version(caml=sd.md_ocaml, file=f)
    if dir != sd.md_name {
      @lib.user_err(chk_name_clash_message(dir, sd.md_name, f))
    }
    chk_if_verbose(() => @lib.str(" done]") + @lib.fnl())
    let digest : @kernel.VoDigest = Dvo_or_vi(md_hash)
    (sd, md, table, digest)
  } catch {
    e => {
      chk_if_verbose(() => @lib.str(" failed!]") + @lib.fnl())
      raise e
    }
  }
  chk_opaque_tables.val = chk_opaque_tables.val.insert(
    ChkLib(sd.md_name),
    table,
  )
  chk_depgraph.val = chk_depgraph.val.insert(ChkLib(sd.md_name), sd.md_deps)
  {
    library_name: sd.md_name,
    library_filename: f,
    library_compiled: md.md_compiled,
    library_opaques: table,
    library_deps: sd.md_deps,
    library_digest: digest,
  }
}

///|
/// [List.mem_assoc_f DirPath.equal dir needed]
fn chk_mem_assoc(
  dir : @kernel.DirPath,
  needed : @list.List[(@kernel.DirPath, LibraryT)],
) -> Bool {
  needed.iter().any(x => x.0 == dir)
}

///|
/// [intern_library ~intern_mode ~validated seen (dir, f) needed]: read a
/// compiled library and all dependencies, in reverse order. Do not include
/// files that are already in the context.
fn chk_intern_library(
  intern_mode~ : ChkInternMode,
  validated~ : @sorted_set.SortedSet[ChkLib],
  seen : @sorted_set.SortedSet[ChkLib],
  df : (@kernel.DirPath, String),
  needed : @list.List[(@kernel.DirPath, LibraryT)],
) -> @list.List[(@kernel.DirPath, LibraryT)] raise {
  let (dir, f) = df
  if seen.contains(ChkLib(dir)) {
    raise Failure("Recursive dependencies!")
  }
  // Look if in the current logical environment
  if chk_find_library(dir) is Some(_) {
    return needed
  }
  // Look if already listed and consequently its dependencies too
  if chk_mem_assoc(dir, needed) {
    return needed
  }
  // [dir] is an absolute name which matches [f] which must be in loadpath
  let m = chk_intern_from_file(intern_mode~, validated~, dir, f)
  let seen1 = seen.insert(ChkLib(dir))
  let deps = m.library_deps.map(d => chk_try_locate_absolute_library(d.0))
  let intern_mode = match intern_mode {
    Rec => Rec
    Root | Dep => Dep
  }
  let mut acc = needed
  for i = deps.length() - 1; i >= 0; i = i - 1 {
    acc = chk_intern_library(intern_mode~, validated~, seen1, deps[i], acc)
  }
  acc.prepend((dir, m))
}

///|
/// [fold_deps seen ff (dir, f) (s, acc)]: the reflexive transitive
/// dependency closure.
fn[A] chk_fold_deps(
  seen : @sorted_set.SortedSet[ChkLib],
  ff : (@kernel.DirPath, A) -> A,
  df : (@kernel.DirPath, String),
  sacc : (@sorted_set.SortedSet[ChkLib], A),
) -> (@sorted_set.SortedSet[ChkLib], A) raise {
  let (dir, _) = df
  let (s, acc) = sacc
  if seen.contains(ChkLib(dir)) {
    raise Failure("Recursive dependencies!")
  }
  if s.contains(ChkLib(dir)) {
    return (s, acc)
  }
  let deps = match chk_depgraph.val.get(ChkLib(dir)) {
    Some(deps) => deps
    None =>
      @lib.anomaly(
        @lib.str("missing dep when computing closure (") +
        dir.print() +
        @lib.str(")"),
      )
  }
  let deps = deps.map(d => chk_try_locate_absolute_library(d.0))
  let seen1 = seen.insert(ChkLib(dir))
  let mut sa = (s, acc)
  for i = deps.length() - 1; i >= 0; i = i - 1 {
    sa = chk_fold_deps(seen1, ff, deps[i], sa)
  }
  let (s1, acc1) = sa
  (s1.insert(ChkLib(dir)), ff(dir, acc1))
}

///|
/// [fold_deps_list ff modl acc]
fn[A] chk_fold_deps_list(
  ff : (@kernel.DirPath, A) -> A,
  modl : Array[(@kernel.DirPath, String)],
  acc : A,
) -> A raise {
  let mut sa = (@sorted_set.SortedSet::empty(), acc)
  for i = modl.length() - 1; i >= 0; i = i - 1 {
    sa = chk_fold_deps(@sorted_set.SortedSet::empty(), ff, modl[i], sa)
  }
  sa.1
}

///|
/// [recheck_library ?output_context senv ~norec ~admit ~check]
pub fn recheck_library(
  output_context~ : Bool = false,
  senv : @kernel.SafeEnvironment,
  norec~ : Array[ObjectFile],
  admit~ : Array[ObjectFile],
  check~ : Array[ObjectFile],
) -> (@kernel.SafeEnvironment, Axioms) raise {
  let ml = check.map(chk_try_locate_qualified_library)
  let nrl = norec.map(chk_try_locate_qualified_library)
  let al = admit.map(chk_try_locate_qualified_library)
  // A library named on the command line may also be a dependency of another
  // one, in which case it may happen to be interned in [Dep] mode, which
  // does not validate the marshalled data. Force its validation, unless it
  // was admitted.
  let validated = {
    let mut s = @sorted_set.SortedSet::empty()
    for i = ml.length() - 1; i >= 0; i = i - 1 {
      s = s.insert(ChkLib(ml[i].0))
    }
    for i = nrl.length() - 1; i >= 0; i = i - 1 {
      s = s.insert(ChkLib(nrl[i].0))
    }
    for i = al.length() - 1; i >= 0; i = i - 1 {
      s = s.remove(ChkLib(al[i].0))
    }
    s
  }
  let mut needed = @list.List::empty()
  for i = ml.length() - 1; i >= 0; i = i - 1 {
    needed = chk_intern_library(
      intern_mode=Rec,
      validated~,
      @sorted_set.SortedSet::empty(),
      ml[i],
      needed,
    )
  }
  for i = nrl.length() - 1; i >= 0; i = i - 1 {
    needed = chk_intern_library(
      intern_mode=Root,
      validated~,
      @sorted_set.SortedSet::empty(),
      nrl[i],
      needed,
    )
  }
  let needed = needed.rev()
  // first compute the closure of norec, remove closure of check, add
  // closure of admit, and finally remove norec and check
  let add = (d : @kernel.DirPath, s : @sorted_set.SortedSet[ChkLib]) => {
    s.insert(ChkLib(d))
  }
  let remove = (d : @kernel.DirPath, s : @sorted_set.SortedSet[ChkLib]) => {
    s.remove(ChkLib(d))
  }
  let nochk = chk_fold_deps_list(add, nrl, @sorted_set.SortedSet::empty())
  let nochk = chk_fold_deps_list(remove, ml, nochk)
  let nochk = chk_fold_deps_list(add, al, nochk)
  // explicitly required modules cannot be skipped...
  let mut nochk = nochk
  let explicit = nrl + ml
  for i = explicit.length() - 1; i >= 0; i = i - 1 {
    nochk = nochk.remove(ChkLib(explicit[i].0))
  }
  chk_if_verbose(() => {
    @lib.fnl() +
    @lib.hv(
      2,
      @lib.str("Ordered list:") +
      @lib.fnl() +
      @lib.prlist(
        (dm : (@kernel.DirPath, LibraryT)) => chk_pr_dirpath(dm.0) + @lib.fnl(),
        needed,
      ),
    )
  })
  let mut acc = (senv, empty_axioms)
  for dm in needed {
    acc = chk_check_one_lib(output_context~, nochk, acc, dm)
  }
  chk_if_verbose(() => @lib.str("Modules were successfully checked"))
  acc
}
