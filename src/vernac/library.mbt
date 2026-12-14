// Port of vernac/library.ml: loading, opening and saving libraries.
// Libraries correspond to the subclass of modules that coincide with a file
// on disk (the ".vo" files).
//
// Design of compiled libraries (.vo) and Require.
// - Upstream writes a .vo file with [ObjFile] / [System.marshal_out]: a
//   magic number, then the segments "summary" ([summary_disk]: name,
//   dependencies with their digests, OCaml version, library attributes),
//   "library" ([library_disk]: the compiled kernel library and the synterp
//   and interp [Declaremods.library_objects]), "opaques" (the table of
//   opaque proofs) and "vm" (bytecode), each with an MD5 digest; the digest
//   of the "library" segment identifies this version of the library (the
//   one leading to "inconsistent assumptions" messages).
// - MoonBit has no marshalling and core has no file I/O. A compiled library
//   is the in-memory value [LibraryVo], holding exactly that data:
//   [vo_summary] ([LibrarySummaryDisk]), [vo_library] ([LibraryDisk]),
//   [vo_library_digest] (the digest of the "library" segment) and
//   [vo_opaques] (the opaque table, [OpaqueDisk]). There is no VM segment.
// - Storage is reached through a settable hook, [Library::set_library_store]
//   with a [LibraryStore] record [{ save : (filename, LibraryVo) -> Unit,
//   load : (filename) -> LibraryVo }] (upstream: [ObjFile.open_out] /
//   [marshal_out_segment] and [ObjFile.open_in] / [marshal_in_segment]).
//   The default store aborts with "no library store installed".
//   [LibraryMemStore] is a ready-made in-memory store keyed by physical file
//   name, for tests and for a later sysinit/toplevel layer. A store's [load]
//   on a missing file should raise [SysError] like [open_in]; its [save]
//   must not leave a partial file behind when it fails (upstream removes
//   the file).
// - File lookup is not done here, as upstream: [require_library_syntax_
//   from_dirpath] receives an [intern] function ([LibraryIntern], OCaml
//   [Library.Intern.t]); Vernacinterp's [fs_intern] locates the file with
//   [Loadpath.locate_absolute_library] (whose file system is itself the
//   [set_file_system] hook) and calls [Library::intern_from_file]. So one
//   .v file can be compiled ([start_library], ..., [Library::save_library_to
//   (ProofsTodoNone, dir, "A.vo")]) and Required from another compilation
//   unit of the same process.
//
// Deviations:
// - Digests: without marshalling there is no content digest. The digest of
//   the "library" segment is a stamp [<dirpath>#<n>] made fresh for each
//   saved library ([n] is a process-wide counter), stored in the
//   [LibraryVo]. Two saves of the same library therefore always get
//   different digests (upstream: only when their contents differ); a
//   persistent store shared between processes must make the stamps unique
//   (or replace them by content digests).
// - The magic and version numbers of the .vo format are not represented
//   (a [LibraryVo] is a value of this very program); [md_ocaml] is the
//   constant [lib_caml_version] and [System.check_caml_version] is kept.
// - Opaque tables are not fetched lazily: the table is read with the rest of
//   the [LibraryVo] (so [Faulty] and the "Fetching opaque proofs from disk"
//   message do not exist). Opaque proofs are eager in the kernel port (the
//   [OpaqueProof] record holds its cooked and substituted body, see
//   PORTING.md, Kernel), so [indirect_accessor.access_proof] returns the
//   record's body; [Opaqueproof.repr] (library and handle of a proof) does
//   not exist, so the entry of a proof in the opaque tables (current table
//   of Opaques, then the tables of the loaded libraries) is the one whose
//   term is physically the body of the record. It gives the
//   monomorphic/polymorphic kind of the private universes and the
//   "unchecked" flag; a proof found in no table (e.g. a copy made by
//   discharge or functor application) is reported as checked, and its
//   private universes are polymorphic iff non-empty.
// - No VM / native compiler: there is no [library_vm] / [Vmlibrary]
//   component; [register_native_library] records the library in the
//   NATIVE-LIBRARY-LOAD summary but there is no [Nativelib.enable_library];
//   [save_library_to ~output_native_objects:true] compiles no native code;
//   [Nativelib.get_load_paths := get_used_load_paths] has no hook to set
//   ([Library::get_used_load_paths] is exported instead).
// - The type parameter ['doc] of [todo_proofs] (unused) is dropped:
//   [TodoProofs]. [library_t] is [LibraryT]; [Library.Intern.t] /
//   [Intern.Provenance.t] are [LibraryIntern] / [LibraryProvenance];
//   [exception InternError] is the suberror [LibraryInternError].
//   [CErrors.to_result] catches the errors for which
//   [@lib.CErrors::noncritical] holds.
// - [Option.get] on [None] and [assert] failures abort.

// ---------------------------------------------------------------------------
// Data written to disk upstream

///|
/// [summary_disk]: the "summary" segment of a .vo file.
pub struct LibrarySummaryDisk {
  md_name : @kernel.DirPath
  md_deps : Array[(@kernel.DirPath, @kernel.VoDigest)]
  md_ocaml : String
  md_info : @library.LibraryInfo
}

///|
/// [library_disk]: the "library" segment of a .vo file.
pub struct LibraryDisk {
  md_compiled : @kernel.CompiledLibrary
  md_syntax_objects : LibraryObjects
  md_objects : LibraryObjects
}

///|
/// A compiled library (the contents of a .vo file).
pub struct LibraryVo {
  vo_summary : LibrarySummaryDisk
  vo_library : LibraryDisk
  /// The digest of the "library" segment.
  vo_library_digest : String
  vo_opaques : OpaqueDisk
}

///|
/// [library_t]: libraries loaded in memory. They are kept in the global
/// table [libraries_table].
pub struct LibraryT {
  priv library_name : @kernel.DirPath
  priv library_data : LibraryDisk
  priv library_deps : Array[(@kernel.DirPath, @kernel.VoDigest)]
  priv library_digests : @kernel.VoDigest
  priv library_info : @library.LibraryInfo
}

///|
/// Namespace for the functions of OCaml's [Library].
pub enum Library {}

// ---------------------------------------------------------------------------
// The library store (low-level interning/externing of libraries to files)

///|
/// Where compiled libraries are written and read, by physical file name.
pub(all) struct LibraryStore {
  /// Write a compiled library to a file.
  save : (String, LibraryVo) -> Unit raise
  /// Read the compiled library of a file.
  load : (String) -> LibraryVo raise
}

///|
fn[T] lib_no_store(what : String) -> T {
  abort(
    "Library: no library store installed (" +
    what +
    "); use @vernac.Library::set_library_store",
  )
}

///|
let lib_store : Ref[LibraryStore] = Ref({
  save: (f, _) => lib_no_store("save " + f),
  load: f => lib_no_store("load " + f),
})

///|
/// Install the store compiled libraries are saved to and loaded from.
pub fn Library::set_library_store(s : LibraryStore) -> Unit {
  lib_store.val = s
}

///|
/// The installed library store.
pub fn Library::get_library_store() -> LibraryStore {
  lib_store.val
}

///|
/// An in-memory library store, keyed by physical file name.
pub struct LibraryMemStore {
  priv files : Map[String, LibraryVo]
}

///|
pub fn LibraryMemStore::new() -> LibraryMemStore {
  { files: Map([]), }
}

///|
/// The [LibraryStore] reading and writing [self]. Loading a missing file
/// raises [SysError(f + ": No such file or directory")], as [open_in].
pub fn LibraryMemStore::store(self : LibraryMemStore) -> LibraryStore {
  {
    save: (f, vo) => self.files.set(f, vo),
    load: f => {
      match self.files.get(f) {
        Some(vo) => vo
        None => raise SysError(f + ": No such file or directory")
      }
    },
  }
}

///|
/// Whether the store has a file of this name.
pub fn LibraryMemStore::mem(self : LibraryMemStore, f : String) -> Bool {
  self.files.contains(f)
}

///|
/// The files of the store, in order of first creation.
pub fn LibraryMemStore::files(self : LibraryMemStore) -> Array[String] {
  self.files.keys().collect()
}

///|
/// The compiled library stored under a file name.
pub fn LibraryMemStore::find(self : LibraryMemStore, f : String) -> LibraryVo? {
  self.files.get(f)
}

///|
/// Remove a file from the store.
pub fn LibraryMemStore::remove(self : LibraryMemStore, f : String) -> Unit {
  self.files.remove(f)
}

///|
/// [Coq_config.caml_version] (the toolchain that produced the library;
/// also [@boot.coq_config.caml_version]).
pub let lib_caml_version : String = "MoonBit"

///|
/// [System.check_caml_version]
fn lib_check_caml_version(caml~ : String, file~ : String) -> Unit raise {
  if lib_caml_version != caml {
    @lib.user_err(
      @lib.str("The file " + file + " was compiled with OCaml") +
      @lib.spc() +
      @lib.str(caml) +
      @lib.spc() +
      @lib.str("while this instance of Rocq was compiled with OCaml") +
      @lib.spc() +
      @lib.str(lib_caml_version) +
      @lib.str(".") +
      @lib.spc() +
      @lib.str(
        "Rocq object files need to be compiled with the same OCaml toolchain to be compatible.",
      ),
    )
  }
}

///|
let lib_digest_counter : Ref[Int32] = Ref(0)

///|
/// The digest of the "library" segment of a library being saved (see the
/// header).
fn lib_fresh_digest(dir : @kernel.DirPath) -> String {
  lib_digest_counter.val += 1
  dir.to_string() + "#" + lib_digest_counter.val.to_string()
}

// ---------------------------------------------------------------------------
// Tables of loaded libraries

///|
/// This is a map from names to loaded libraries
let lib_libraries_table : Ref[@sorted_map.SortedMap[@kernel.DirPath, LibraryT]] = @library.Summary::ref_(
  stage=Synterp,
  name="LIBRARY",
  @sorted_map.SortedMap::empty(),
)

///|
/// This is the map of loaded libraries filename (not synchronized so as not
/// to be caught in the states on disk)
let lib_libraries_filename_table : Ref[
  @sorted_map.SortedMap[@kernel.DirPath, String],
] = Ref(@sorted_map.SortedMap::empty())

///|
/// These are the _ordered_ sets of loaded, imported and exported libraries
let lib_libraries_loaded_list : Ref[@list.List[(Bool, @kernel.DirPath)]] = @library.Summary::ref_(
  stage=Synterp,
  name="LIBRARY-LOAD",
  @list.List([]),
)

///|
let lib_loaded_native_libraries : Ref[@sorted_set.SortedSet[@kernel.DirPath]] = @library.Summary::ref_(
  stage=Interp,
  name="NATIVE-LIBRARY-LOAD",
  @sorted_set.SortedSet::empty(),
)

///|
/// [find_library]
fn lib_find_library(dir : @kernel.DirPath) -> LibraryT? {
  lib_libraries_table.val.get(dir)
}

///|
/// [try_find_library]
fn lib_try_find_library(dir : @kernel.DirPath) -> LibraryT raise {
  match lib_find_library(dir) {
    Some(lib) => lib
    None =>
      @lib.user_err(@lib.str("Unknown library ") + dir.print() + @lib.str("."))
  }
}

///|
/// [Library.library_compiled]
pub fn Library::library_compiled(
  dir : @kernel.DirPath,
) -> @kernel.CompiledLibrary {
  match lib_find_library(dir) {
    Some(lib) => lib.library_data.md_compiled
    None => abort("Library.library_compiled: Option.get")
  }
}

///|
/// [register_library_filename]
fn lib_register_library_filename(dir : @kernel.DirPath, f : String) -> Unit {
  // Not synchronized: overwrite the previous binding if one existed from a
  // previous play of the session
  lib_libraries_filename_table.val = lib_libraries_filename_table.val.insert(
    dir, f,
  )
}

///|
/// [library_full_filename]
fn lib_library_full_filename(dir : @kernel.DirPath) -> String {
  match lib_libraries_filename_table.val.get(dir) {
    Some(f) => f
    None => "<unavailable filename>"
  }
}

///|
/// [Library.library_is_loaded]: tell if a library is loaded.
pub fn Library::library_is_loaded(dir : @kernel.DirPath) -> Bool {
  lib_find_library(dir) is Some(_)
}

///|
/// [register_loaded_library]: if a library is loaded several time, then the
/// first occurrence must be performed first, thus the
/// libraries_loaded_list ...
fn lib_register_loaded_library(root~ : Bool, m : LibraryT) -> Unit {
  let libname = m.library_name
  let l = lib_libraries_loaded_list.val
  if !l.any(x => x.1 == libname) {
    lib_libraries_loaded_list.val = l.concat(@list.List([(root, libname)]))
  }
  lib_libraries_table.val = lib_libraries_table.val.insert(libname, m)
}

///|
/// [register_native_library] (no native compiler: see the header).
fn lib_register_native_library(libname : @kernel.DirPath) -> Unit {
  if @library.Global::typing_flags().enable_native_compiler &&
    !lib_loaded_native_libraries.val.contains(libname) {
    let _dirname = sys_dirname(lib_library_full_filename(libname))
    lib_loaded_native_libraries.val = lib_loaded_native_libraries.val.insert(
      libname,
    )
  }
}

///|
/// [Library.loaded_libraries]: tell which libraries are loaded, in the order
/// by which they were loaded.
pub fn Library::loaded_libraries() -> @list.List[@kernel.DirPath] {
  lib_libraries_loaded_list.val.map(x => x.1)
}

// ---------------------------------------------------------------------------
// Opaque tables

///|
/// [opaque_tables]: the opaque tables of the loaded libraries (always
/// [Fetched], see the header).
let lib_opaque_tables : Ref[@sorted_map.SortedMap[@kernel.DirPath, OpaqueDisk]] = Ref(
  @sorted_map.SortedMap::empty(),
)

///|
/// [add_opaque_table]
fn lib_add_opaque_table(dp : @kernel.DirPath, st : OpaqueDisk) -> Unit {
  lib_opaque_tables.val = lib_opaque_tables.val.insert(dp, st)
}

///|
/// The entry of the opaque tables (current table first, then those of the
/// loaded libraries) whose proof term is physically [c]: its private
/// universes and whether it was unchecked ([find_opaque dp i] upstream).
fn lib_find_opaque_entry(
  c : @kernel.Constr,
) -> (@kernel.DelayedUniverses, Bool)? {
  for _, r in opq_state.val {
    match r {
      OpaqueValue(p, b) => if physical_equal(p.0, c) { return Some((p.1, b)) }
      OpaqueCertif(cert) =>
        match cert.peek_val() {
          Some(certif) => {
            let ((c_, u), b) = opq_proof_of_certificate(certif)
            if physical_equal(c_, c) {
              return Some((u, b))
            }
          }
          None => ()
        }
    }
  }
  for _, t in lib_opaque_tables.val {
    for e in t.table {
      match e {
        Some(((c_, u), b)) => if physical_equal(c_, c) { return Some((u, b)) }
        None => ()
      }
    }
  }
  None
}

///|
/// [access_opaque_table]
fn lib_access_opaque_table(
  o : @kernel.OpaqueProof,
) -> (@kernel.Constr, @kernel.DelayedUniverses)? {
  match o.body {
    None => None
    Some(c) => {
      let (levels, constraints) = o.private_univs
      let ctx : @kernel.ContextSet = { levels, constraints, }
      let poly = if !ctx.is_empty() {
        true
      } else {
        match lib_find_opaque_entry(c) {
          Some((PrivatePolymorphic(_), _)) => true
          _ => false
        }
      }
      let u : @kernel.DelayedUniverses = if poly {
        PrivatePolymorphic(ctx)
      } else {
        PrivateMonomorphic(@kernel.empty_context_set)
      }
      Some((c, u))
    }
  }
}

///|
/// [access_opaque_unchecked]
fn lib_access_opaque_unchecked(o : @kernel.OpaqueProof) -> Bool {
  match o.body {
    None => false
    Some(c) =>
      match lib_find_opaque_entry(c) {
        None => false
        Some((_, unchecked)) => unchecked
      }
  }
}

///|
/// [Library.indirect_accessor]
pub fn Library::indirect_accessor() -> @library.IndirectAccessor {
  {
    access_proof: lib_access_opaque_table,
    access_unchecked: lib_access_opaque_unchecked,
  }
}

// ---------------------------------------------------------------------------
// Internalise libraries

///|
/// [mk_library]
fn lib_mk_library(
  sd : LibrarySummaryDisk,
  md : LibraryDisk,
  digests : @kernel.VoDigest,
) -> LibraryT {
  {
    library_name: sd.md_name,
    library_data: md,
    library_deps: sd.md_deps,
    library_digests: digests,
    library_info: sd.md_info,
  }
}

///|
/// [mk_intern_library]
fn lib_mk_intern_library(
  sum : LibrarySummaryDisk,
  lib : LibraryDisk,
  digest_lib : String,
  proofs : OpaqueDisk,
) -> LibraryT {
  lib_add_opaque_table(sum.md_name, proofs)
  lib_mk_library(sum, lib, Dvo_or_vi(digest_lib))
}

///|
/// [Library.Intern.Provenance.t]: a pair of [kind, object], for example
/// ["file", "/usr/local/foo.vo"], used for error messages.
pub type LibraryProvenance = (String, String)

///|
/// [Library.Intern.t]: intern a library from its logical name.
pub type LibraryIntern = (@kernel.DirPath) -> (
  Result[LibraryT, Error],
  LibraryProvenance,
) raise

///|
/// [intern_from_file] (the raw version)
fn lib_intern_from_file(file : String) -> LibraryT raise {
  let vo = (lib_store.val.load)(file)
  let lsd = vo.vo_summary
  let lmd = vo.vo_library
  let digest_lmd = vo.vo_library_digest
  let del_opaque = vo.vo_opaques
  lib_check_caml_version(caml=lsd.md_ocaml, file~)
  lib_register_library_filename(lsd.md_name, file)
  @library.warn_library_info(transitive=true, lsd.md_name, lsd.md_info)
  lib_mk_intern_library(lsd, lmd, digest_lmd, del_opaque)
}

///|
/// [Library.intern_from_file]: intern from a .vo file located by
/// libresolver. This is a barrier to catch errors in a more structured way,
/// as to provide better error messages.
pub fn Library::intern_from_file(
  file : String,
) -> (Result[LibraryT, Error], LibraryProvenance) raise {
  let provenance = ("file", file)
  let res : Result[LibraryT, Error] = try lib_intern_from_file(file) catch {
    e => if @lib.CErrors::noncritical(e) { Err(e) } else { raise e }
  } noraise {
    m => Ok(m)
  }
  (res, provenance)
}

///|
/// [check_library_expected_name]
fn lib_check_library_expected_name(
  provenance~ : LibraryProvenance,
  dir : @kernel.DirPath,
  library_name : @kernel.DirPath,
) -> Unit raise {
  if dir != library_name {
    let (kind, obj) = provenance
    @lib.user_err(
      @lib.str("The ") +
      @lib.str(kind) +
      @lib.str(" ") +
      @lib.str(obj) +
      @lib.str(" contains library") +
      @lib.spc() +
      library_name.print() +
      @lib.spc() +
      @lib.str("and not library") +
      @lib.spc() +
      dir.print() +
      @lib.str("."),
    )
  }
}

///|
/// [exception InternError of { exn; provenance; dir }]
pub(all) suberror LibraryInternError {
  LibraryInternError(Error, LibraryProvenance, @kernel.DirPath)
}

///|
/// [error_in_intern]: the error is re-raised with the info (location) of
/// [exn], as [Exninfo.iraise].
fn[T] lib_error_in_intern(
  provenance : LibraryProvenance,
  dir : @kernel.DirPath,
  exn : Error,
) -> T raise {
  match @lib.Loc::get_loc(exn) {
    None => raise LibraryInternError(exn, provenance, dir)
    Some(loc) =>
      raise @lib.Loc::add_loc(
        LibraryInternError(@lib.Loc::strip(exn), provenance, dir),
        loc,
      )
  }
}

///|
/// The accumulator of [intern_library]: the needed libraries (most recent
/// first, with their root flag) and the interned ones.
priv struct LibInternAcc {
  needed : @list.List[(Bool, @kernel.DirPath)]
  contents : @sorted_map.SortedMap[@kernel.DirPath, LibraryT]
}

///|
/// [intern_library]: returns the digest of a library, checks both caches to
/// see what is loaded.
fn lib_intern_library(
  root~ : Bool,
  intern~ : LibraryIntern,
  acc : LibInternAcc,
  dir : @kernel.DirPath,
) -> (LibraryT, LibInternAcc) raise {
  // Look if in the current logical environment
  match lib_find_library(dir) {
    Some(loaded_lib) => (loaded_lib, acc)
    None =>
      // Look if already listed in the accumulator
      match acc.contents.get(dir) {
        Some(interned_lib) => (interned_lib, acc)
        None =>
          // We intern the library, and then intern the deps
          match intern(dir) {
            (Ok(m), provenance) => {
              lib_check_library_expected_name(provenance~, dir, m.library_name)
              (m, lib_intern_library_deps(root~, intern~, acc, dir, m))
            }
            (Err(iexn), provenance) =>
              lib_error_in_intern(provenance, dir, iexn)
          }
      }
  }
}

///|
/// [intern_library_deps]
fn lib_intern_library_deps(
  root~ : Bool,
  intern~ : LibraryIntern,
  libs : LibInternAcc,
  dir : @kernel.DirPath,
  m : LibraryT,
) -> LibInternAcc raise {
  let mut libs = libs
  for d in m.library_deps {
    libs = lib_intern_mandatory_library(intern~, dir, libs, d)
  }
  {
    needed: libs.needed.prepend((root, dir)),
    contents: libs.contents.insert(dir, m),
  }
}

///|
/// [intern_mandatory_library]
fn lib_intern_mandatory_library(
  intern~ : LibraryIntern,
  caller : @kernel.DirPath,
  libs : LibInternAcc,
  dd : (@kernel.DirPath, @kernel.VoDigest),
) -> LibInternAcc raise {
  let (dir, d) = dd
  let (m, libs) = lib_intern_library(root=false, intern~, libs, dir)
  let digest = m.library_digests
  if !@kernel.digest_match(actual=digest, required=d) {
    let from_ = lib_library_full_filename(caller)
    @lib.user_err(
      @lib.str("Compiled library ") +
      caller.print() +
      @lib.str(" (in file ") +
      @lib.str(from_) +
      @lib.str(") makes inconsistent assumptions over library ") +
      dir.print(),
    )
  }
  libs
}

///|
/// [rec_intern_library]
fn lib_rec_intern_library(
  intern~ : LibraryIntern,
  libs : LibInternAcc,
  ld : (@lib.Loc?, @kernel.DirPath),
) -> LibInternAcc raise {
  let (_, dir) = ld
  let (m, libs) = lib_intern_library(root=true, intern~, libs, dir)
  @library.warn_library_info(m.library_name, m.library_info)
  libs
}

// ---------------------------------------------------------------------------
// [require_library] loads and possibly opens a library. This is a
// synchronized operation. It is performed as follows:
//
// preparation phase: (functions require_library* ) the library and its
//   dependencies are read from to disk (using intern_* ) [they are read from
//   disk to ensure that at section/module discharging time, the physical
//   library referred to outside the section/module is the one that was used
//   at type-checking time in the section/module]
//
// execution phase: (through add_leaf and cache_require) the library is
//   loaded in the environment and Nametab, the objects are registered etc,
//   using functions from Declaremods (via load_library, which recursively
//   loads its dependencies)

///|
/// [register_library]
fn lib_register_library(m : LibraryT) -> Unit raise {
  let l = m.library_data
  DeclaremodsInterp::register_library(m.library_name, l.md_objects)
  lib_register_native_library(m.library_name)
}

///|
/// [register_library_syntax]
fn lib_register_library_syntax(rm : (Bool, LibraryT)) -> Unit raise {
  let (root, m) = rm
  let l = m.library_data
  DeclaremodsSynterp::register_library(m.library_name, l.md_syntax_objects)
  lib_register_loaded_library(root~, m)
}

///|
/// [in_require]: follow the semantics of Anticipate object:
/// - called at module or module type closing when a Require occurs in the
///   module or module type
/// - not called from a library (i.e. a module identified with a file)
///
/// [open_function] is never called from here because an Anticipate object.
let lib_in_require : (LibraryT) -> @library.Obj = @library.declare_object({
  ..@library.default_object("REQUIRE"),
  cache_function: o => lib_register_library(o),
  load_function: (_, needed) => lib_register_library(needed),
  open_function: (_, _, _) => abort("Library: REQUIRE open_function"),
  discharge_function: o => Some(o),
  classify_function: _ => Anticipate,
})

///|
/// [in_require_syntax]
let lib_in_require_syntax : ((Bool, LibraryT)) -> @library.Obj = @library.declare_object({
    ..@library.default_object(stage=Synterp, "REQUIRE-SYNTAX"),
    cache_function: o => lib_register_library_syntax(o),
    load_function: (_, needed) => lib_register_library_syntax(needed),
    open_function: (_, _, _) => abort("Library: REQUIRE-SYNTAX open_function"),
    discharge_function: o => Some(o),
    classify_function: _ => Anticipate,
  },
)

///|
let lib_warn_require_in_module : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="require-in-module",
  category=@lib.CoreCategories::fragile(),
  _ => {
    @lib.strbrk("Use of “Require” inside a module is fragile.") +
    @lib.spc() +
    @lib.strbrk(
      "It is not recommended to use this functionality in finished proof scripts.",
    )
  },
)

///|
/// [kernel_load_require]
fn lib_kernel_load_require(m : LibraryT) -> Unit raise {
  let l = m.library_data
  let mp_ = @library.Global::import_(l.md_compiled, m.library_digests)
  if @kernel.ModPath::MPfile(m.library_name) != mp_ {
    @lib.anomaly(@lib.str("Unexpected disk module name."))
  }
}

///|
/// [Library.require_library_from_dirpath]: Require = load in the
/// environment.
pub fn Library::require_library_from_dirpath(
  needed : @list.List[LibraryT],
) -> Unit raise {
  if @library.Lib::is_module_or_modtype() {
    lib_warn_require_in_module.warn(())
  }
  // Note that putting the list in the libobject would need to split the
  // iter (ie do [List.iter kernel_load_require needed; List.iter add_leaf
  // needed]) which changes behaviour because libobjects can change kernel
  // flags (eg Global Unset Universe Checking).
  for m in needed {
    lib_kernel_load_require(m)
    @library.Lib::add_leaf(lib_in_require(m))
  }
}

///|
/// [Library.require_library_syntax_from_dirpath]
pub fn Library::require_library_syntax_from_dirpath(
  intern~ : LibraryIntern,
  modrefl : @list.List[(@lib.Loc?, @kernel.DirPath)],
) -> @list.List[LibraryT] raise {
  let mut acc : LibInternAcc = {
    needed: @list.List([]),
    contents: @sorted_map.SortedMap::empty(),
  }
  for r in modrefl {
    acc = lib_rec_intern_library(intern~, acc, r)
  }
  // List.rev_map
  let needed : Array[(Bool, LibraryT)] = []
  for rd in acc.needed.rev() {
    let (root, dir) = rd
    match acc.contents.get(dir) {
      Some(m) => needed.push((root, m))
      None => abort("Library.require_library_syntax_from_dirpath: Not_found")
    }
  }
  for m in needed {
    @library.Lib::add_leaf(lib_in_require_syntax(m))
  }
  @list.List(needed.map(x => x.1))
}

// ---------------------------------------------------------------------------
// [save_library dir] ends library [dir] and save it to the disk.

///|
/// [current_deps]: only keep the roots of the dependency DAG
fn lib_current_deps() -> Array[(@kernel.DirPath, @kernel.VoDigest)] raise {
  let res = []
  for rm in lib_libraries_loaded_list.val {
    let (root, m) = rm
    if root {
      let m = lib_try_find_library(m)
      res.push((m.library_name, m.library_digests))
    }
  }
  res
}

///|
/// [error_recursively_dependent_library]
fn[T] lib_error_recursively_dependent_library(dir : @kernel.DirPath) -> T raise {
  @lib.user_err(
    @lib.strbrk("Unable to use logical name ") +
    dir.print() +
    @lib.strbrk(" to save current library because") +
    @lib.strbrk(" it already depends on a library of this name."),
  )
}

///|
/// [todo_proofs]
pub(all) enum TodoProofs {
  /// for .vo
  ProofsTodoNone
  /// for .vos
  ProofsTodoSomeEmpty(@sorted_set.SortedSet[FutureUUID])
}

///|
/// [save_library_base]: we now use two different digests in a .vo file.
/// The first one only covers half of the file, without the opaque table. It
/// is used for identifying this version of this library: this digest is the
/// one leading to "inconsistent assumptions" messages. (The other digest,
/// covering the whole file, has no counterpart here.)
fn lib_save_library_base(
  f : String,
  sum : LibrarySummaryDisk,
  lib : LibraryDisk,
  proofs : OpaqueDisk,
) -> Unit raise {
  let vo : LibraryVo = {
    vo_summary: sum,
    vo_library: lib,
    vo_library_digest: lib_fresh_digest(sum.md_name),
    vo_opaques: proofs,
  }
  (lib_store.val.save)(f, vo)
}

///|
/// [save_library_struct]: this is the basic vo save structure.
fn lib_save_library_struct(
  output_native_objects~ : Bool,
  dir : @kernel.DirPath,
) -> (LibrarySummaryDisk, LibraryDisk) raise {
  let (md_compiled, md_objects, md_syntax_objects, info) = end_library(
    output_native_objects~,
    dir,
  )
  let sd : LibrarySummaryDisk = {
    md_name: dir,
    md_deps: lib_current_deps(),
    md_ocaml: lib_caml_version,
    md_info: info,
  }
  let md : LibraryDisk = { md_compiled, md_syntax_objects, md_objects, }
  if sd.md_deps.iter().any(x => x.0 == dir) {
    lib_error_recursively_dependent_library(dir)
  }
  (sd, md)
}

///|
/// [Library.save_library]: save library to [library_t] format, that can be
/// used later in [require_library_syntax_from_dirpath].
pub fn Library::save_library(dir : @kernel.DirPath) -> LibraryT raise {
  let (sd, md) = lib_save_library_struct(output_native_objects=false, dir)
  // Digest for .vo files is on the md part, for now we also play it safe
  // when we work on-memory and compute the digest for the lib part.
  let digest = lib_fresh_digest(dir)
  lib_mk_library(sd, md, Dvo_or_vi(digest))
}

///|
/// [Library.save_library_to]: end the compilation of a library and save it
/// to a ".vo" file, or a ".vos" file, depending on the [todo_proofs]
/// argument. [output_native_objects]: when producing vo objects, also
/// compile the native-code version (no native compiler here).
pub fn Library::save_library_to(
  todo_proofs : TodoProofs,
  output_native_objects~ : Bool,
  dir : @kernel.DirPath,
  f : String,
) -> Unit raise {
  let expected_extension = match todo_proofs {
    ProofsTodoNone => ".vo"
    ProofsTodoSomeEmpty(_) => ".vos"
  }
  guard f.has_suffix(expected_extension) else {
    abort("Library.save_library_to: assertion failed (file extension)")
  }
  let except = match todo_proofs {
    ProofsTodoNone => @sorted_set.SortedSet::empty()
    ProofsTodoSomeEmpty(except) => except
  }
  // Ensure that the call below is performed with all opaques joined
  OpaquesSummary::join(except~)
  let (opaque_table, _f2t_map) = dump(except~)
  guard !except.is_empty() || @library.Global::is_joined_environment() else {
    abort("Library.save_library_to: assertion failed (joined environment)")
  }
  let (sd, md) = lib_save_library_struct(output_native_objects~, dir)
  // Writing vo payload
  lib_save_library_base(f, sd, md, opaque_table)
  // Writing native code files: no native compiler
}

///|
/// [get_used_load_paths] (upstream: the value of
/// [Nativelib.get_load_paths]): the directories of the loaded libraries, in
/// OCaml string order.
pub fn Library::get_used_load_paths() -> Array[String] {
  let dirs : Array[String] = []
  for rm in lib_libraries_loaded_list.val {
    let d = sys_dirname(lib_library_full_filename(rm.1))
    if !dirs.contains(d) {
      dirs.push(d)
    }
  }
  dirs.sort_by((a, b) => @clib.CString::compare(a, b))
  dirs
}

///|
fn init {
  @lib.CErrors::register_handler(e => {
    match e {
      LibraryInternError(exn, provenance, dir) => {
        let err = @lib.CErrors::print(exn)
        Some(
          @lib.str("Error when parsing .vo (from ") +
          @lib.str(provenance.0) +
          @lib.str(" ") +
          @lib.str(provenance.1) +
          @lib.str(") for library ") +
          dir.print() +
          @lib.str(": ") +
          err,
        )
      }
      _ => None
    }
  })
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(lib_libraries_table)
  @clib.keep_alive(lib_libraries_loaded_list)
  @clib.keep_alive(lib_loaded_native_libraries)
  @clib.keep_alive(lib_in_require)
  @clib.keep_alive(lib_in_require_syntax)
  @clib.keep_alive(lib_warn_require_in_module)
}
