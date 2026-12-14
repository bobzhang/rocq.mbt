// Port of vernac/loadpath.ml: mapping from physical to logical paths.
//
// Deviations:
// - File-system access goes through the hooks of loadpath_system.mbt
//   ([set_file_system]; the default aborts). [CUnix.canonical_path_name],
//   [System.find_file_in_path], [System.all_in_path], [System.exists_dir],
//   [System.all_subdirs] are ported there; [(Unix.stat f).st_size] is the
//   [stat] hook.
// - [Loadpath.t] is the struct [LoadPath] (read-only fields); the summary
//   "LOADPATHS" holds an immutable [@list.List] (most recent first).
// - [find_load_path] returns [None] where OCaml raises [Not_found].
// - [Loadpath.Error.t] is [LoadpathError] ([LibUnmappedDir], [LibNotFound]),
//   [Error.raise] is [LoadpathError::raise_]; results are [Result[_,
//   LoadpathError]]. A [Failure] of [Libnames.qualid_of_dirpath] on the empty
//   path (uncaught upstream) aborts.
// - The private [Exit] of [convert_string] is an [Option] result;
//   [Names.Id.of_string] raising [UserError] is
//   [Unicode.ident_refutation] returning [Some].
// - Unix.stat failing on a .vos file (uncaught [Unix_error] upstream)
//   propagates the [UnixError] suberror.
// - The sort of the subdirectories in [add_vo_path] uses OCaml's
//   [String.compare] order ([@clib.CString::compare]).

///|
/// Type of loadpath bindings ([Loadpath.t]).
#derive(Eq)
pub struct LoadPath {
  path_physical : String
  path_logical : @kernel.DirPath
  /// true for -R, false for -Q in command line
  path_implicit : Bool
  /// true for automatically added paths (assumed installed), false for
  /// command line paths
  path_installed : Bool
}

///|
/// Flag to indicate that .vos files should be loaded for dependencies
/// instead of .vo files. Used by -vos and -vok options.
pub let load_vos_libraries : Ref[Bool] = Ref(false)

///|
let lpath_load_paths : Ref[@list.List[LoadPath]] = @library.Summary::ref_(
  stage=Synterp,
  name="LOADPATHS",
  @list.List([]),
)

///|
/// Get the logical path (Rocq module hierarchy) of a loadpath.
pub fn LoadPath::logical(self : LoadPath) -> @kernel.DirPath {
  self.path_logical
}

///|
/// Get the physical path of a loadpath.
pub fn LoadPath::physical(self : LoadPath) -> String {
  self.path_physical
}

///|
/// Print a load path.
pub fn LoadPath::pp(self : LoadPath) -> @lib.Pp {
  let installed = @lib.str(if self.path_installed { "i" } else { " " })
  let dir = self.path_logical.print()
  let path = @lib.str(escaped_string_of_physical_path(self.path_physical))
  @lib.h(installed + @lib.spc() + dir + @lib.spc() + path)
}

///|
/// Get the current loadpath association.
pub fn get_load_paths() -> @list.List[LoadPath] {
  lpath_load_paths.val
}

///|
fn[T] lpath_anomaly_too_many_paths(path : String) -> T raise @lib.Anomaly {
  @lib.anomaly(
    @lib.str("Several logical paths are associated with") +
    @lib.spc() +
    @lib.str(path) +
    @lib.str("."),
  )
}

///|
/// Get the binding associated with a physical path ([None] for OCaml's
/// [Not_found]).
pub fn find_load_path(phys_dir : String) -> LoadPath? raise @lib.Anomaly {
  let phys_dir = canonical_path_name(phys_dir)
  let paths = lpath_load_paths.val.filter(p => p.path_physical == phys_dir)
  match paths {
    Empty => None
    More(p, tail=Empty) => Some(p)
    _ => lpath_anomaly_too_many_paths(phys_dir)
  }
}

///|
/// Get the list of load paths that correspond to a given logical path.
pub fn find_with_logical_path(
  dirpath : @kernel.DirPath,
) -> @list.List[LoadPath] {
  lpath_load_paths.val.filter(p => p.path_logical == dirpath)
}

///|
let lpath_warn_file_found_multiple_times : @lib.WarnMsg[
  (String, @kernel.DirPath, String, String),
] = @lib.CWarnings::create(
  name="ambiguous-extra-dep",
  category=@lib.CoreCategories::filesystem(),
  x => {
    let (file, from_, other, extra) = x
    @lib.str("File ") +
    @lib.str(file) +
    @lib.str(" found twice in ") +
    from_.print() +
    @lib.str(":") +
    @lib.spc() +
    @lib.str(other) +
    @lib.str(" (selected),") +
    @lib.spc() +
    @lib.str(extra) +
    @lib.str(".")
  },
)

///|
fn lpath_first_path_containing(
  loc~ : @lib.Loc?,
  from_ : @kernel.DirPath,
  file : String,
  acc : String?,
  paths : @list.List[String],
) -> String raise {
  match paths {
    Empty =>
      match acc {
        Some(x) => x
        None =>
          @lib.user_err(
            @lib.str("File ") +
            @lib.str(file) +
            @lib.str(" not found in ") +
            from_.print() +
            @lib.str("."),
          )
      }
    More(x, tail=xs) => {
      let abspath = x + "/" + file
      if (get_file_system().file_exists)(abspath) {
        match acc {
          None =>
            lpath_first_path_containing(loc~, from_, file, Some(abspath), xs)
          Some(other) => {
            lpath_warn_file_found_multiple_times.warn(
              (file, from_, other, abspath),
              loc?,
            )
            lpath_first_path_containing(loc~, from_, file, acc, xs)
          }
        }
      } else {
        lpath_first_path_containing(loc~, from_, file, acc, xs)
      }
    }
  }
}

///|
/// Finds a file rooted in [from_]. Raises [UserError] if the file is not
/// found.
pub fn find_extra_dep_with_logical_path(
  loc? : @lib.Loc,
  from_~ : @kernel.DirPath,
  file~ : String,
) -> String raise {
  match find_with_logical_path(from_) {
    More(_, ..) as paths => {
      let paths = paths.map(p => p.physical())
      lpath_first_path_containing(loc~, from_, file, None, paths)
    }
    Empty =>
      @lib.user_err(
        @lib.str("No LoadPath found for ") + from_.print() + @lib.str("."),
      )
  }
}

///|
/// Remove the current logical path binding associated to a given physical
/// path, if any.
pub fn remove_load_path(dir : String) -> Unit {
  lpath_load_paths.val = lpath_load_paths.val.filter(p => p.path_physical != dir)
}

///|
let lpath_warn_overriding_logical_loadpath : @lib.WarnMsg[
  (String, @kernel.DirPath, @kernel.DirPath),
] = @lib.CWarnings::create(
  name="overriding-logical-loadpath",
  category=@lib.CoreCategories::filesystem(),
  x => {
    let (phys_path, old_path, rocq_path) = x
    @lib.seq([
      @lib.str(phys_path),
      @lib.strbrk(" was previously bound to "),
      old_path.print(),
      @lib.strbrk("; it is remapped to "),
      rocq_path.print(),
    ])
  },
)

///|
fn lpath_add_load_path(
  installed~ : Bool,
  phys_path : String,
  rocq_path : @kernel.DirPath,
  implicit~ : Bool,
) -> Unit raise {
  let phys_path = canonical_path_name(phys_path)
  let binding = {
    path_logical: rocq_path,
    path_physical: phys_path,
    path_implicit: implicit,
    path_installed: installed,
  }
  match lpath_load_paths.val.filter(p => p.path_physical == phys_path) {
    Empty => lpath_load_paths.val = lpath_load_paths.val.prepend(binding)
    More(
      { path_logical: old_path, path_implicit: old_implicit, .. },
      tail=Empty,
    ) => {
      let replace = if rocq_path == old_path {
        implicit != old_implicit
      } else {
        // Do not warn when overriding the default "-I ." path
        if old_path != @library.default_root_prefix {
          lpath_warn_overriding_logical_loadpath.warn(
            (phys_path, old_path, rocq_path),
          )
        }
        true
      }
      if replace {
        remove_load_path(phys_path)
        lpath_load_paths.val = lpath_load_paths.val.prepend(binding)
      }
    }
    _ => lpath_anomaly_too_many_paths(phys_path)
  }
}

///|
fn lpath_filter_path(
  f : (@kernel.DirPath) -> Bool,
) -> @list.List[(String, @kernel.DirPath)] {
  lpath_load_paths.val.filter_map(p => {
    if f(p.path_logical) {
      Some((p.path_physical, p.path_logical))
    } else {
      None
    }
  })
}

///|
priv struct LpathExpanded {
  full_installed : @list.List[(String, @kernel.DirPath)]
  full_local : @list.List[(String, @kernel.DirPath)]
  installed : @list.List[(String, @kernel.DirPath)]
  local_ : @list.List[(String, @kernel.DirPath)]
}

///|
/// Returns the dirpath matching exactly and the ordered list of -R/-Q
/// blocks with subdirectories that matches.
fn lpath_expand_path(
  root? : @kernel.DirPath,
  dir : @kernel.DirPath,
) -> LpathExpanded {
  let exact_path = match root {
    None => dir
    Some(root) => @library.append_dirpath(root, dir)
  }
  let mut full_installed = @list.List([])
  let mut full_local = @list.List([])
  let mut installed = @list.List([])
  let mut local_ = @list.List([])
  // List.fold_right over the load paths
  let paths = lpath_load_paths.val.to_array()
  for i = paths.length() - 1; i >= 0; i = i - 1 {
    let p = paths[i]
    let ph = p.path_physical
    let lg = p.path_logical
    if exact_path == lg {
      // Most recent full match comes first
      let v = (ph, lg)
      if p.path_installed {
        full_installed = full_installed.prepend(v)
      } else {
        full_local = full_local.prepend(v)
      }
    } else {
      let success = match root {
        None => p.path_implicit && @library.is_dirpath_suffix_of(dir, lg)
        Some(root) =>
          @library.is_dirpath_prefix_of(root, lg) &&
          @library.is_dirpath_suffix_of(
            dir,
            @library.drop_dirpath_prefix(root, lg),
          )
      }
      if success {
        // add_path ~is_installed:path_installed (ph, lg) others
        if p.path_installed {
          installed = installed.prepend((ph, lg))
        } else {
          local_ = local_.prepend((ph, lg))
        }
      }
    }
  }
  { full_installed, full_local, installed, local_, }
}

///|
/// Locate a file among the registered paths. Do not use this function, as
/// it does not respect the visibility of paths.
pub fn locate_file(fname : String) -> String raise {
  let paths = lpath_load_paths.val.map(p => p.physical())
  let (_, longfname) = sys_find_file_in_path(warn=!@lib.quiet.val, paths, fname)
  longfname
}

// ---------------------------------------------------------------------------
// Locate absolute or partially qualified library names in the path

///|
/// [Loadpath.Error.t]
#derive(Eq, Debug)
pub(all) enum LoadpathError {
  LibUnmappedDir
  LibNotFound
}

///|
fn[T] lpath_unmapped_dir(
  qid : @lib.CAst[@library.FullPath],
) -> T raise @lib.UserError {
  let (prefix, _) = @library.repr_qualid(qid)
  @lib.user_err(
    @lib.seq([
      @lib.str("Cannot load "),
      @library.pr_qualid(qid),
      @lib.str(":"),
      @lib.spc(),
      @lib.str("no physical path bound to"),
      @lib.spc(),
      prefix.print(),
      @lib.fnl(),
    ]),
  )
}

///|
fn[T] lpath_lib_not_found(dir : @kernel.DirPath) -> T raise @lib.UserError {
  let vos = load_vos_libraries.val
  let msg = [
    @lib.str("Cannot find library "),
    dir.print(),
    @lib.str(" in loadpath"),
  ]
  if vos {
    msg.push(@lib.str(" (while searching for a .vos file)"))
  }
  @lib.user_err(@lib.seq(msg))
}

///|
/// Raise regular Rocq errors with default informative message; usually
/// document managers that have more information about the workspace than
/// rocq compile will override this with a better mechanism / message.
pub fn[T] LoadpathError::raise_(
  self : LoadpathError,
  dp : @kernel.DirPath,
) -> T raise @lib.UserError {
  match self {
    LibUnmappedDir => {
      let qid = @library.qualid_of_dirpath(dp) catch {
        _ => abort("Loadpath.Error.raise: empty library path")
      }
      lpath_unmapped_dir(qid)
    }
    LibNotFound => lpath_lib_not_found(dp)
  }
}

///|
/// If [load_vos_libraries] and the .vos file exists and this file is not
/// empty, then load this library; else load the .vo file or raise error if
/// both are missing. [find] returns [None] for OCaml's [Not_found].
fn lpath_select_vo_file(
  find~ : (String) -> (@kernel.DirPath, String)? raise,
  base : String,
) -> (@kernel.DirPath, String)? raise {
  fn find_ext(ext : String) raise {
    let name = base + ext
    find(name)
  }

  if load_vos_libraries.val {
    match find_ext(".vos") {
      Some((_, vos)) as resvos if (get_file_system().stat)(vos).st_size > 0 =>
        resvos
      _ => find_ext(".vo")
    }
  } else {
    find_ext(".vo")
  }
}

///|
fn lpath_find_first(
  loadpath : @list.List[(String, @kernel.DirPath)],
  base : String,
) -> (@kernel.DirPath, String)? raise {
  let l = sys_all_in_path(loadpath, base)
  if l.is_empty() {
    None
  } else {
    Some(l[0])
  }
}

///|
fn lpath_find_unique(
  fullqid : @lib.CAst[@library.FullPath],
  loadpath : @list.List[(String, @kernel.DirPath)],
  base : String,
) -> (@kernel.DirPath, String)? raise {
  let l = sys_all_in_path(loadpath, base)
  match l.length() {
    0 => None
    1 => Some(l[0])
    _ =>
      @lib.user_err(
        @lib.str("Required library ") +
        @library.pr_qualid(fullqid) +
        @lib.strbrk(" matches several files in path (found ") +
        @lib.pr_enum(@lib.str, @list.List(l.map(x => x.1))) +
        @lib.str(")."),
      )
  }
}

///|
pub fn locate_absolute_library(
  dir : @kernel.DirPath,
) -> Result[String, LoadpathError] raise {
  // Search in loadpath
  let (pref, base) = @library.split_dirpath(dir) catch {
    _ => abort("Loadpath.locate_absolute_library: empty library path")
  }
  let loadpath = lpath_filter_path(dir => dir == pref)
  match loadpath {
    Empty => Err(LibUnmappedDir)
    _ =>
      match
        lpath_select_vo_file(
          find=name => lpath_find_first(loadpath, name),
          base,
        ) {
        Some((_, file)) => Ok(file)
        None => Err(LibNotFound)
      }
  }
}

///|
fn lpath_locate_qualified_library_gen(
  root? : @kernel.DirPath,
  qid : @lib.CAst[@library.FullPath],
) -> Result[(@kernel.DirPath, String), LoadpathError] raise {
  // Search library in loadpath
  let (dir, base) = @library.repr_qualid(qid)
  let e = lpath_expand_path(root?, dir)
  if e.full_installed.is_empty() &&
    e.full_local.is_empty() &&
    e.installed.is_empty() &&
    e.local_.is_empty() {
    Err(LibUnmappedDir)
  } else {
    // Priority to exact matches, then priority to local matches
    let mut result = None
    for block in [e.full_local, e.full_installed, e.local_, e.installed] {
      match
        lpath_select_vo_file(
          find=name => lpath_find_unique(qid, block, name),
          base,
        ) {
        Some(_) as r => {
          result = r
          break
        }
        None => ()
      }
    }
    match result {
      Some((dir, file)) => {
        let library = @library.add_dirpath_suffix(dir, base)
        Ok((library, file))
      }
      None => Err(LibNotFound)
    }
  }
}

///|
let lpath_warn_deprecated_missing_stdlib : @lib.WarnMsg[
  @lib.CAst[@library.FullPath],
] = @lib.CWarnings::create(
  name="deprecated-missing-stdlib",
  category=@lib.Deprecation::get_generic_cat("9.0"),
  qid => {
    @lib.str("Loading Stdlib without prefix is deprecated.") +
    @lib.spc() +
    @lib.str("Use \"From Stdlib Require ") +
    @library.pr_qualid(qid) +
    @lib.str("\"") +
    @lib.spc() +
    @lib.str("or the deprecated \"From Coq Require ") +
    @library.pr_qualid(qid) +
    @lib.str("\"") +
    @lib.spc() +
    @lib.str("for compatibility with older Coq versions.")
  },
)

///|
/// Locates a library by implicit name. Returns [Err(LibUnmappedDir)] if the
/// library is not in the path, [Err(LibNotFound)] if there is no
/// corresponding file in the path. (Temporary handling of the deprecated
/// loading of Stdlib without root.)
pub fn locate_qualified_library(
  root? : @kernel.DirPath,
  qid : @lib.CAst[@library.FullPath],
) -> Result[(@kernel.DirPath, String), LoadpathError] raise {
  let root_stdlib = @library.add_dirpath_suffix(
    @kernel.DirPath::empty(),
    "Stdlib",
  )
  let r = lpath_locate_qualified_library_gen(root?, qid)
  match (root, r) {
    (Some(_), r) | (None, Ok(_) as r) => r
    (None, Err(_) as e) =>
      match lpath_locate_qualified_library_gen(root=root_stdlib, qid) {
        Err(_) => e
        Ok(_) as o => {
          lpath_warn_deprecated_missing_stdlib.warn(qid, loc?=qid.loc)
          o
        }
      }
  }
}

// ---------------------------------------------------------------------------
// Extending the load path

///|
/// Adds a path to the Rocq and ML paths.
pub(all) struct VoPath {
  /// Filesystem path containing vo/ml files
  unix_path : String
  /// Rocq prefix for the path
  coq_path : @kernel.DirPath
  /// [implicit = true] avoids having to qualify with [coq_path]; true for
  /// -R, false for -Q in command line
  implicit : Bool
  /// whether we explore sub-directories
  recursive : Bool
  /// true for automatically added paths (eg user-contrib), which are assumed
  /// to be installed files. False is assumed to be local files (ie current
  /// development).
  installed : Bool
}

///|
let lpath_warn_cannot_open_path : @lib.WarnMsg[String] = @lib.CWarnings::create(
  name="cannot-open-path",
  category=@lib.CoreCategories::filesystem(),
  unix_path => @lib.str("Cannot open ") + @lib.str(unix_path),
)

///|
let lpath_warn_cannot_use_directory : @lib.WarnMsg[String] = @lib.CWarnings::create(
  name="cannot-use-directory",
  category=@lib.CoreCategories::filesystem(),
  d => {
    @lib.str("Directory ") +
    @lib.str(d) +
    @lib.strbrk(" cannot be used as a Rocq identifier (skipped)")
  },
)

///|
/// [convert_string]: [None] for OCaml's [Exit].
fn lpath_convert_string(d : String) -> String? raise {
  match @clib.Unicode::ident_refutation(d) {
    None => Some(d)
    Some(_) => {
      let d = @clib.Unicode::escaped_if_non_utf8(d)
      lpath_warn_cannot_use_directory.warn(d)
      None
    }
  }
}

///|
pub fn add_vo_path(lp : VoPath) -> Unit raise {
  let unix_path = lp.unix_path
  let implicit = lp.implicit
  let recursive = lp.recursive
  let installed = lp.installed
  if sys_exists_dir(unix_path) {
    let dirs = if recursive { sys_all_subdirs(unix_path) } else { [] }
    // List.sort is stable
    dirs.sort_by((a, b) => @clib.CString::compare(a.0, b.0))
    let prefix = lp.coq_path.ids
    let converted : Array[(String, @kernel.DirPath)] = []
    for d in dirs {
      let (lp_, cp) = d
      // List.rev_map convert_string cp @ prefix: rev_map converts the
      // components from the first (outermost) one and stops at the first
      // [Exit]. DirPath stores identifiers outermost-first: the prefix, then
      // the subdirectories from the outermost one.
      let ids = prefix.copy()
      let mut ok = true
      for c in cp {
        match lpath_convert_string(c) {
          Some(id) => ids.push(id)
          None => {
            ok = false
            break
          }
        }
      }
      if ok {
        converted.push((lp_, @kernel.DirPath::make(ids)))
      }
    }
    // deeper dirs registered first and thus be found last
    converted.rev_in_place()
    for d in converted {
      lpath_add_load_path(installed~, d.0, implicit~, d.1)
    }
    lpath_add_load_path(installed~, unix_path, implicit~, lp.coq_path)
  } else {
    lpath_warn_cannot_open_path.warn(unix_path)
  }
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(lpath_load_paths)
  @clib.keep_alive(lpath_warn_file_found_multiple_times)
  @clib.keep_alive(lpath_warn_overriding_logical_loadpath)
  @clib.keep_alive(lpath_warn_deprecated_missing_stdlib)
  @clib.keep_alive(lpath_warn_cannot_open_path)
  @clib.keep_alive(lpath_warn_cannot_use_directory)
}
