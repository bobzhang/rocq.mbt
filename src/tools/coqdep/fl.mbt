// Port of tools/coqdep/lib/fl.ml
//
// Deviations:
// - Findlib is the minimal one of findlib.mbt (META files found on the
//   search path; statically linked packages otherwise, see there).
// - [findlib_deep_resolve] also drops the packages linked into this program
//   ([FlPackage::linked]: the statically linked plugins, such as
//   [rocq-runtime.plugins.ltac], and the runtime libraries), as it drops
//   [static_libs]: there is no plugin file to depend on. A plugin given by a
//   META file on the search path (e.g. a local META.rocq-runtime, as in the
//   test-suite's findlib-local case) is resolved as upstream.
// - [Fl_internals.No_such_package] is the suberror [FlNoSuchPackage]; its
//   printer is registered by [init_fl] (init_order.mbt).
// - [Internal.get_worker_path]: when Findlib finds a META file for
//   [rocq-runtime], [DIR/rocqworker] as upstream; otherwise (the port's
//   normal case) the program compiling the files is the [rocq] executable
//   itself (there is no rocqworker: [rocq compile] runs in process), so the
//   worker is the running executable ([Boot.Env.rocqbin ()] /
//   [Filename.basename Sys.executable_name]). Both go through
//   [relative_if_dune].
// - [static_libs] (a [Lazy.t]) is recomputed when Findlib is initialised
//   again (once per run).

///|
let coqc_predicates : Array[String] = ["native"]

///|
/// [Fl_internals.fl_split_in_words s]: splits [s] in words separated by
/// commas and/or whitespace.
fn fl_split_in_words(s : String) -> Array[String] {
  let res = []
  let l = s.length()
  let mut i = 0
  let mut j = 0
  while j < l {
    match s[j] {
      ' ' | '\t' | '\n' | '\r' | ',' => {
        if i < j {
          res.push(str_sub(s, i, j - i))
        }
        j = j + 1
        i = j
      }
      _ => j = j + 1
    }
  }
  if i < j {
    res.push(str_sub(s, i, j - i))
  }
  res
}

///|
/// [Fl_internals.fl_find_plugins lib]: simulate what fl_dynload does.
fn fl_find_plugins(lib : String) -> Array[String] raise {
  let base = package_directory(lib)
  let archive = package_property(coqc_predicates, lib, "plugin") catch {
    @clib.NotFound =>
      package_property_2(["plugin", ..coqc_predicates], lib, "archive").0 catch {
        @clib.NotFound => ""
        e => raise e
      }
    e => raise e
  }
  fl_split_in_words(archive).map(p => resolve_path(base~, p))
}

///|
/// [Fl_internals.No_such_package]: first string is the v file which
/// triggered the error, rest is [Fl_package_base.No_such_package].
priv suberror FlError {
  FlNoSuchPackage(String, String, String)
}

///|
/// [let () = CErrors.register_handler ...] of [Fl_internals]
fn init_fl() -> Unit {
  @lib.CErrors::register_handler(e => {
    match e {
      FlNoSuchPackage(vfile, p, msg) => {
        let paths = findlib_search_path()
        Some(
          @lib.hov(
            0,
            @lib.str("In file") +
            @lib.spc() +
            @lib.str(vfile) +
            @lib.spc() +
            @lib.str("findlib error: ") +
            @lib.str(p) +
            @lib.str(" not found in:") +
            @lib.cut() +
            @lib.v(
              0,
              @lib.prlist_with_sep(@lib.cut, @lib.str, @list.List(paths)),
            ) +
            @lib.fnl() +
            @lib.str(msg),
          ),
        )
      }
      _ => None
    }
  })
}

///|
/// [relative_if_dune path]: relativize the path if inside the current dune
/// workspace; if we relativize paths outside the dune workspace it fails
/// so make sure to avoid it.
fn relative_if_dune(path : String) -> String {
  match @env.get_env_var("DUNE_SOURCEROOT") {
    Some(dune) if is_prefix(@boot.Filename::concat(dune, "_build"), path) =>
      normalize_path(to_relative_path(path))
    _ => normalize_path(path)
  }
}

///|
/// [findlib_resolve ~package]
fn findlib_resolve(package_~ : String) -> (String, Array[String]) raise {
  let meta_file = package_meta_file(package_)
  let cmxss = fl_find_plugins(package_)
  let meta_file = relative_if_dune(meta_file)
  let cmxs_file = cmxss.map(relative_if_dune)
  (meta_file, cmxs_file)
}

///|
/// [Lazy.force static_libs] ([None]: not forced since Findlib's
/// initialisation).
let static_libs_cache : Ref[@hashset.HashSet[String]?] = Ref(None)

///|
/// [static_libs]
fn static_libs() -> @hashset.HashSet[String] raise {
  match static_libs_cache.val {
    Some(s) => s
    None => {
      let packages = package_deep_ancestors(coqc_predicates, [
        "rocq-runtime.toplevel",
      ])
      let s = @hashset.HashSet::from_array(packages)
      static_libs_cache.val = Some(s)
      s
    }
  }
}

///|
/// [findlib_deep_resolve ~package] (the inner one)
fn findlib_deep_resolve_inner(
  package_~ : String,
) -> (Array[String], Array[String]) raise {
  let packages = package_deep_ancestors(coqc_predicates, [package_])
  let packages = packages.filter(package_ => {
    !static_libs().contains(package_) && !find_package(package_).linked
  })
  let metas = []
  let mut cmxss : Array[String] = []
  for package_ in packages {
    let (meta, cmxss2) = findlib_resolve(package_~)
    metas.insert(0, meta)
    cmxss = [..cmxss2, ..cmxss]
  }
  (metas, cmxss)
}

///|
/// [findlib_deep_resolve ~file ~package]
fn findlib_deep_resolve(
  file~ : String,
  package_~ : String,
) -> (Array[String], Array[String]) raise {
  findlib_deep_resolve_inner(package_~) catch {
    NoSuchPackage(p, m) => raise FlNoSuchPackage(file, p, m)
    e => raise e
  }
}

///|
/// [Internal.get_worker_path ()] (see the header).
fn get_worker_path_internal() -> String raise {
  let top = "rocqworker"
  let pkg = find_package("rocq-runtime")
  let file = if pkg.linked {
    @boot.Filename::concat(
      @boot.Env::rocqbin(),
      @boot.Filename::basename(@boot.executable_name()),
    )
  } else {
    let dir = pkg.dir
    let exe = ""
    @boot.Filename::concat(dir, top + exe)
  }
  relative_if_dune(file)
}
