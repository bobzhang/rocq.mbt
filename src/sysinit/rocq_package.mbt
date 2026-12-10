// Port of lib/rocq_package.ml (+ rocq_package.mli): Rocq packages (encoded
// as findlib packages), used by Coqinit for [-package].
//
// Names: [Rocq_package.t] is [RocqPackage]; [Rocq_package.resolve] is
// [RocqPackage::resolve].
//
// Deviations:
// - There is no Findlib: the findlib packages that [resolve] can find are
//   those declared with [RocqPackage::declare_findlib_package] (name,
//   package directory, the value of the META field "rocqpath" if any, and
//   the "requires" dependencies), standing for the installed META files.
//   The statically linked plugins of Mltop ([Mltop::declare_static_plugin])
//   are not part of this registry: they have no "rocqpath" field, so
//   [resolve] would drop them anyway, but naming one in [-package] fails
//   with "Failed to locate package".
// - [Findlib.package_deep_ancestors] is a depth-first search over the
//   declared dependencies (dependencies first, each package once); a cycle
//   is reported as [Findlib.Package_loop] on the package met again.
//   [Fl_package_base.query] cannot fail on a declared package.

///|
/// [Rocq_package.t]: a Rocq package (encoded as a findlib package).
#derive(Eq, Debug)
pub(all) struct RocqPackage {
  /// Package name (fully-qualified findlib package name).
  name : String
  /// Directory holding the package's Rocq files (first argument of "-Q").
  dir : String
  /// Logical path associated to the directory (second argument of "-Q").
  logpath : String
}

///|
/// A declared findlib package (see the header).
priv struct RpkgFindlibPackage {
  package_dir : String
  rocqpath : String?
  requires : Array[String]
}

///|
let rpkg_registry : Map[String, RpkgFindlibPackage] = Map([])

///|
/// Declare the findlib package [name] installed in [package_dir], with the
/// META field "rocqpath" [rocqpath] (if any) and the dependencies
/// [requires] (see the header).
pub fn RocqPackage::declare_findlib_package(
  name : String,
  package_dir~ : String,
  rocqpath? : String,
  requires~ : Array[String] = [],
) -> Unit {
  rpkg_registry[name] = { package_dir, rocqpath, requires, }
}

///|
/// Remove a package declared with [declare_findlib_package].
pub fn RocqPackage::remove_findlib_package(name : String) -> Unit {
  rpkg_registry.remove(name)
}

///|
/// Errors of [Findlib.package_deep_ancestors].
priv suberror RpkgFindlibError {
  RpkgNoSuchPackage(String)
  RpkgPackageLoop(String)
}

///|
fn rpkg_visit(
  res : Array[String],
  done : Map[String, Bool],
  p : String,
) -> Unit raise RpkgFindlibError {
  match done.get(p) {
    Some(true) => return
    Some(false) => raise RpkgPackageLoop(p)
    None => ()
  }
  let pkg = match rpkg_registry.get(p) {
    Some(pkg) => pkg
    None => raise RpkgNoSuchPackage(p)
  }
  done[p] = false
  for d in pkg.requires {
    rpkg_visit(res, done, d)
  }
  done[p] = true
  res.push(p)
}

///|
/// [Findlib.package_deep_ancestors [] ps]
fn rpkg_deep_ancestors(
  ps : @list.List[String],
) -> Array[String] raise RpkgFindlibError {
  let res = []
  let done : Map[String, Bool] = Map([])
  for p in ps {
    rpkg_visit(res, done, p)
  }
  res
}

///|
/// [Rocq_package.resolve ps]: resolve the Rocq packages [ps], together
/// with their transitive dependencies. A user error is triggered if a
/// package does not exist, or if a dependency loop is found.
pub fn RocqPackage::resolve(
  ps : @list.List[String],
) -> @list.List[RocqPackage] raise {
  if ps.is_empty() {
    return @list.List([])
  }
  let ps = rpkg_deep_ancestors(ps) catch {
    RpkgNoSuchPackage(p) =>
      @lib.CErrors::user_err(
        @lib.str("Failed to locate package ") + @lib.str(p),
      )
    RpkgPackageLoop(p) =>
      @lib.CErrors::user_err(
        @lib.str("Dependency loop on package: ") + @lib.str(p),
      )
  }
  let query = (p : String) => {
    let pkg = rpkg_registry.get(p).unwrap()
    match pkg.rocqpath {
      None => None
      Some(logpath) => {
        let dir = @boot.Filename::concat(pkg.package_dir, "rocq.d")
        Some({ name: p, dir, logpath, })
      }
    }
  }
  @list.List(ps.filter_map(query))
}
