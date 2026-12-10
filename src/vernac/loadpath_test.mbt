// Tests of Loadpath (logical/physical path resolution) and ComExtraDeps,
// through an in-memory file system installed with
// [@vernac.set_file_system].

///|
/// An in-memory file system: directories (with their entries in creation
/// order) and files (with their size).
struct LptFs {
  dirs : Map[String, Array[String]]
  files : Map[String, Int64]
  cwd : Ref[String]
}

///|
fn lpt_split(p : String) -> Array[String] {
  p.split("/").filter(s => s != "").map(s => s.to_owned()).collect()
}

///|
/// Absolute normal form of [p] relative to the current directory.
fn LptFs::norm(self : LptFs, p : String) -> String {
  let base = if p.has_prefix("/") { [] } else { lpt_split(self.cwd.val) }
  let parts = base
  for c in lpt_split(p) {
    match c {
      "." => ()
      ".." => if !parts.is_empty() { parts.pop() |> ignore }
      c => parts.push(c)
    }
  }
  "/" + parts.join("/")
}

///|
fn LptFs::mkdir(self : LptFs, p : String) -> Unit {
  let p = self.norm(p)
  if self.dirs.contains(p) {
    return
  }
  self.dirs.set(p, [])
  if p != "/" {
    let parts = lpt_split(p)
    let name = parts.pop().unwrap()
    let parent = "/" + parts.join("/")
    self.mkdir(parent)
    self.dirs.get(parent).unwrap().push(name)
  }
}

///|
fn LptFs::touch(self : LptFs, p : String, size~ : Int64 = 10L) -> Unit {
  let p = self.norm(p)
  let parts = lpt_split(p)
  let name = parts.pop().unwrap()
  let parent = "/" + parts.join("/")
  self.mkdir(parent)
  self.dirs.get(parent).unwrap().push(name)
  self.files.set(p, size)
}

///|
fn LptFs::install(self : LptFs) -> Unit {
  @vernac.set_file_system({
    getcwd: () => self.cwd.val,
    chdir: p => {
      let p = self.norm(p)
      if self.dirs.contains(p) {
        self.cwd.val = p
      } else {
        raise @vernac.SysError(p + ": No such file or directory")
      }
    },
    file_exists: p => {
      let p = self.norm(p)
      self.dirs.contains(p) || self.files.contains(p)
    },
    is_directory: p => {
      let p = self.norm(p)
      if self.dirs.contains(p) {
        true
      } else if self.files.contains(p) {
        false
      } else {
        raise @vernac.SysError(p + ": No such file or directory")
      }
    },
    readdir: p => {
      match self.dirs.get(self.norm(p)) {
        Some(l) => l.copy()
        None => raise @vernac.SysError(p + ": No such file or directory")
      }
    },
    stat: p => {
      let p = self.norm(p)
      if self.dirs.contains(p) {
        { st_kind: StatDir, st_size: 4096L, }
      } else {
        match self.files.get(p) {
          Some(size) => { st_kind: StatReg, st_size: size, }
          None => raise @vernac.UnixError("ENOENT")
        }
      }
    },
  })
}

///|
fn lpt_fs(cwd : String) -> LptFs {
  let fs = { dirs: {}, files: {}, cwd: Ref("/"), }
  fs.mkdir(cwd)
  fs.cwd.val = cwd
  fs.install()
  // fresh load path
  for p in @vernac.get_load_paths() {
    @vernac.remove_load_path(p.physical())
  }
  @vernac.load_vos_libraries.val = false
  fs
}

///|
fn lpt_dp(s : String) -> @kernel.DirPath {
  @kernel.DirPath::make(lpt_split(s.replace_all(old=".", new="/")))
}

///|
fn lpt_paths() -> String {
  @vernac.get_load_paths()
  .to_array()
  .map(p => @lib.string_of_ppcmds(p.pp()))
  .join("\n")
}

///|
/// Run [f] and return the warnings it emits.
fn lpt_warnings(f : () -> Unit raise) -> Array[String] raise {
  let msgs : Array[String] = []
  let id = @lib.Feedback::add_feeder(fb => {
    match fb.contents {
      Message(Warning, _, _, pp) => msgs.push(@lib.string_of_ppcmds(pp))
      _ => ()
    }
  })
  defer @lib.Feedback::del_feeder(id)
  f()
  msgs
}

///|
fn lpt_err(f : () -> Unit raise) -> String {
  try {
    f()
    "no error"
  } catch {
    e => @lib.string_of_ppcmds(@lib.CErrors::print(e))
  }
}

///|
fn lpt_vo_path(
  unix_path : String,
  coq_path : String,
  implicit~ : Bool = true,
  recursive~ : Bool = true,
  installed~ : Bool = false,
) -> @vernac.VoPath {
  { unix_path, coq_path: lpt_dp(coq_path), implicit, recursive, installed, }
}

///|
fn lpt_qid(s : String) -> @lib.CAst[@library.FullPath] {
  @library.qualid_of_string(s) catch {
    _ => abort("bad qualid")
  }
}

///|
fn lpt_show_qualified(
  r : Result[(@kernel.DirPath, String), @vernac.LoadpathError],
) -> String {
  match r {
    Ok((dp, f)) => "Ok(" + dp.to_string() + ", " + f + ")"
    Err(e) => "Err(" + @debug.to_string(e) + ")"
  }
}

///|
test "loadpath: add_vo_path scans subdirectories" {
  let fs = lpt_fs("/proj")
  fs.mkdir("/proj/theories/B")
  fs.mkdir("/proj/theories/A/C")
  fs.mkdir("/proj/theories/.git")
  fs.mkdir("/proj/theories/CVS")
  fs.mkdir("/proj/theories/bad-name")
  fs.mkdir("/proj/theories/A/My dir")
  fs.touch("/proj/theories/A/x.vo")
  // a file whose name looks like a directory is not a subdirectory
  fs.touch("/proj/theories/D")
  let w = lpt_warnings(() => @vernac.add_vo_path(lpt_vo_path("theories", "Foo")))
  // "bad-name" is not an identifier: ok_dirname rejects it, so it is
  // silently skipped by System.all_subdirs.
  assert_eq(w, [])
  // most recent first: the root, then the subdirectories in
  // String.compare order (deeper dirs registered first, found last)
  assert_eq(
    lpt_paths(),
    (
      #|  Foo /proj/theories
      #|  Foo.A /proj/theories/A
      #|  Foo.A.C /proj/theories/A/C
      #|  Foo.B /proj/theories/B
    ),
  )
  // the logical path of a physical one
  let p = @vernac.find_load_path("/proj/theories/A/C").unwrap()
  assert_eq(p.logical().to_string(), "Foo.A.C")
  // relative path: canonical name through chdir/getcwd
  fs.cwd.val = "/proj/theories"
  assert_eq(@vernac.find_load_path("A").unwrap().physical(), "/proj/theories/A")
  assert_true(@vernac.find_load_path("/nonexistent") is None)
  assert_eq(
    @vernac.find_with_logical_path(lpt_dp("Foo.B"))
    .to_array()
    .map(p => p.physical()),
    ["/proj/theories/B"],
  )
  @vernac.remove_load_path("/proj/theories/B")
  assert_true(@vernac.find_with_logical_path(lpt_dp("Foo.B")).is_empty())
}

///|
test "loadpath: non-recursive, installed, missing path and overriding" {
  let fs = lpt_fs("/w")
  fs.mkdir("/lib/user-contrib/Bar/Sub")
  let w = lpt_warnings(() => {
    @vernac.add_vo_path(
      lpt_vo_path(
        "/lib/user-contrib/Bar",
        "Bar",
        recursive=false,
        installed=true,
      ),
    )
    @vernac.add_vo_path(lpt_vo_path("/missing", "Miss"))
  })
  assert_eq(w, ["Cannot open /missing [cannot-open-path,filesystem,default]"])
  assert_eq(lpt_paths(), "i Bar /lib/user-contrib/Bar")
  // remapping a physical path to another logical path warns
  let w = lpt_warnings(() => {
    @vernac.add_vo_path(
      lpt_vo_path("/lib/user-contrib/Bar", "Baz", recursive=false),
    )
  })
  assert_eq(w, [
    "/lib/user-contrib/Bar was previously bound to Bar; it is remapped to Baz\n[overriding-logical-loadpath,filesystem,default]",
  ])
  assert_eq(lpt_paths(), "  Baz /lib/user-contrib/Bar")
  // same logical path, same implicit status: nothing changes; a different
  // implicit status replaces the binding without warning
  let w = lpt_warnings(() => {
    @vernac.add_vo_path(
      lpt_vo_path("/lib/user-contrib/Bar", "Baz", recursive=false),
    )
    @vernac.add_vo_path(
      lpt_vo_path(
        "/lib/user-contrib/Bar",
        "Baz",
        recursive=false,
        implicit=false,
      ),
    )
  })
  assert_eq(w, [])
  let p = @vernac.get_load_paths().head().unwrap()
  assert_false(p.path_implicit)
  // a path with a space is quoted when printed
  fs.mkdir("/my dir")
  @vernac.add_vo_path(lpt_vo_path("/my dir", "Sp", recursive=false))
  assert_eq(
    @lib.string_of_ppcmds(@vernac.get_load_paths().head().unwrap().pp()),
    "  Sp \"/my dir\"",
  )
}

///|
test "loadpath: locate_qualified_library and locate_absolute_library" {
  let fs = lpt_fs("/proj")
  fs.touch("/proj/theories/A/x.vo")
  fs.touch("/proj/theories/top.vo")
  fs.touch("/proj/theories/A/C/y.vo")
  fs.touch("/proj/other/A/x.vo")
  fs.touch("/proj/other/A/z.vo")
  @vernac.add_vo_path(lpt_vo_path("/proj/theories", "Foo"))
  // -Q: not implicit
  @vernac.add_vo_path(lpt_vo_path("/proj/other", "Q", implicit=false))
  // partially qualified name, through an implicit (-R) binding
  assert_eq(
    lpt_show_qualified(@vernac.locate_qualified_library(lpt_qid("C.y"))),
    "Ok(Foo.A.C.y, /proj/theories/A/C/y.vo)",
  )
  assert_eq(
    lpt_show_qualified(@vernac.locate_qualified_library(lpt_qid("A.x"))),
    "Ok(Foo.A.x, /proj/theories/A/x.vo)",
  )
  // exact match
  assert_eq(
    lpt_show_qualified(@vernac.locate_qualified_library(lpt_qid("Foo.top"))),
    "Ok(Foo.top, /proj/theories/top.vo)",
  )
  // -Q bindings need the prefix
  assert_eq(
    lpt_show_qualified(@vernac.locate_qualified_library(lpt_qid("Q.A.z"))),
    "Ok(Q.A.z, /proj/other/A/z.vo)",
  )
  assert_eq(
    lpt_show_qualified(@vernac.locate_qualified_library(lpt_qid("A.z"))),
    "Err(LibNotFound)",
  )
  // From root
  assert_eq(
    lpt_show_qualified(
      @vernac.locate_qualified_library(root=lpt_dp("Q"), lpt_qid("A.x")),
    ),
    "Ok(Q.A.x, /proj/other/A/x.vo)",
  )
  assert_eq(
    lpt_show_qualified(@vernac.locate_qualified_library(lpt_qid("Nope.x"))),
    "Err(LibUnmappedDir)",
  )
  // absolute names
  match @vernac.locate_absolute_library(lpt_dp("Foo.A.x")) {
    Ok(f) => assert_eq(f, "/proj/theories/A/x.vo")
    Err(_) => fail("Foo.A.x not found")
  }
  assert_true(
    @vernac.locate_absolute_library(lpt_dp("Foo.A.w")) is Err(LibNotFound),
  )
  assert_true(
    @vernac.locate_absolute_library(lpt_dp("Nope.w")) is Err(LibUnmappedDir),
  )
  // error messages of Loadpath.Error.raise
  assert_eq(
    lpt_err(() => @vernac.LoadpathError::LibUnmappedDir.raise_(lpt_dp("Nope.w"))),
    "Cannot load Nope.w: no physical path bound to Nope\n",
  )
  assert_eq(
    lpt_err(() => @vernac.LoadpathError::LibNotFound.raise_(lpt_dp("Foo.A.w"))),
    "Cannot find library Foo.A.w in loadpath",
  )
  @vernac.load_vos_libraries.val = true
  assert_eq(
    lpt_err(() => @vernac.LoadpathError::LibNotFound.raise_(lpt_dp("Foo.A.w"))),
    "Cannot find library Foo.A.w in loadpath (while searching for a .vos file)",
  )
  @vernac.load_vos_libraries.val = false
}

///|
test "loadpath: .vos files, ambiguity and Stdlib fallback" {
  let fs = lpt_fs("/proj")
  fs.touch("/proj/th/x.vo")
  fs.touch("/proj/th/x.vos", size=0L)
  fs.touch("/proj/th/y.vo")
  fs.touch("/proj/th/y.vos", size=12L)
  fs.touch("/proj/th/S1/amb.vo")
  fs.touch("/proj/th/S2/amb.vo")
  fs.touch("/std/Arith/Plus.vo")
  @vernac.add_vo_path(lpt_vo_path("/proj/th", "T"))
  @vernac.load_vos_libraries.val = true
  // an empty .vos file is ignored
  assert_eq(
    lpt_show_qualified(@vernac.locate_qualified_library(lpt_qid("T.x"))),
    "Ok(T.x, /proj/th/x.vo)",
  )
  assert_eq(
    lpt_show_qualified(@vernac.locate_qualified_library(lpt_qid("T.y"))),
    "Ok(T.y, /proj/th/y.vos)",
  )
  @vernac.load_vos_libraries.val = false
  assert_eq(
    lpt_show_qualified(@vernac.locate_qualified_library(lpt_qid("T.y"))),
    "Ok(T.y, /proj/th/y.vo)",
  )
  // two -R subdirectories match: find_unique fails on the local block
  assert_eq(
    lpt_err(() => @vernac.locate_qualified_library(lpt_qid("amb")) |> ignore),
    "Required library amb matches several files in path (found\n/proj/th/S1/amb.vo and /proj/th/S2/amb.vo).",
  )
  // Loading Stdlib without prefix
  @vernac.add_vo_path(lpt_vo_path("/std", "Stdlib", implicit=false))
  let res = Ref("")
  let w = lpt_warnings(() => {
    res.val = lpt_show_qualified(
      @vernac.locate_qualified_library(lpt_qid("Arith.Plus")),
    )
  })
  assert_eq(res.val, "Ok(Stdlib.Arith.Plus, /std/Arith/Plus.vo)")
  assert_eq(w, [
    (
      #|Loading Stdlib without prefix is deprecated.
      #|Use "From Stdlib Require Arith.Plus"
      #|or the deprecated "From Coq Require Arith.Plus"
      #|for compatibility with older Coq versions.
      #|[deprecated-missing-stdlib,deprecated-since-9.0,deprecated,default]
    ),
  ])
  // with an explicit root there is no fallback
  assert_eq(
    lpt_show_qualified(
      @vernac.locate_qualified_library(root=lpt_dp("T"), lpt_qid("Arith.Plus")),
    ),
    "Err(LibUnmappedDir)",
  )
}

///|
test "loadpath: locate_file" {
  let fs = lpt_fs("/proj")
  fs.touch("/proj/a/f.v")
  fs.touch("/proj/b/f.v")
  fs.touch("/proj/b/g.v")
  @vernac.add_vo_path(lpt_vo_path("/proj/a", "A", recursive=false))
  @vernac.add_vo_path(lpt_vo_path("/proj/b", "B", recursive=false))
  let res = Ref("")
  let w = lpt_warnings(() => res.val = @vernac.locate_file("f.v"))
  // most recent path first
  assert_eq(res.val, "/proj/b/f.v")
  assert_eq(w, [
    "f.v has been found in [ /proj/b ; /proj/a ];\nloading /proj/b/f.v [ambiguous-file-name,filesystem,default]",
  ])
  assert_eq(@vernac.locate_file("g.v"), "/proj/b/g.v")
  assert_eq(@vernac.locate_file("/proj/a/f.v"), "/proj/a/f.v")
  assert_eq(
    lpt_err(() => @vernac.locate_file("h.v") |> ignore),
    "Can't find file h.v on loadpath.",
  )
  assert_eq(
    lpt_err(() => @vernac.locate_file("./h.v") |> ignore),
    "Can't find file ./h.v.",
  )
}

///|
test "com_extra_deps: declare and query extra dependencies" {
  let fs = lpt_fs("/proj")
  fs.touch("/proj/a/data/file.txt")
  fs.touch("/proj/b/data/file.txt")
  fs.touch("/proj/b/other.txt")
  @vernac.add_vo_path(lpt_vo_path("/proj/a", "D", recursive=false))
  @vernac.add_vo_path(lpt_vo_path("/proj/b", "D", recursive=false))
  let w = lpt_warnings(() => {
    @vernac.declare_extra_dep(
      from_=lpt_dp("D"),
      file="data/file.txt",
      Some("f"),
    )
  })
  // the most recent binding is selected
  assert_eq(w, [
    "File data/file.txt found twice in D: /proj/b/data/file.txt (selected),\n/proj/a/data/file.txt. [ambiguous-extra-dep,filesystem,default]",
  ])
  assert_eq(@vernac.query_extra_dep("f"), "/proj/b/data/file.txt")
  assert_true(
    try {
      @vernac.query_extra_dep("g") |> ignore
      false
    } catch {
      @library.NotFound => true
    },
  )
  assert_eq(
    lpt_err(() => {
      @vernac.declare_extra_dep(from_=lpt_dp("D"), file="other.txt", Some("f"))
    }),
    "Extra dependency f already bound to /proj/b/data/file.txt.",
  )
  // no identifier: only checks that the file exists
  @vernac.declare_extra_dep(from_=lpt_dp("D"), file="other.txt", None)
  assert_eq(
    lpt_err(() => {
      @vernac.declare_extra_dep(from_=lpt_dp("D"), file="nope.txt", None)
    }),
    "File nope.txt not found in D.",
  )
  assert_eq(
    lpt_err(() => @vernac.declare_extra_dep(from_=lpt_dp("E"), file="x", None)),
    "No LoadPath found for E.",
  )
}
