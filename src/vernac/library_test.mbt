// Tests for library.mbt: compiling a library to an in-memory .vo
// ([Library::save_library_to] through a [LibraryMemStore]) and Requiring
// it from other compilation units of the same process, the files being
// found through Loadpath (whose file system is backed by the store).
//
// Library [Lt.A]:
//   Axiom ax : Set.                     (a kept name object "ax")
//   Lemma th : Set. Proof. exact ax. Qed.
//   Module M. Axiom x : Set. End M.
//   + a synterp object recording its loads
// Library [Lt.B]: Require Lt.A.  Axiom bx : Set.
// Library [Lt.C]: Require Lt.B.

///|
let libt_ml_declared : Ref[Bool] = Ref(false)

///|
/// The store and the file system of the tests: the directory "/lib" holds
/// the files of the store.
let libt_mem : @vernac.LibraryMemStore = @vernac.LibraryMemStore::new()

///|
let libt_lib_files : Array[String] = []

///|
/// Drop the "." components of an absolute path.
fn libt_norm(p : String) -> String {
  let parts = p
    .split("/")
    .filter(c => c != "" && c != ".")
    .map(c => c.to_owned())
    .collect()
  "/" + parts.join("/")
}

///|
let libt_cwd : Ref[String] = Ref("/")

///|
fn libt_install() -> Unit {
  let mem = libt_mem.store()
  @vernac.Library::set_library_store({
    save: (f, vo) => {
      (mem.save)(f, vo)
      let base = match f.rev_find("/") {
        Some(i) => f[i + 1:].to_owned()
        None => f
      }
      if !libt_lib_files.contains(base) {
        libt_lib_files.push(base)
      }
    },
    load: f => (mem.load)(f),
  })
  let is_dir = (p : String) => {
    let p = libt_norm(p)
    p == "/" || p == "/lib"
  }
  @vernac.set_file_system({
    getcwd: () => libt_cwd.val,
    chdir: p => {
      if is_dir(p) {
        libt_cwd.val = libt_norm(p)
      } else {
        raise @vernac.SysError(p + ": No such file or directory")
      }
    },
    file_exists: p => is_dir(p) || libt_mem.mem(libt_norm(p)),
    is_directory: p => {
      if is_dir(p) {
        true
      } else if libt_mem.mem(libt_norm(p)) {
        false
      } else {
        raise @vernac.SysError(p + ": No such file or directory")
      }
    },
    readdir: p => {
      let p = libt_norm(p)
      if p == "/" {
        ["lib"]
      } else if p == "/lib" {
        libt_lib_files.copy()
      } else {
        raise @vernac.SysError(p + ": No such file or directory")
      }
    },
    stat: p => {
      if is_dir(p) {
        { st_kind: StatDir, st_size: 4096L, }
      } else if libt_mem.mem(libt_norm(p)) {
        { st_kind: StatReg, st_size: 100L, }
      } else {
        raise @vernac.UnixError("ENOENT")
      }
    },
  })
}

///|
fn libt_dp(s : String) -> @kernel.DirPath {
  @kernel.DirPath::make(s.split(".").map(x => x.to_owned()).collect())
}

///|
/// Start a fresh compilation unit [name] (all summaries reset), with the
/// load path "/lib" bound to [Lt].
fn libt_fresh(name : String) -> @kernel.DirPath raise {
  if !libt_ml_declared.val {
    libt_ml_declared.val = true
    @library.Summary::declare_ml_modules_summary({
      stage: Synterp,
      freeze_function: () => [],
      unfreeze_function: _ => (),
      init_function: () => (),
    })
  }
  libt_install()
  @library.Lib::init()
  // a new compilation unit starts with an empty opaque table (upstream:
  // a new process); other test files of the package may have left handles
  @vernac.OpaquesSummary::init()
  @vernac.add_vo_path({
    unix_path: "/lib",
    coq_path: libt_dp("Lt"),
    implicit: false,
    recursive: false,
    installed: false,
  })
  let dp = libt_dp(name)
  @vernac.start_library(dp)
  dp
}

///|
/// [Vernacinterp.fs_intern]: locate the library with Loadpath and intern
/// its file.
fn libt_fs_intern(
  dp : @kernel.DirPath,
) -> (Result[@vernac.LibraryT, Error], @vernac.LibraryProvenance) raise {
  match @vernac.locate_absolute_library(dp) {
    Ok(file) => @vernac.Library::intern_from_file(file)
    Err(e) => e.raise_(dp)
  }
}

///|
/// [Require] of [dirs] (the synterp then the interp part).
fn libt_require(dirs : Array[String]) -> Unit raise {
  let libs = @vernac.Library::require_library_syntax_from_dirpath(
    intern=libt_fs_intern,
    @list.List(dirs.map(d => (None, libt_dp(d)))),
  )
  @vernac.Library::require_library_from_dirpath(libs)
}

///|
/// A kept object naming a constant: pushed in the Nametab when cached
/// ([Until 1]), loaded ([Until i]) and opened ([Exactly i]).
let libt_name_obj : (String, Unit) -> @library.Obj = @library.declare_named_object({
    ..@library.default_object("LIBTEST-NAME"),
    cache_function: on => {
      let ((sp, kn), _) = on
      @library.Nametab::push(Until(1), sp, ConstRef(@kernel.KerPair::make1(kn)))
    },
    load_function: (i, on) => {
      let ((sp, kn), _) = on
      @library.Nametab::push(Until(i), sp, ConstRef(@kernel.KerPair::make1(kn)))
    },
    open_function: (_, i, on) => {
      let ((sp, kn), _) = on
      @library.Nametab::push(
        Exactly(i),
        sp,
        ConstRef(@kernel.KerPair::make1(kn)),
      )
    },
    classify_function: _ => Keep,
  },
)

///|
/// The loads of [libt_syntax_obj] (its payload and the depth).
let libt_syntax_loads : Array[(String, Int32)] = []

///|
let libt_syntax_obj : (String) -> @library.Obj = @library.declare_object({
  ..@library.default_object(stage=Synterp, "LIBTEST-SYNTAX"),
  cache_function: s => libt_syntax_loads.push((s, 0)),
  load_function: (i, s) => libt_syntax_loads.push((s, i)),
  subst_function: (_, s) => s,
  classify_function: _ => Substitute,
})

///|
fn libt_param(ty : @kernel.Constr) -> @kernel.ConstantEntry {
  ParameterEntry({
    parameter_entry_secctx: None,
    parameter_entry_type: ty,
    parameter_entry_universes: Monomorphic_entry,
    parameter_entry_inline_code: None,
  })
}

///|
fn libt_axiom(id : String) -> @kernel.Constant raise {
  let c = @library.Global::add_constant(id, libt_param(@kernel.mk_set))
  @library.Lib::add_leaf(libt_name_obj(id, ()))
  c
}

///|
fn libt_locate(s : String) -> @kernel.GlobRef? raise {
  try @library.Nametab::locate(@library.qualid_of_string(s)) catch {
    @library.NotFound => None
    e => raise e
  } noraise {
    gr => Some(gr)
  }
}

///|
fn libt_module_located(s : String) -> Bool raise {
  try @library.Nametab::locate_module(@library.qualid_of_string(s)) catch {
    @library.NotFound => false
    e => raise e
  } noraise {
    _ => true
  }
}

///|
fn libt_err(f : () -> Unit raise) -> String {
  try f() catch {
    e => @lib.string_of_ppcmds(@lib.CErrors::print(e))
  } noraise {
    _ => "no error"
  }
}

///|
/// Compile [Lt.A] to "/lib/A.vo".
fn libt_compile_a(extra? : String) -> Unit raise {
  let dp = libt_fresh("Lt.A")
  let ax = libt_axiom("ax")
  if extra is Some(x) {
    ignore(libt_axiom(x))
  }
  // Lemma th : Set. Proof. exact ax. Qed.
  let th = @library.Global::add_constant(
    "th",
    OpaqueEntry({
      opaque_entry_body: (),
      opaque_entry_secctx: @sorted_set.SortedSet::empty(),
      opaque_entry_type: @kernel.mk_set,
      opaque_entry_universes: Monomorphic_entry,
    }),
  )
  @library.Lib::add_leaf(libt_name_obj("th", ()))
  // [Declare.declare_opaque]: the proof is checked, filled in the kernel
  // and recorded in the opaque table of Opaques
  let h = @kernel.opaque_handle_of_constant(th, @library.Global::safe_env()).unwrap()
  @vernac.declare_defined_opaque(
    h,
    @vernac.Future::from_val(
      (
        (@kernel.mk_const(ax), @kernel.empty_context_set),
        @kernel.empty_private_constants(),
      ),
    ),
  )
  // Module M. Axiom x : Set. End M.
  let empty : @vernac.ModuleParams = @list.List([])
  ignore(
    @vernac.DeclaremodsSynterp::start_module(
      None,
      "M",
      empty,
      Check(@list.List([])),
    ),
  )
  ignore(
    @vernac.DeclaremodsInterp::start_module(
      None,
      "M",
      @list.List([]),
      Check(@list.List([])),
    ),
  )
  ignore(libt_axiom("x"))
  ignore(@vernac.DeclaremodsSynterp::end_module())
  ignore(@vernac.DeclaremodsInterp::end_module())
  @library.Lib::add_leaf(libt_syntax_obj("A-syntax"))
  @vernac.Library::save_library_to(
    ProofsTodoNone,
    output_native_objects=false,
    dp,
    "/lib/A.vo",
  )
}

///|
test "library: compile a library and Require it from another unit" {
  libt_compile_a()
  assert_true(libt_mem.mem("/lib/A.vo"))
  // Library Lt.B
  let b = libt_fresh("Lt.B")
  assert_false(@vernac.Library::library_is_loaded(libt_dp("Lt.A")))
  assert_eq(libt_locate("Lt.A.ax"), None)
  libt_syntax_loads.clear()
  libt_require(["Lt.A"])
  // the synterp objects of A are loaded (at depth 2, inside the library)
  assert_eq(libt_syntax_loads, [("A-syntax", 2)])
  assert_true(@vernac.Library::library_is_loaded(libt_dp("Lt.A")))
  assert_eq(
    @vernac.Library::loaded_libraries().map(d => d.to_string()).to_array(),
    ["Lt.A"],
  )
  // the kernel knows the constants of A
  let a_mp : @kernel.ModPath = MPfile(libt_dp("Lt.A"))
  let ax : @kernel.Constant = @kernel.KerPair::make2(a_mp, "ax")
  assert_true(@library.Global::env().lookup_constant_opt(ax) is Some(_))
  // names: required but not imported
  assert_eq(libt_locate("A.ax"), Some(ConstRef(ax)))
  assert_eq(libt_locate("Lt.A.ax"), Some(ConstRef(ax)))
  assert_eq(libt_locate("ax"), None)
  assert_true(libt_module_located("A.M"))
  assert_false(libt_module_located("M"))
  assert_eq(
    libt_locate("A.M.x"),
    Some(ConstRef(@kernel.KerPair::make2(MPdot(a_mp, "M"), "x"))),
  )
  // Import Lt.A
  @vernac.DeclaremodsSynterp::import_module(
    @library.unfiltered,
    export_flag=Import,
    a_mp,
  )
  @vernac.DeclaremodsInterp::import_module(
    @library.unfiltered,
    export_flag=Import,
    a_mp,
  )
  assert_eq(libt_locate("ax"), Some(ConstRef(ax)))
  assert_true(libt_module_located("M"))
  assert_eq(
    libt_locate("M.x"),
    Some(ConstRef(@kernel.KerPair::make2(MPdot(a_mp, "M"), "x"))),
  )
  // the opaque proof of th is accessible, and was checked
  let th : @kernel.Constant = @kernel.KerPair::make2(a_mp, "th")
  let access = @vernac.Library::indirect_accessor()
  match @library.Global::lookup_constant(th).const_body {
    OpaqueDef(o) => {
      match (access.access_proof)(o) {
        Some((c, PrivateMonomorphic(_))) => assert_eq(c, @kernel.mk_const(ax))
        _ => fail("th: unexpected opaque proof")
      }
      assert_false((access.access_unchecked)(o))
    }
    _ => fail("th should be opaque")
  }
  // Requiring it again does nothing
  libt_syntax_loads.clear()
  libt_require(["Lt.A"])
  assert_eq(libt_syntax_loads, [])
  // B: one more axiom, then save; B depends on A
  ignore(libt_axiom("bx"))
  @vernac.Library::save_library_to(
    ProofsTodoNone,
    output_native_objects=false,
    b,
    "/lib/B.vo",
  )
  // Library Lt.C requires B, hence A (not as a root)
  ignore(libt_fresh("Lt.C"))
  libt_require(["Lt.B"])
  assert_eq(
    @vernac.Library::loaded_libraries().map(d => d.to_string()).to_array(),
    ["Lt.A", "Lt.B"],
  )
  assert_eq(
    libt_locate("B.bx"),
    Some(ConstRef(@kernel.KerPair::make2(MPfile(libt_dp("Lt.B")), "bx"))),
  )
  assert_eq(libt_locate("A.ax"), Some(ConstRef(ax)))
}

///|
test "library: errors when requiring" {
  libt_compile_a()
  // unknown library
  ignore(libt_fresh("Lt.D"))
  let msg = libt_err(() => libt_require(["Lt.Nope"]))
  assert_true(msg.contains("Lt.Nope"))
  // a file holding another library
  let vo = libt_mem.find("/lib/A.vo").unwrap()
  (libt_mem.store().save)("/lib/Wrong.vo", vo)
  libt_lib_files.push("Wrong.vo")
  assert_eq(
    libt_err(() => libt_require(["Lt.Wrong"])),
    "The file /lib/Wrong.vo contains library Lt.A and not library Lt.Wrong.",
  )
  // B compiled against A; A recompiled: inconsistent assumptions
  ignore(libt_fresh("Lt.B"))
  libt_require(["Lt.A"])
  @vernac.Library::save_library_to(
    ProofsTodoNone,
    output_native_objects=false,
    libt_dp("Lt.B"),
    "/lib/B.vo",
  )
  // recompiling A unchanged gives the same digest (the digest is the MD5
  // of the library segment)
  libt_compile_a()
  ignore(libt_fresh("Lt.E"))
  libt_require(["Lt.B"])
  libt_compile_a(extra="ax2")
  ignore(libt_fresh("Lt.E"))
  assert_eq(
    libt_err(() => libt_require(["Lt.B"])),
    "Compiled library Lt.B (in file /lib/B.vo) makes inconsistent assumptions over library Lt.A",
  )
  // a missing file in the store
  ignore(libt_fresh("Lt.F"))
  let (res, prov) = @vernac.Library::intern_from_file("/lib/Missing.vo")
  assert_eq(prov, ("file", "/lib/Missing.vo"))
  // the [Sys_error] of [open_in] is a corrupted file, as in ObjFile.open_in
  match res {
    Err(e) =>
      inspect(
        @lib.string_of_ppcmds(@lib.CErrors::print(e)),
        content="/lib/Missing.vo: /lib/Missing.vo: No such file or directory. Try to rebuild it.",
      )
    Ok(_) => fail("Missing.vo should not load")
  }
}

///|
test "library: a corrupted table of opaque proofs" {
  libt_compile_a()
  let vo = libt_mem.find("/lib/A.vo").unwrap()
  // the "opaques" segment replaced by data that does not decode, with a
  // valid digest
  let ch = @lib.ObjFile::open_in(file="/lib/A.vo", vo)
  let out = @lib.ObjFile::open_out()
  for seg in ch.segments() {
    let data = if seg.0 == "opaques" {
      b"\x00\x00\x7f"
    } else {
      ch.get_segment(seg.0).0
    }
    ignore(out.marshal_out_segment(seg.0, data))
  }
  libt_mem.set("/lib/A.vo", out.contents())
  defer libt_mem.set("/lib/A.vo", vo)
  ignore(libt_fresh("Lt.H"))
  // the table is read on first use: Require succeeds
  libt_require(["Lt.A"])
  let th : @kernel.Constant = @kernel.KerPair::make2(
    MPfile(libt_dp("Lt.A")),
    "th",
  )
  let access = @vernac.Library::indirect_accessor()
  guard @library.Global::lookup_constant(th).const_body is OpaqueDef(o) else {
    fail("th should be opaque")
  }
  let expected =
    #|The file /lib/A.vo (bound to Lt.A) is corrupted,
    #|cannot load some opaque proofs in it.
  inspect(
    libt_err(() => ignore((access.access_proof)(o))) == expected + "\n",
    content="true",
  )
  inspect(
    libt_err(() => ignore((access.access_unchecked)(o))) == expected + "\n",
    content="true",
  )
}

///|
test "library: corrupted files" {
  libt_compile_a()
  let vo = libt_mem.find("/lib/A.vo").unwrap()
  ignore(libt_fresh("Lt.G"))
  // bad magic number
  let bad = vo.to_array()
  bad[0] = b'X'
  libt_mem.set("/lib/A.vo", Bytes::from_array(bad))
  inspect(
    libt_err(() => libt_require(["Lt.A"])),
    content=(
      #|Error when parsing .vo (from file /lib/A.vo) for library Lt.A: File /lib/A.vo
      #|has bad magic number 1483698465 (expected 1131376929). It is corrupted or was
      #|compiled with another version of Rocq.
    ),
  )
  // bad version number
  let bad = vo.to_array()
  bad[7] = b'\xff'
  libt_mem.set("/lib/A.vo", Bytes::from_array(bad))
  inspect(
    libt_err(() => libt_require(["Lt.A"])),
    content=(
      #|Error when parsing .vo (from file /lib/A.vo) for library Lt.A: File /lib/A.vo
      #|has bad version number 1296171263 (expected 1296171014). It is corrupted or
      #|was compiled with another version of Rocq.
    ),
  )
  // a corrupted segment
  let bad = vo.to_array()
  bad[40] = bad[40] ^ b'\x55'
  libt_mem.set("/lib/A.vo", Bytes::from_array(bad))
  let msg = libt_err(() => libt_require(["Lt.A"]))
  assert_true(msg.contains("/lib/A.vo: the digest of segment"))
  assert_true(msg.has_suffix("Try to rebuild it."))
  // a truncated file
  libt_mem.set("/lib/A.vo", vo[0:10].to_owned())
  assert_true(
    libt_err(() => libt_require(["Lt.A"])).contains("premature end of file"),
  )
  libt_mem.set("/lib/A.vo", vo)
  libt_require(["Lt.A"])
  assert_true(@vernac.Library::library_is_loaded(libt_dp("Lt.A")))
}
