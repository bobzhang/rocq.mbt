// Tests of the compile path on real files (in a fresh directory under
// $TMPDIR): the in-process compilation of dependencies (compile_dependency)
// must leave the outer compilation exactly as if the dependency had been
// loaded from a .vo (here: from the library cache, as after a separate
// compilation), and the dependency writes no file; the .vo files written
// by a compilation are loaded by the next ones (a fresh process: the
// library cache is cleared), and corrupted or inconsistent .vo files are
// reported as upstream.

///|
let tc_hooks_installed : Ref[Bool] = Ref(false)

///|
/// Remove [path] recursively, if it exists.
fn tc_rm_rf(path : String) -> Unit {
  if !@fs.path_exists(path) {
    return
  }
  let is_dir = @fs.is_dir(path) catch { _ => false }
  if is_dir {
    let entries = @fs.read_dir(path) catch { _ => [][:] }
    for e in entries {
      tc_rm_rf(path + "/" + e)
    }
    @fs.remove_dir(path) catch {
      _ => ()
    }
  } else {
    @fs.remove_file(path) catch {
      _ => ()
    }
  }
}

///|
/// A fresh empty directory (its real path: [getcwd] after [Cd] returns
/// real paths).
fn tc_tmpdir(name : String) -> String raise {
  let base = match @env.get_env_var("TMPDIR") {
    Some(d) if d != "" => d
    _ => "/tmp"
  }
  let d = os_normalize_path(base + "/rocq_toplevel_test_" + name)
  tc_rm_rf(d)
  @fs.create_dir(d)
  let cwd = os_getcwd()
  os_chdir(d)
  let real = os_getcwd()
  os_chdir(cwd)
  real
}

///|
fn tc_write(path : String, contents : String) -> Unit raise {
  @fs.write_string_to_file(path, contents)
}

///|
fn tc_read(path : String) -> String {
  @fs.read_file_to_string(path) catch {
    _ => "<no file " + path + ">"
  }
}

///|
/// [s] with every occurrence of [dir] replaced by "<dir>".
fn tc_hide(s : String, dir : String) -> String {
  s.replace_all(old=dir, new="<dir>")
}

///|
/// The lines of an .aux file, without the compilation time (which
/// varies).
fn tc_aux(path : String) -> String {
  tc_read(path)
  .split("\n")
  .filter(l => !l.contains("vo_compile_time"))
  .map(l => l.to_owned())
  .collect()
  .join("\n")
}

///|
/// Run [rocq compile ARGS] in this process, as a fresh process would (the
/// library cache is kept unless [clear_cache]); returns what was printed
/// (with the error that stopped the compilation, if any). The state of the
/// test process is restored afterwards.
fn tc_compile(
  args : Array[String],
  clear_cache~ : Bool = false,
) -> String raise {
  if !tc_hooks_installed.val {
    install_os_hooks()
    tc_hooks_installed.val = true
  }
  if clear_cache {
    os_vo_cache.clear()
  }
  let gram = @parsing.Procq::freeze()
  defer (@parsing.Procq::unfreeze(gram) catch { _ => () })
  let st0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(st0) catch { _ => () })
  let quiet0 = @lib.quiet.val
  let univ0 = @engine.univ_id_counter_get()
  let uid0 = @interp.var_uid_counter_get()
  let mbid0 = @kernel.MBId::gen_counter_get()
  let vos0 = @vernac.load_vos_libraries.val
  let info0 = @library.Lib::get_library_info()
  defer {
    @library.Lib::set_library_info(info0)
    @lib.quiet.val = quiet0
    @engine.univ_id_counter_set(univ0)
    @interp.var_uid_counter_set(uid0)
    @kernel.MBId::gen_counter_set(mbid0)
    @vernac.load_vos_libraries.val = vos0
  }
  if !cl_process_initialized.val {
    @stm.Stm::init_process(@stm.stm_default_opts(spawn_args=@list.List([])))
    cl_process_initialized.val = true
  }
  let stm0 = @stm.Stm::save_globals()
  defer @stm.Stm::restore_globals(stm0)
  // a fresh process: the global counters start from 0
  @engine.univ_id_counter_set(0)
  @interp.var_uid_counter_set(0)
  @kernel.MBId::gen_counter_set(0)
  @library.Lib::set_library_info(@lib.UserWarn::empty())
  @vernac.load_vos_libraries.val = false
  let (opts, extras) = @sysinit.parse_args(
    init=@sysinit.coqargs_default,
    @list.List(args),
  )
  let (((copts, _), stm_opts), _) = (custom_coqc.parse_extra)(opts, extras)
  // [Stm.init_process stm_opts]
  @stm.Stm::set_nested_options(stm_opts)
  @library.Lib::init()
  @vernac.OpaquesSummary::init()
  @sysinit.init_document(opts)
  @stm.Stm::init_core()
  @lib.quiet.val = true
  // a marker below the globalization output of the compilation, which is
  // never popped (it is flushed at exit)
  @interp.push_output(NoGlob)
  defer {
    while @interp.dump() {
      @interp.pop_output()
    }
    @interp.pop_output()
  }
  cl_capture(() => {
    let fid = @lib.Feedback::add_feeder(coqloop_feed)
    defer @lib.Feedback::del_feeder(fid)
    @vernac.in_phase(
      phase=CompilationPhase,
      _ => {
        compile_file(opts, stm_opts, copts, @sysinit.injection_commands(opts))
      },
      (),
    ) catch {
      e => @vernac.print_err_exn(e)
    }
  })
}

///|
/// The "summary" segment of a .vo file.
fn tc_summary(f : String) -> @vernac.LibrarySummaryDisk raise {
  let ch = @lib.ObjFile::open_in(file=f, @fs.read_file_to_bytes(f))
  @clib.vo_of_bytes(ch.get_segment("summary").0)
}

///|
test "compile_dependency: the outer compilation is as with a compiled dependency" {
  let dir = tc_tmpdir("dep")
  defer tc_rm_rf(dir)
  @fs.create_dir(dir + "/sub")
  // A changes the current directory, sets an option, records aux entries
  // (Proof, context_used), creates universes and binders, and is
  // deprecated (a warning at the end of the Require of B)
  tc_write(
    dir + "/A.v",
    (
      #|Attributes deprecated(since="1.0", note="Use B.").
      #|
    ) +
    "Cd \"" +
    dir +
    "/sub\".\n" +
    (
      #|Set Implicit Arguments.
      #|Inductive True : Prop := I : True.
      #|Lemma la : True. Proof. Abort.
      #|Section S. Variable v : Prop. Lemma lv : forall _ : v, v. Proof (fun h => h). End S.
      #|Definition ta := Type.
      #|Check (fun z : Prop => z).
      #|
    ),
  )
  tc_write(
    dir + "/B.v",
    (
      #|Attributes deprecated(since="2.0", note="Do not use B.").
      #|Require Lib.A.
      #|Pwd.
      #|Lemma lb : Lib.A.True. Proof. Abort.
      #|Section S. Variable w : Prop. Lemma lw : forall _ : w, w. Proof (fun h => h). End S.
      #|Definition tb := Type.
      #|Check tb.
      #|Check (fun y : Prop => y).
      #|Definition id (A : Type) (a : A) := a.
      #|Fail Check (id Lib.A.I).
      #|
    ),
  )
  // ([Fail] prints nothing in quiet mode: the command fails since the
  // implicit arguments of A do not apply to B)
  // B is compiled from its directory, which A does not change
  let cwd = os_getcwd()
  os_chdir(dir)
  defer (os_chdir(cwd) catch { _ => () })
  let cwd0 = os_getcwd()
  let args = ["-noinit", "-R", dir, "Lib", dir + "/B.v"]
  // 1. A is compiled on demand
  let out1 = tc_compile(args, clear_cache=true)
  assert_eq(os_getcwd(), cwd0)
  let aux1 = tc_aux(dir + "/.B.aux")
  let glob1 = tc_read(dir + "/B.glob")
  // the dependency writes no file
  assert_false(@fs.path_exists(dir + "/A.vo"))
  assert_false(@fs.path_exists(dir + "/A.glob"))
  assert_false(@fs.path_exists(dir + "/.A.aux"))
  assert_false(@fs.path_exists(dir + "/sub/A.glob"))
  assert_true(@fs.path_exists(dir + "/B.vo"))
  // B's attributes are B's own
  let info = tc_summary(dir + "/B.vo").md_info
  assert_true(info.depr is Some({ since: Some("2.0"), .. }))
  // 2. A is already compiled (in the cache)
  let out2 = tc_compile(args)
  assert_eq(os_getcwd(), cwd0)
  let aux2 = tc_aux(dir + "/.B.aux")
  let glob2 = tc_read(dir + "/B.glob")
  assert_eq(aux1, aux2)
  assert_eq(glob1, glob2)
  inspect(
    tc_hide(out1, dir),
    content=(
      #|File "<dir>/A.v", line 2, characters 0-89:
      #|Warning: Command "Cd" is deprecated. Use command-line "-output-directory dir"
      #|instead, or, alternatively, for extraction, "Set Extraction Output
      #|Directory". [change-dir-deprecated,deprecated-since-8.20,deprecated,default]
      #|File "<dir>/A.v", line 6, characters 58-77:
      #|Warning: "Proof term." is deprecated. Use "Proof. exact term. Qed." instead.
      #|[deprecated-exact-proof,deprecated-since-9.2,deprecated,default]
      #|fun z : Prop => z
      #|     : forall _ : Prop, Prop
      #|File "<dir>/B.v", line 2, characters 0-14:
      #|Warning: Library File Lib.A is deprecated since 1.0. Use B.
      #|[deprecated-library-file-since-1.0,deprecated-since-1.0,deprecated-library-file,deprecated,default]
      #|<dir>
      #|File "<dir>/B.v", line 5, characters 58-77:
      #|Warning: "Proof term." is deprecated. Use "Proof. exact term. Qed." instead.
      #|[deprecated-exact-proof,deprecated-since-9.2,deprecated,default]
      #|tb
      #|     : Type
      #|fun y : Prop => y
      #|     : forall _ : Prop, Prop
      #|
    ),
  )
  inspect(
    tc_hide(out2, dir),
    content=(
      #|File "<dir>/B.v", line 2, characters 0-14:
      #|Warning: Library File Lib.A is deprecated since 1.0. Use B.
      #|[deprecated-library-file-since-1.0,deprecated-since-1.0,deprecated-library-file,deprecated,default]
      #|<dir>
      #|File "<dir>/B.v", line 5, characters 58-77:
      #|Warning: "Proof term." is deprecated. Use "Proof. exact term. Qed." instead.
      #|[deprecated-exact-proof,deprecated-since-9.2,deprecated,default]
      #|tb
      #|     : Type
      #|fun y : Prop => y
      #|     : forall _ : Prop, Prop
      #|
    ),
  )
  inspect(
    tc_hide(aux2, dir),
    content=(
      #|COQAUX1 aecd30b3540fb7740d82ca18c364ad69 <dir>/B.v
      #|0 0 VernacProof "tac:no using:no"
      #|0 0 context_used ""
      #|
    ),
  )
  inspect(
    tc_hide(glob2, dir),
    content=(
      #|DIGEST aecd30b3540fb7740d82ca18c364ad69
      #|FLib.B
      #|R66:70 Lib.A <> <> lib
      #|prf 84:85 <> lb
      #|R89:98 Lib.A <> True ind
      #|sec 123:123 <> S
      #|var 135:135 S w
      #|prf 151:152 <> lw
      #|R167:167 Lib.B <> S.w var
      #|R170:170 Lib.B <> S.w var
      #|binder 184:184 <> h:3
      #|R189:189 Lib.B <> h:3 var
      #|R197:197 Lib.B S <> sec
      #|def 211:212 <> tb
      #|R229:230 Lib.B <> tb def
      #|binder 244:244 <> y:4
      #|R256:256 Lib.B <> y:4 var
      #|def 271:272 <> id
      #|binder 275:275 <> A:5
      #|R290:290 Lib.B <> A:5 var
      #|binder 286:286 <> a:6
      #|R296:296 Lib.B <> a:6 var
      #|R311:312 Lib.B <> id def
      #|R314:320 Lib.A <> I constr
      #|
    ),
  )
}

///|
test "compile_dependency: -w after a -require of a library compiled on demand" {
  // [Coqinit.start_library] silences unknown warnings while handling the
  // injections: the compilation of the required library must not end that
  let dir = tc_tmpdir("warn")
  defer tc_rm_rf(dir)
  tc_write(dir + "/A.v", "Definition a := Prop.\n")
  tc_write(dir + "/C.v", "Check Lib.A.a.\n")
  let out = tc_compile(
    [
      "-noinit",
      "-R",
      dir,
      "Lib",
      "-ri",
      "Lib.A",
      "-w",
      "+nonexistent-warning",
      dir + "/C.v",
    ],
    clear_cache=true,
  )
  inspect(
    tc_hide(out, dir),
    content=(
      #|a
      #|     : Type
      #|
    ),
  )
}

///|
test "compile_dependency: -vos and -vok load the .vos files of -vos" {
  let dir = tc_tmpdir("vos")
  defer tc_rm_rf(dir)
  tc_write(
    dir + "/A.v",
    (
      #|Inductive True : Prop := I : True.
      #|Lemma a : True. Proof I.
      #|
    ),
  )
  tc_write(dir + "/B.v", "Require Lib.A.\nCheck Lib.A.a.\n")
  let common = ["-noinit", "-w", "-deprecated-exact-proof", "-R", dir, "Lib"]
  let out = tc_compile([..common, "-vos", dir + "/A.v"], clear_cache=true)
  inspect(out, content="")
  // a compiled library, which Loadpath selects instead of A.vo
  assert_true(tc_summary(dir + "/A.vos").md_name.to_string() == "Lib.A")
  assert_false(@fs.path_exists(dir + "/A.vo"))
  // A.vos is loaded from the file
  let out = tc_compile([..common, "-vos", dir + "/B.v"], clear_cache=true)
  inspect(
    out,
    content=(
      #|A.a
      #|     : A.True
      #|
    ),
  )
  assert_true(@fs.path_exists(dir + "/B.vos"))
  assert_false(os_library_cached(dir + "/A.vos"))
  assert_false(os_library_cached(dir + "/A.vo"))
  let out = tc_compile([..common, "-vok", dir + "/B.v"], clear_cache=true)
  inspect(
    out,
    content=(
      #|A.a
      #|     : A.True
      #|
    ),
  )
  assert_false(os_library_cached(dir + "/A.vos"))
  // without -vos, A.vo is compiled on demand (it does not exist)
  let out = tc_compile([..common, dir + "/B.v"], clear_cache=true)
  inspect(
    out,
    content=(
      #|A.a
      #|     : A.True
      #|
    ),
  )
  assert_true(os_library_cached(dir + "/A.vo"))
  assert_false(os_library_cached(dir + "/A.vos"))
}

///|
test "compile: a cycle through the file compiled at top level, named without .v" {
  let dir = tc_tmpdir("cycle")
  defer tc_rm_rf(dir)
  tc_write(dir + "/A.v", "Require Lib.A.\n")
  let out = tc_compile(
    ["-noinit", "-R", dir, "Lib", dir + "/A"],
    clear_cache=true,
  )
  inspect(
    tc_hide(out, dir),
    content=(
      #|Warning:
      #|File "<dir>/A"
      #|has been implicitly expanded to
      #|"<dir>/A.v"
      #|[file-no-extension,filesystem,default]
      #|File "<dir>/A.v", line 1, characters 0-14:
      #|Error:
      #|Error when parsing .vo (from file <dir>/A.vo) for library Lib.A: Cyclic dependency: <dir>/A.v -> <dir>/A.v
      #|
      #|
    ),
  )
}

///|
test "compile: a .glob file that cannot be opened is a system error" {
  let dir = tc_tmpdir("glob")
  defer tc_rm_rf(dir)
  tc_write(dir + "/C.v", "Definition c := Prop.\n")
  let out = tc_compile(
    [
      "-noinit",
      "-R",
      dir,
      "Lib",
      "-dump-glob",
      dir + "/nodir/x.glob",
      dir + "/C.v",
    ],
    clear_cache=true,
  )
  inspect(
    tc_hide(out, dir),
    content=(
      #|Error:
      #|System error: "<dir>/nodir/x.glob: No such file or directory"
      #|
      #|
    ),
  )
  let out = tc_compile(
    ["-noinit", "-R", dir, "Lib", "-o", dir + "/nodir/C.vo", dir + "/C.v"],
    clear_cache=true,
  )
  inspect(
    tc_hide(out, dir),
    content=(
      #|Error:
      #|System error: "<dir>/nodir/C.glob: No such file or directory"
      #|
      #|
    ),
  )
}

///|
test "os_is_directory: a virtual .vo file is a regular file" {
  let dir = tc_tmpdir("isdir")
  defer tc_rm_rf(dir)
  tc_write(dir + "/X.v", "")
  assert_false(os_is_directory(dir + "/X.vo"))
  assert_true(os_is_directory(dir))
  assert_false(os_is_directory(dir + "/X.v"))
  let r = try {
    ignore(os_is_directory(dir + "/Y.vo"))
    "no error"
  } catch {
    @vernac.SysError(msg) => tc_hide(msg, dir)
  }
  inspect(
    r,
    content=(
      #|<dir>/Y.vo: No such file or directory
    ),
  )
}

///|
test "compile: .vo files are loaded by later compilations" {
  let dir = tc_tmpdir("vofiles")
  defer tc_rm_rf(dir)
  tc_write(
    dir + "/A.v",
    (
      #|Inductive nat : Set := O : nat | S : forall _ : nat, nat.
      #|Fixpoint plus (n m : nat) : nat := match n with O => m | S p => S (plus p m) end.
      #|Inductive eq (A : Type) (x : A) : forall _ : A, Prop := eq_refl : eq A x x.
      #|Lemma plus_O : forall n, eq nat (plus O n) n. Proof (fun n => eq_refl nat n).
      #|Module M. Definition two := S (S O). End M.
      #|Notation "x + y" := (plus x y) (at level 50, left associativity).
      #|
    ),
  )
  tc_write(
    dir + "/B.v",
    (
      #|Require Import Lib.A.
      #|Definition four := M.two + M.two.
      #|Eval compute in four.
      #|Check plus_O.
      #|
    ),
  )
  tc_write(dir + "/C.v", "Require Lib.A Lib.B.\nCheck Lib.B.four.\n")
  let common = ["-noinit", "-w", "-deprecated-exact-proof", "-R", dir, "Lib"]
  inspect(tc_compile([..common, dir + "/A.v"], clear_cache=true), content="")
  assert_true(@fs.path_exists(dir + "/A.vo"))
  let a_digest = os_digest_file(dir + "/A.vo")
  // B in a fresh process: A is loaded from A.vo, not compiled
  let out = tc_compile([..common, dir + "/B.v"], clear_cache=true)
  assert_false(os_library_cached(dir + "/A.vo"))
  inspect(
    out,
    content=(
      #|     = S (S (S (S O)))
      #|     : nat
      #|plus_O
      #|     : forall n : nat, eq nat (O + n) n
      #|
    ),
  )
  // B records the digest of A's library segment
  let deps = tc_summary(dir + "/B.vo").md_deps
  assert_eq(deps.length(), 1)
  assert_eq(deps[0].0.to_string(), "Lib.A")
  // recompiling A unchanged gives the same file
  inspect(tc_compile([..common, dir + "/A.v"], clear_cache=true), content="")
  assert_eq(os_digest_file(dir + "/A.vo"), a_digest)
  inspect(
    tc_compile([..common, dir + "/C.v"], clear_cache=true),
    content=(
      #|B.four
      #|     : A.nat
      #|
    ),
  )
  // A changed and recompiled: B.vo makes inconsistent assumptions
  tc_write(dir + "/A.v", tc_read(dir + "/A.v") + "Definition extra := O.\n")
  inspect(tc_compile([..common, dir + "/A.v"], clear_cache=true), content="")
  inspect(
    tc_hide(tc_compile([..common, dir + "/C.v"], clear_cache=true), dir),
    content=(
      #|File "<dir>/C.v", line 1, characters 0-20:
      #|Error:
      #|Compiled library Lib.B (in file <dir>/B.vo) makes inconsistent assumptions over library Lib.A
      #|
      #|
    ),
  )
  // a corrupted A.vo: bad magic number
  @fs.write_string_to_file(dir + "/A.vo", "This is not a compiled library.")
  inspect(
    tc_hide(tc_compile([..common, dir + "/B.v"], clear_cache=true), dir),
    content=(
      #|File "<dir>/B.v", line 1, characters 0-21:
      #|Error:
      #|Error when parsing .vo (from file <dir>/A.vo) for library Lib.A: File <dir>/A.vo
      #|has bad magic number 1416128883 (expected 1131376929). It is corrupted or was
      #|compiled with another version of Rocq.
      #|
      #|
    ),
  )
}
