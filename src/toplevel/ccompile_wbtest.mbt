// Tests of the compile path on real files (in a fresh directory under
// $TMPDIR): each test compiles files in this process as separate
// [rocq compile] processes would; the .vo files written by a compilation
// are loaded by the next ones, a library whose .vo file does not exist is
// not found (as upstream: dependencies are compiled first), and corrupted
// or inconsistent .vo files are reported as upstream.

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
  let d = base + "/rocq_toplevel_test_" + name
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
/// Run [rocq compile ARGS] in this process, as a fresh process would;
/// returns what was printed (with the error that stopped the compilation,
/// if any). The state of the test process (and its current directory) is
/// restored afterwards.
fn tc_compile(args : Array[String]) -> String raise {
  if !tc_hooks_installed.val {
    install_os_hooks()
    tc_hooks_installed.val = true
  }
  let cwd = os_getcwd()
  defer (os_chdir(cwd) catch { _ => () })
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
test "compile: a library whose .vo file does not exist is not found" {
  let dir = tc_tmpdir("dep")
  defer tc_rm_rf(dir)
  // A is deprecated (a warning at the end of the Require of B)
  tc_write(
    dir + "/A.v",
    (
      #|Attributes deprecated(since="1.0", note="Use B.").
      #|Set Implicit Arguments.
      #|Inductive True : Prop := I : True.
      #|Definition ta := Type.
      #|
    ),
  )
  tc_write(
    dir + "/B.v",
    (
      #|Attributes deprecated(since="2.0", note="Do not use B.").
      #|Require Lib.A.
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
  let cwd = os_getcwd()
  os_chdir(dir)
  defer (os_chdir(cwd) catch { _ => () })
  let args = ["-noinit", "-R", dir, "Lib", dir + "/B.v"]
  // 1. A is not compiled: B fails, as upstream
  inspect(
    tc_hide(tc_compile(args), dir),
    content=(
      #|File "<dir>/B.v", line 2, characters 8-13:
      #|Error: Unable to locate library Lib.A (while searching for a .vos file).
      #|
      #|
    ),
  )
  assert_false(@fs.path_exists(dir + "/A.vo"))
  assert_false(@fs.path_exists(dir + "/B.vo"))
  // the -require injections are libraries too
  inspect(
    tc_hide(
      tc_compile(["-noinit", "-R", dir, "Lib", "-ri", "Lib.A", dir + "/B.v"]),
      dir,
    ),
    content=(
      #|Error: Unable to locate library Lib.A (while searching for a .vos file).
      #|
      #|
    ),
  )
  // 2. A is compiled first
  inspect(tc_compile(["-noinit", "-R", dir, "Lib", dir + "/A.v"]), content="")
  let out = tc_compile(args)
  // B's attributes are B's own
  let info = tc_summary(dir + "/B.vo").md_info
  assert_true(info.depr is Some({ since: Some("2.0"), .. }))
  inspect(
    tc_hide(out, dir),
    content=(
      #|File "<dir>/B.v", line 2, characters 0-14:
      #|Warning: Library File Lib.A is deprecated since 1.0. Use B.
      #|[deprecated-library-file-since-1.0,deprecated-since-1.0,deprecated-library-file,deprecated,default]
      #|File "<dir>/B.v", line 4, characters 58-77:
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
    tc_hide(tc_aux(dir + "/.B.aux"), dir),
    content=(
      #|COQAUX1 4d884269892cc214fd16fcb5481f3c00 <dir>/B.v
      #|0 0 VernacProof "tac:no using:no"
      #|0 0 context_used ""
      #|
    ),
  )
  // -w after a -ri of a compiled library: [Coqinit.start_library] silences
  // unknown warnings only while it handles the injections
  tc_write(dir + "/C.v", "Check Lib.A.ta.\n")
  inspect(
    tc_hide(
      tc_compile(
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
      ),
      dir,
    ),
    content=(
      #|While loading initial state:
      #|Warning: Library File Lib.A is deprecated since 1.0. Use B.
      #|[deprecated-library-file-since-1.0,deprecated-since-1.0,deprecated-library-file,deprecated,default]
      #|ta
      #|     : Type
      #|
    ),
  )
}

///|
test "compile: -vos and -vok load the .vos files of -vos" {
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
  let out = tc_compile([..common, "-vos", dir + "/A.v"])
  inspect(out, content="")
  // a compiled library, which Loadpath selects instead of A.vo
  assert_true(tc_summary(dir + "/A.vos").md_name.to_string() == "Lib.A")
  assert_false(@fs.path_exists(dir + "/A.vo"))
  // A.vos is loaded from the file
  let out = tc_compile([..common, "-vos", dir + "/B.v"])
  inspect(
    out,
    content=(
      #|A.a
      #|     : A.True
      #|
    ),
  )
  assert_true(@fs.path_exists(dir + "/B.vos"))
  let out = tc_compile([..common, "-vok", dir + "/B.v"])
  inspect(
    out,
    content=(
      #|A.a
      #|     : A.True
      #|
    ),
  )
  // without -vos, A.vo is required: it does not exist
  inspect(
    tc_hide(tc_compile([..common, dir + "/B.v"]), dir),
    content=(
      #|File "<dir>/B.v", line 1, characters 8-13:
      #|Error: Unable to locate library Lib.A (while searching for a .vos file).
      #|
      #|
    ),
  )
}

///|
test "compile: a library requiring itself, named without .v" {
  let dir = tc_tmpdir("cycle")
  defer tc_rm_rf(dir)
  tc_write(dir + "/A.v", "Require Lib.A.\n")
  let out = tc_compile(["-noinit", "-R", dir, "Lib", dir + "/A"])
  inspect(
    tc_hide(out, dir),
    content=(
      #|Warning:
      #|File "<dir>/A"
      #|has been implicitly expanded to
      #|"<dir>/A.v"
      #|[file-no-extension,filesystem,default]
      #|File "<dir>/A.v", line 1, characters 8-13:
      #|Error: Unable to locate library Lib.A (while searching for a .vos file).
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
test "os hooks: the files on disk, with OCaml's system errors" {
  let dir = tc_tmpdir("isdir")
  defer tc_rm_rf(dir)
  tc_write(dir + "/X.v", "")
  // no .vo file next to a source
  assert_false(os_file_exists(dir + "/X.vo"))
  assert_false(os_readdir(dir).contains("X.vo"))
  assert_true(os_is_directory(dir))
  assert_false(os_is_directory(dir + "/X.v"))
  let sys_err = (f : () -> Unit raise) => {
    try {
      f()
      "no error"
    } catch {
      @vernac.SysError(msg) => tc_hide(msg, dir)
      e => "unexpected error: " + os_error_message(e)
    }
  }
  inspect(
    sys_err(() => ignore(os_is_directory(dir + "/X.vo"))),
    content="<dir>/X.vo: No such file or directory",
  )
  // not ENOENT
  inspect(
    sys_err(() => ignore(os_is_directory(dir + "/X.v/Y.v"))),
    content="<dir>/X.v/Y.v: Not a directory",
  )
  inspect(
    sys_err(() => ignore(os_read_file(dir + "/X.v/Y.v"))),
    content="<dir>/X.v/Y.v: Not a directory",
  )
  inspect(
    sys_err(() => ignore(os_load_library(dir + "/Y.vo"))),
    content="<dir>/Y.vo: No such file or directory",
  )
  inspect(
    sys_err(() => os_save_library(dir + "/nodir/Y.vo", b"x")),
    content="<dir>/nodir/Y.vo: No such file or directory",
  )
  inspect(
    sys_err(() => ignore(os_open_out(dir + "/nodir/Y.out"))),
    content="<dir>/nodir/Y.out: No such file or directory",
  )
  inspect(
    sys_err(() => ignore(os_readdir(dir + "/nodir"))),
    content="<dir>/nodir: No such file or directory",
  )
  let r = try {
    ignore(os_stat(dir + "/Y.vo"))
    "no error"
  } catch {
    @vernac.UnixError(msg) => tc_hide(msg, dir)
  }
  inspect(r, content="No such file or directory (stat, <dir>/Y.vo)")
  // a failed write leaves no file and nothing that could be loaded
  assert_false(@fs.path_exists(dir + "/nodir/Y.vo"))
  // [open_out_gen] without [Open_trunc] writes from the start of the file
  let ch = os_open_out(dir + "/R.out")
  (ch.output_string)("abcdef")
  (ch.close)()
  let ch = os_open_out(dir + "/R.out", truncate=false)
  (ch.output_string)("XY")
  (ch.close)()
  inspect(tc_read(dir + "/R.out"), content="XYcdef")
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
  inspect(tc_compile([..common, dir + "/A.v"]), content="")
  assert_true(@fs.path_exists(dir + "/A.vo"))
  let a_digest = os_digest_file(dir + "/A.vo")
  // B in a fresh process: A is loaded from A.vo, not compiled
  let out = tc_compile([..common, dir + "/B.v"])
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
  inspect(tc_compile([..common, dir + "/A.v"]), content="")
  assert_eq(os_digest_file(dir + "/A.vo"), a_digest)
  inspect(
    tc_compile([..common, dir + "/C.v"]),
    content=(
      #|B.four
      #|     : A.nat
      #|
    ),
  )
  // A changed and recompiled: B.vo makes inconsistent assumptions
  tc_write(dir + "/A.v", tc_read(dir + "/A.v") + "Definition extra := O.\n")
  inspect(tc_compile([..common, dir + "/A.v"]), content="")
  inspect(
    tc_hide(tc_compile([..common, dir + "/C.v"]), dir),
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
    tc_hide(tc_compile([..common, dir + "/B.v"]), dir),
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

///|
/// test-suite/output/SkipQedTypecheck.v: the opaque proof of a library is
/// found by its handle (library and index, [Opaqueproof.repr]), not by its
/// body: [skipped] and [checked] have the same (hash-consed) body [I] but
/// only [skipped] was not checked by the kernel.
test "compile: Print Assumptions finds the opaque proof by its handle" {
  let dir = tc_tmpdir("skipqed")
  defer tc_rm_rf(dir)
  tc_write(
    dir + "/P.v",
    (
      #|Inductive True : Prop := I : True.
      #|Set Skip Qed Typecheck.
      #|Lemma skipped : True.
      #|Proof I.
      #|
    ),
  )
  tc_write(
    dir + "/Q.v",
    (
      #|Require Lib.P.
      #|Lemma checked : Lib.P.True.
      #|Proof Lib.P.I.
      #|Print Assumptions checked.
      #|Print Assumptions Lib.P.skipped.
      #|
    ),
  )
  let common = ["-noinit", "-w", "-deprecated-exact-proof", "-R", dir, "Lib"]
  inspect(tc_compile([..common, dir + "/P.v"]), content="")
  inspect(
    tc_compile([..common, dir + "/Q.v"]),
    content=(
      #|Closed under the global context
      #|Axioms:
      #|P.skipped has an opaque proof not checked by the kernel.
      #|
    ),
  )
}

///|
/// The .glob file lists the references in the order upstream interns them,
/// with the same binder numbers (found compiling CompCert; the expected file
/// is upstream's): the variables of an "in" clause are bound in [Id.compare]
/// order (Id.Set.fold), and the arguments of a notation [(a b)] are
/// interned before its head (OCaml's right-to-left evaluation).
test "compile: .glob order of notation arguments and match binders" {
  let dir = tc_tmpdir("globorder")
  defer tc_rm_rf(dir)
  tc_write(
    dir + "/G.v",
    (
      #|Inductive nat : Set := O : nat | S : forall _ : nat, nat.
      #|Inductive T : forall (_ : nat) (_ : nat), Set := C : T O O.
      #|Definition f (x : T O O) := match x in T word symbs return T symbs word with C => C end.
      #|Notation "a # b" := (a b) (at level 1, only parsing).
      #|Definition g (rs : forall _ : nat, nat) := rs#O.
      #|
    ),
  )
  inspect(tc_compile(["-noinit", "-R", dir, "Lib", dir + "/G.v"]), content="")
  let glob = tc_read(dir + "/G.glob")
  inspect(
    glob.split("\n").drop(1).map(s => s.to_string()).collect().join("\n"),
    content=(
      #|FLib.G
      #|ind 10:12 <> nat
      #|constr 23:23 <> O
      #|constr 33:33 <> S
      #|R27:29 Lib.G <> nat:1 ind
      #|R48:50 Lib.G <> nat:1 ind
      #|R53:55 Lib.G <> nat:1 ind
      #|scheme 10:12 <> nat_rect
      #|scheme 10:12 <> nat_ind
      #|scheme 10:12 <> nat_rec
      #|scheme 10:12 <> nat_sind
      #|ind 68:68 <> T
      #|constr 107:107 <> C
      #|R84:86 Lib.G <> nat ind
      #|R94:96 Lib.G <> nat ind
      #|R111:111 Lib.G <> T:3 ind
      #|R115:115 Lib.G <> O constr
      #|R113:113 Lib.G <> O constr
      #|scheme 68:68 <> T_rect
      #|scheme 68:68 <> T_ind
      #|scheme 68:68 <> T_rec
      #|scheme 68:68 <> T_sind
      #|def 129:129 <> f
      #|R136:136 Lib.G <> T ind
      #|R138:138 Lib.G <> O constr
      #|R140:140 Lib.G <> O constr
      #|binder 132:132 <> x:5
      #|R152:152 Lib.G <> x:5 var
      #|R157:157 Lib.G <> T ind
      #|R177:177 Lib.G <> T ind
      #|R179:183 Lib.G <> symbs:6 var
      #|R185:188 Lib.G <> word:7 var
      #|R195:195 Lib.G <> C constr
      #|R200:200 Lib.G <> C constr
      #|not 216:216 <> :::x_'#'_x
      #|def 272:272 <> g
      #|R291:293 Lib.G <> nat ind
      #|R296:298 Lib.G <> nat ind
      #|binder 275:276 <> rs:9
      #|R306:306 Lib.G <> :::x_'#'_x not
      #|R307:307 Lib.G <> O constr
      #|R304:305 Lib.G <> rs:9 var
      #|
    ),
  )
}
