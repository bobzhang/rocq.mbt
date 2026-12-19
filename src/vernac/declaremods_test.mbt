// Tests for declaremods.mbt / declaremods_part2.mbt: interactive and
// non-interactive modules, module types, functors, Include and Import, each
// command run as upstream's vernac does, first in the synterp phase
// ([DeclaremodsSynterp]) whose results feed the interp phase
// ([DeclaremodsInterp]).
//
//   Module Type T. Axiom t : Set. End T.
//   Module M. Axiom t : Set. Axiom u : Set. End M.
//   Module N : T := M.
//   Module Type T2 := T.
//   Module F (X : T). Axiom fx : Set. End F.
//   Module G := F M.
//   Module I. Include M. End I.

///|
let dmt_ml_declared : Ref[Bool] = Ref(false)

///|
fn dmt_fresh(name : String) -> @kernel.DirPath raise {
  if !dmt_ml_declared.val {
    dmt_ml_declared.val = true
    @library.Summary::declare_ml_modules_summary({
      stage: Synterp,
      freeze_function: () => [],
      unfreeze_function: _ => (),
      init_function: () => (),
    })
  }
  @library.Lib::init()
  let dp = @kernel.DirPath::make([name])
  @vernac.start_library(dp)
  dp
}

///|
/// A kept object naming a constant in the Nametab.
let dmt_name_obj : (String, Unit) -> @library.Obj = @library.declare_named_object({
    ..@library.default_object("DMODTEST-NAME"),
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
    subst_function: (_, x) => x,
    classify_function: _ => Substitute,
  },
)

///|
fn dmt_axiom(id : String) -> Unit raise {
  ignore(
    @library.Global::add_constant(
      id,
      ParameterEntry({
        parameter_entry_secctx: None,
        parameter_entry_type: @kernel.mk_set,
        parameter_entry_universes: Monomorphic_entry,
        parameter_entry_inline_code: None,
      }),
    ),
  )
  @library.Lib::add_leaf(dmt_name_obj(id, ()))
}

///|
fn dmt_ast(s : String) -> @vernac.ModuleAstInl raise {
  (@lib.CAst::make(CMident(@library.qualid_of_string(s))), DefaultInline)
}

///|
fn dmt_app(f : String, x : String) -> @vernac.ModuleAstInl raise {
  (
    @lib.CAst::make(
      CMapply(
        @lib.CAst::make(CMident(@library.qualid_of_string(f))),
        @library.qualid_of_string(x),
      ),
    ),
    DefaultInline,
  )
}

///|
fn dmt_params(
  l : Array[(String, @vernac.ModuleAstInl)],
) -> @vernac.ModuleParams {
  @list.List(l.map(p => (@list.List([@lib.CAst::make(p.0)]), p.1)))
}

///|
/// [Module id args <: res.] ... [End id.] with [body] in between.
fn dmt_module(
  id : String,
  args : Array[(String, @vernac.ModuleAstInl)],
  body : () -> Unit raise,
) -> @kernel.ModPath raise {
  let (_, argsexpr, res) = @vernac.DeclaremodsSynterp::start_module(
    None,
    id,
    dmt_params(args),
    Check(@list.List([])),
  )
  let mp = @vernac.DeclaremodsInterp::start_module(None, id, argsexpr, res)
  body()
  let mp1 = @vernac.DeclaremodsSynterp::end_module()
  let mp2 = @vernac.DeclaremodsInterp::end_module()
  assert_eq(mp1, mp2)
  assert_eq(mp, mp2)
  mp
}

///|
/// [Module Type id.] ... [End id.]
fn dmt_modtype(id : String, body : () -> Unit raise) -> @kernel.ModPath raise {
  let (_, argsexpr, mtys) = @vernac.DeclaremodsSynterp::start_modtype(
    id,
    @list.List([]),
    @list.List([]),
  )
  ignore(@vernac.DeclaremodsInterp::start_modtype(id, argsexpr, mtys))
  body()
  ignore(@vernac.DeclaremodsSynterp::end_modtype())
  @vernac.DeclaremodsInterp::end_modtype()
}

///|
/// [Module id args res := me.]
fn dmt_declare_module(
  id : String,
  res : @vernac.ModuleSignature[@vernac.ModuleAstInl],
  me : @vernac.ModuleAstInl,
) -> @kernel.ModPath raise {
  let (mp, argsexpr, mexpr, mtys) = @vernac.DeclaremodsSynterp::declare_module(
    id,
    @list.List([]),
    res,
    @list.List([me]),
  )
  let mp2 = @vernac.DeclaremodsInterp::declare_module(id, argsexpr, mtys, mexpr)
  assert_eq(mp, mp2)
  mp
}

///|
fn dmt_locate(s : String) -> @kernel.GlobRef? raise {
  try @library.Nametab::locate(@library.qualid_of_string(s)) catch {
    @library.NotFound => None
    e => raise e
  } noraise {
    gr => Some(gr)
  }
}

///|
fn dmt_module_located(s : String) -> Bool raise {
  try @library.Nametab::locate_module(@library.qualid_of_string(s)) catch {
    @library.NotFound => false
    e => raise e
  } noraise {
    _ => true
  }
}

///|
fn dmt_modtype_located(s : String) -> Bool raise {
  try @library.Nametab::locate_modtype(@library.qualid_of_string(s)) catch {
    @library.NotFound => false
    e => raise e
  } noraise {
    _ => true
  }
}

///|
fn dmt_err(f : () -> Unit raise) -> String {
  try f() catch {
    e => @lib.string_of_ppcmds(@lib.CErrors::print(e))
  } noraise {
    _ => "no error"
  }
}

///|
test "declaremods: modules, module types, functors, include, import" {
  let dp = dmt_fresh("DmT")
  let top : @kernel.ModPath = MPfile(dp)
  let c = (mp : @kernel.ModPath, s : String) => {
    Some(@kernel.GlobRef::ConstRef(@kernel.KerPair::make2(mp, s)))
  }
  // Module Type T. Axiom t : Set. End T.
  ignore(dmt_modtype("T", () => dmt_axiom("t")))
  assert_true(dmt_modtype_located("T"))
  assert_eq(dmt_locate("T.t"), None)
  // Module M. Axiom t : Set. Axiom u : Set. End M.
  let m = dmt_module("M", [], () => {
    dmt_axiom("t")
    dmt_axiom("u")
  })
  assert_eq(m, MPdot(top, "M"))
  assert_true(dmt_module_located("M"))
  assert_eq(dmt_locate("M.t"), c(m, "t"))
  assert_eq(dmt_locate("u"), None)
  // Module N : T := M.
  let n = dmt_declare_module("N", Enforce(dmt_ast("T")), dmt_ast("M"))
  assert_eq(n, MPdot(top, "N"))
  assert_eq(dmt_locate("N.t"), c(n, "t"))
  // N is restricted to the signature T
  assert_eq(dmt_locate("N.u"), None)
  // Module Type T2 := T.
  let (_, args, bodies, sign) = @vernac.DeclaremodsSynterp::declare_modtype(
    "T2",
    @list.List([]),
    @list.List([]),
    @list.List([dmt_ast("T")]),
  )
  ignore(@vernac.DeclaremodsInterp::declare_modtype("T2", args, sign, bodies))
  assert_true(dmt_modtype_located("T2"))
  // Module F (X : T). Axiom fx : Set. End F.
  let f = dmt_module("F", [("X", dmt_ast("T"))], () => dmt_axiom("fx"))
  assert_true(dmt_module_located("F"))
  // Module G := F M.
  let g = dmt_declare_module("G", Check(@list.List([])), dmt_app("F", "M"))
  assert_eq(dmt_locate("G.fx"), c(g, "fx"))
  ignore(f)
  // a functor application to a module not matching the signature fails
  let msg = dmt_err(() => {
    ignore(dmt_declare_module("H", Check(@list.List([])), dmt_app("F", "F")))
  })
  assert_true(msg != "no error")
  // Module I. Include M. End I.
  let i = dmt_module("I", [], () => {
    let mexpr = @vernac.DeclaremodsSynterp::declare_include(
      @list.List([dmt_ast("M")]),
    )
    @vernac.DeclaremodsInterp::declare_include(mexpr)
  })
  assert_eq(dmt_locate("I.t"), c(i, "t"))
  assert_eq(dmt_locate("I.u"), c(i, "u"))
  // Import M.
  @vernac.DeclaremodsSynterp::import_module(
    @library.unfiltered,
    export_flag=Import,
    m,
  )
  @vernac.DeclaremodsInterp::import_module(
    @library.unfiltered,
    export_flag=Import,
    m,
  )
  assert_eq(dmt_locate("u"), c(m, "u"))
  assert_eq(dmt_locate("t"), c(m, "t"))
  // the module table can be printed
  assert_true(@lib.string_of_ppcmds(@vernac.debug_print_modtab()) != "")
  // ending the library gives the compiled library and its objects
  let hooked = Ref(0)
  @vernac.append_end_library_hook(() => hooked.val += 1)
  let (compiled, _, _, _) = @vernac.end_library(output_native_objects=false, dp)
  ignore(compiled)
  assert_eq(hooked.val, 1)
}

///|
test "declaremods: inline level" {
  assert_eq(@vernac.default_inline_level(), Some(100))
}

///|
test "declaremods: Include inside a section is refused" {
  ignore(dmt_fresh("DmS"))
  ignore(dmt_module("M", [], () => dmt_axiom("t")))
  @library.LibSynterp::open_section("Sec")
  @library.LibInterp::open_section("Sec")
  let msg = dmt_err(() => {
    let mexpr = @vernac.DeclaremodsSynterp::declare_include(
      @list.List([dmt_ast("M")]),
    )
    @vernac.DeclaremodsInterp::declare_include(mexpr)
  })
  assert_eq(msg, "Include is not allowed inside sections.")
}
