// Port of printing/genprint.ml: printers of generic arguments and of
// generic toplevel values.
//
// Deviations (see the encoding of generic arguments described at the top of
// src/pretyping/genarg.mbt):
// * Printer closures raise ([... raise]): OCaml printers propagate the
//   exceptions of the functions they call.
// * [ValMap] (a [Dyn.Map] keyed by value types) is a map from the unique
//   integer of a [ValTyp] to an erased printer working on [Val]s.
// * The [Print] registry ([Genarg.Register (PrintObj)]) stores erased
//   printers working on raw / globalized [GenericArgument]s; [raw_print] /
//   [glb_print] / [register_print0] convert with the witness. As in OCaml,
//   only base ([ExtraArg]) generic types can be registered or looked up;
//   an unregistered type gets the default printer [<genarg:name>].
//   [ArgT.repr] cannot fail here, so the [Flags.in_debugger] fallback name
//   "UNKNOWN" of [PrintObj.default] is never needed.
// * [register_print0] registers the toplevel printer when
//   [val_tag (Topwit wit)] is a [Val.Base t] with the name of the argument
//   type ([Geninterp::val_tag] must be able to compute the tag, i.e. the
//   argument must be registered with [Geninterp::register_val0] first, as
//   OCaml requires).
// * [CPrint] ([GenConstr.Register (CPrintObj)]) stores erased printers on
//   [GenConstrRaw] / [GenConstrGlb].
// * [register_vernac_print0] takes a [GenargType[R, Empty, Empty]]
//   (OCaml's ['raw vernac_genarg_type]).

///|
/// ['a with_level]
pub(all) struct WithLevel[A] {
  default_already_surrounded : @interp.EntryRelativeLevel
  default_ensure_surrounded : @interp.EntryRelativeLevel
  printer : A
}

///|
/// [printer_fun_with_level]
pub type PrinterFunWithLevel = (
  @kernel.Env,
  @engine.EvarMap,
  @interp.EntryRelativeLevel,
) -> @lib.Pp raise

///|
/// [printer_result]
pub(all) enum PrinterResult {
  PrinterBasic((@kernel.Env, @engine.EvarMap) -> @lib.Pp raise)
  PrinterNeedsLevel(WithLevel[PrinterFunWithLevel])
}

///|
/// [top_printer_result]
pub(all) enum TopPrinterResult {
  TopPrinterBasic(() -> @lib.Pp raise)
  TopPrinterNeedsContext((@kernel.Env, @engine.EvarMap) -> @lib.Pp raise)
  TopPrinterNeedsContextAndLevel(WithLevel[PrinterFunWithLevel])
}

///|
/// ['a printer]
pub type GenPrinter[A] = (A) -> PrinterResult raise

///|
/// ['a top_printer]
pub type TopPrinter[A] = (A) -> TopPrinterResult raise

// Printing generic values ----------------------------------------------------

///|
let print0_val_map : Ref[
  @sorted_map.SortedMap[Int32, (@pretyping.Val) -> TopPrinterResult raise],
] = Ref(@sorted_map.SortedMap::empty())

///|
fn find_print_val_fun(v : @pretyping.Val) -> TopPrinterResult raise {
  match print0_val_map.val.get(v.typ_id()) {
    Some(f) => f(v)
    None => {
      let the_tag = v.typ_repr()
      TopPrinterBasic(fn() raise {
        @lib.str("<no printer for ") + @lib.str(the_tag) + @lib.str(">")
      })
    }
  }
}

///|
/// [generic_val_print]
pub fn generic_val_print(v : @pretyping.Val) -> TopPrinterResult raise {
  find_print_val_fun(v)
}

///|
fn[A] register_val_print_erased(
  id : Int32,
  prj : (@pretyping.Val) -> A?,
  pr : (A) -> TopPrinterResult raise,
) -> Unit {
  print0_val_map.val = print0_val_map.val.insert(id, v => {
    match prj(v) {
      Some(x) => pr(x)
      None => abort("Anomaly: Genprint: ill-typed generic value")
    }
  })
}

///|
/// [register_val_print0]
pub fn[A] register_val_print0(
  s : @pretyping.ValTyp[A],
  pr : (A) -> TopPrinterResult raise,
) -> Unit {
  register_val_print_erased(s.id(), v => v.prj(s), pr)
}

///|
fn combine_dont_needs(
  pr_pair : (@lib.Pp, @lib.Pp) -> @lib.Pp,
  pr1 : () -> @lib.Pp raise,
  r : TopPrinterResult,
) -> TopPrinterResult {
  match r {
    TopPrinterBasic(pr2) =>
      TopPrinterBasic(fn() raise {
        let p2 = pr2()
        let p1 = pr1()
        pr_pair(p1, p2)
      })
    TopPrinterNeedsContext(pr2) =>
      TopPrinterNeedsContext(fn(env, sigma) raise {
        let p2 = pr2(env, sigma)
        let p1 = pr1()
        pr_pair(p1, p2)
      })
    TopPrinterNeedsContextAndLevel({ default_ensure_surrounded, printer, .. }) =>
      TopPrinterNeedsContext(fn(env, sigma) raise {
        let p2 = printer(env, sigma, default_ensure_surrounded)
        let p1 = pr1()
        pr_pair(p1, p2)
      })
  }
}

///|
fn combine_needs(
  pr_pair : (@lib.Pp, @lib.Pp) -> @lib.Pp,
  pr1 : (@kernel.Env, @engine.EvarMap) -> @lib.Pp raise,
  r : TopPrinterResult,
) -> TopPrinterResult {
  match r {
    TopPrinterBasic(pr2) =>
      TopPrinterNeedsContext(fn(env, sigma) raise {
        let p2 = pr2()
        let p1 = pr1(env, sigma)
        pr_pair(p1, p2)
      })
    TopPrinterNeedsContext(pr2) =>
      TopPrinterNeedsContext(fn(env, sigma) raise {
        let p2 = pr2(env, sigma)
        let p1 = pr1(env, sigma)
        pr_pair(p1, p2)
      })
    TopPrinterNeedsContextAndLevel({ default_ensure_surrounded, printer, .. }) =>
      TopPrinterNeedsContext(fn(env, sigma) raise {
        let p2 = printer(env, sigma, default_ensure_surrounded)
        let p1 = pr1(env, sigma)
        pr_pair(p1, p2)
      })
  }
}

///|
fn combine(
  pr_pair : (@lib.Pp, @lib.Pp) -> @lib.Pp,
  pr1 : TopPrinterResult,
  v2 : @pretyping.Val,
) -> TopPrinterResult raise {
  match pr1 {
    TopPrinterBasic(pr1) =>
      combine_dont_needs(pr_pair, pr1, generic_val_print(v2))
    TopPrinterNeedsContext(pr1) =>
      combine_needs(pr_pair, pr1, generic_val_print(v2))
    TopPrinterNeedsContextAndLevel({ default_ensure_surrounded, printer, .. }) =>
      combine_needs(
        pr_pair,
        (env, sigma) => printer(env, sigma, default_ensure_surrounded),
        generic_val_print(v2),
      )
  }
}

///|
fn genprint_pr_cons(a : @lib.Pp, b : @lib.Pp) -> @lib.Pp {
  a + @lib.spc() + b
}

///|
fn init_genprint() -> Unit {
  register_val_print0(@pretyping.Geninterp::val_typ_list(), l => {
    match l {
      Empty => TopPrinterBasic(() => @lib.mt())
      More(a, tail=l) => {
        let mut acc = generic_val_print(a)
        for x in l {
          acc = combine(genprint_pr_cons, acc, x)
        }
        acc
      }
    }
  })
  register_val_print0(@pretyping.Geninterp::val_typ_opt(), o => {
    match o {
      None => TopPrinterBasic(() => @lib.mt())
      Some(v) => generic_val_print(v)
    }
  })
  register_val_print0(@pretyping.Geninterp::val_typ_pair(), p => {
    let (v1, v2) = p
    combine(genprint_pr_cons, generic_val_print(v1), v2)
  })
}

// Printing generic arguments --------------------------------------------------

///|
/// Erased [('raw, 'glb, 'top) genprinter].
priv struct GenPrinterErased {
  raw : (@pretyping.GenericArgument[@pretyping.RLevel]) -> PrinterResult raise
  glb : (@pretyping.GenericArgument[@pretyping.GLevel]) -> PrinterResult raise
}

///|
fn basic_default(name : String) -> PrinterResult {
  PrinterBasic(fn(_env, _sigma) {
    @lib.str("<genarg:") + @lib.str(name) + @lib.str(">")
  })
}

///|
/// [Print = Register (PrintObj)]
let print_register : @pretyping.GenRegister[GenPrinterErased] = @pretyping.GenRegister::new(
  "printer",
  default=tag => {
    let name = tag.repr()
    Some({ raw: _ => basic_default(name), glb: _ => basic_default(name), })
  },
)

///|
/// [register_print0 wit raw glb top]
pub fn[R, G, T] register_print0(
  wit : @pretyping.GenargType[R, G, T],
  raw : (R) -> PrinterResult raise,
  glb : (G) -> PrinterResult raise,
  top : (T) -> TopPrinterResult raise,
) -> Unit {
  let rw = @pretyping.Genarg::rawwit(wit)
  let gw = @pretyping.Genarg::glbwit(wit)
  print_register.register0(wit, {
    raw: g => raw(@pretyping.Genarg::out_gen(rw, g)),
    glb: g => glb(@pretyping.Genarg::out_gen(gw, g)),
  })
  let tag = @pretyping.Geninterp::val_tag(@pretyping.Genarg::topwit(wit))
  match tag.repr() {
    VBase(name, id) if name == @pretyping.Genarg::get_arg_tag(wit).repr() =>
      register_val_print_erased(
        id,
        v => @pretyping.Geninterp::val_project(tag, v),
        top,
      )
    _ =>
      // An alias, thus no primitive printer attached
      ()
  }
}

///|
/// [register_noval_print0 wit raw glb]
pub fn[R, G] register_noval_print0(
  wit : @pretyping.GenargType[R, G, @pretyping.Empty],
  raw : (R) -> PrinterResult raise,
  glb : (G) -> PrinterResult raise,
) -> Unit {
  let rw = @pretyping.Genarg::rawwit(wit)
  let gw = @pretyping.Genarg::glbwit(wit)
  print_register.register0(wit, {
    raw: g => raw(@pretyping.Genarg::out_gen(rw, g)),
    glb: g => glb(@pretyping.Genarg::out_gen(gw, g)),
  })
}

///|
/// [register_vernac_print0 wit raw]
pub fn[R] register_vernac_print0(
  wit : @pretyping.GenargType[R, @pretyping.Empty, @pretyping.Empty],
  raw : (R) -> PrinterResult raise,
) -> Unit {
  let rw = @pretyping.Genarg::rawwit(wit)
  let gw = @pretyping.Genarg::glbwit(wit)
  print_register.register0(wit, {
    raw: g => raw(@pretyping.Genarg::out_gen(rw, g)),
    glb: g => {
      let e : @pretyping.Empty = @pretyping.Genarg::out_gen(gw, g)
      e.abort()
    },
  })
}

///|
/// [raw_print wit]
pub fn[R, G, T] raw_print(
  wit : @pretyping.GenargType[R, G, T],
) -> (R) -> PrinterResult raise {
  let f = print_register.obj(wit)
  let rw = @pretyping.Genarg::rawwit(wit)
  v => (f.raw)(@pretyping.Genarg::in_gen(rw, v))
}

///|
/// [glb_print wit]
pub fn[R, G, T] glb_print(
  wit : @pretyping.GenargType[R, G, T],
) -> (G) -> PrinterResult raise {
  let f = print_register.obj(wit)
  let gw = @pretyping.Genarg::glbwit(wit)
  v => (f.glb)(@pretyping.Genarg::in_gen(gw, v))
}

///|
/// [generic_raw_print (GenArg (Rawwit w, v))]
pub fn generic_raw_print(
  g : @pretyping.GenericArgument[@pretyping.RLevel],
) -> PrinterResult raise {
  match @pretyping.Genarg::genarg_tag(g) {
    ExtraArgType(s) => (print_register.obj_of_tag(s).raw)(g)
    _ => abort("Assert_failure: Genarg.get_arg_tag on a non-base type")
  }
}

///|
/// [generic_glb_print (GenArg (Glbwit w, v))]
pub fn generic_glb_print(
  g : @pretyping.GenericArgument[@pretyping.GLevel],
) -> PrinterResult raise {
  match @pretyping.Genarg::genarg_tag(g) {
    ExtraArgType(s) => (print_register.obj_of_tag(s).glb)(g)
    _ => abort("Assert_failure: Genarg.get_arg_tag on a non-base type")
  }
}

// Printers of extensible terms -----------------------------------------------

///|
/// Erased [CPrintObj.t].
priv struct CPrinterErased {
  raw : (@pretyping.GenConstrRaw) -> PrinterResult raise
  glb : (@pretyping.GenConstrGlb) -> PrinterResult raise
}

///|
/// [CPrint = GenConstr.Register (CPrintObj)]
let cprint_register : @pretyping.GenConstrRegister[CPrinterErased] = @pretyping.GenConstrRegister::new()

///|
/// [register_constr_print tag raw glb]
pub fn[R, G] register_constr_print(
  tag : @pretyping.GenConstrTag[R, G],
  raw : (R) -> PrinterResult raise,
  glb : (G) -> PrinterResult raise,
) -> Unit {
  cprint_register.register(tag.to_any(), {
    raw: r => {
      match r.prj(tag) {
        Some(v) => raw(v)
        None => abort("Anomaly: Genprint.raw_print_constr: ill-typed term")
      }
    },
    glb: g => {
      match g.prj(tag) {
        Some(v) => glb(v)
        None => abort("Anomaly: Genprint.glb_print_constr: ill-typed term")
      }
    },
  })
}

///|
/// [raw_print_constr]
pub fn raw_print_constr(arg : @pretyping.GenConstrRaw) -> PrinterResult raise {
  match cprint_register.find_opt(arg.tag()) {
    None => basic_default(arg.tag().repr())
    Some(p) => (p.raw)(arg)
  }
}

///|
/// [glb_print_constr]
pub fn glb_print_constr(arg : @pretyping.GenConstrGlb) -> PrinterResult raise {
  match cprint_register.find_opt(arg.tag()) {
    None => basic_default(arg.tag().repr())
    Some(p) => (p.glb)(arg)
  }
}
