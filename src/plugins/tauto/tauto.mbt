// Port of plugins/ltac/tauto.ml (+ tauto.mli, empty): the ML part of the
// tauto and intuition tactics (dune library [tauto_plugin], findlib name
// "rocq-runtime.plugins.tauto", depending on the Ltac plugin). The Ltac
// part ([tauto], [intuition], [dtauto], [dintuition], ...) is defined in
// Corelib's Init/Tauto.v, which [Declare ML Module]s this plugin; the ML
// tactics registered here ([is_empty], [is_conj], [find_cut],
// [with_uniform_flags], ...) are the primitives it uses.
//
// Deviations:
// - Plugin loading: the plugin is a statically linked package; its [fn init]
//   declares it to Mltop (the registry standing for Findlib) with
//   [Mltop::declare_static_plugin], with its findlib dependency
//   "rocq-runtime.plugins.ltac" (dune's [libraries]), then runs upstream's
//   [let () = ...] blocks in file order: the option "Intuition Negation
//   Unfolding", then the [register_tauto_tactic] calls (each registers the
//   ML tactic at once and declares the Ltac definition as an interp-only
//   cache object of the plugin, run by [Declare ML Module]).
// - [Val.Dyn (tag, v)] followed by [Val.eq tag tag_tauto_flags] is
//   [v.prj(tauto_tag_flags)] ([None] is OCaml's [assert false]).
// - [Id.Map.find] on [ist.lfun] raises [@clib.NotFound] (OCaml's
//   [Not_found]); [failwith] is [raise Failure(..)].
// - The local recursive functions [find_arg] / [find_fun] of [find_cut] are
//   the top-level [tauto_find_arg] / [tauto_find_fun].

///|
/// [tauto_plugin]
let tauto_plugin : String = "rocq-runtime.plugins.tauto"

///|
/// [assoc_var s ist]
fn tauto_assoc_var(s : String, ist : @ltac.InterpSign) -> @kernel.Constr raise {
  let v = match ist.lfun.get(s) {
    Some(v) => v
    None => raise @clib.NotFound
  }
  match @ltac.Value::to_constr(v) {
    Some(c) => c
    None => raise Failure("tauto: anomaly")
  }
}

// Parametrization of tauto

///|
/// [tauto_flags]
priv struct TautoFlags {
  // Whether conjunction and disjunction are restricted to binary connectives
  binary_mode : Bool
  // Whether conjunction and disjunction are restricted to the connectives
  // having the structure of "and" and "or" (up to the choice of sorts) in
  // contravariant position in an hypothesis
  strict_in_contravariant_hyp : Bool
  // Whether conjunction and disjunction are restricted to the connectives
  // having the structure of "and" and "or" (up to the choice of sorts) in
  // an hypothesis and in the conclusion
  strict_in_hyp_and_ccl : Bool
  // Whether unit type includes equality types
}

///|
/// [tag_tauto_flags]
let tauto_tag_flags : @pretyping.ValTyp[TautoFlags] = @pretyping.Geninterp::val_create(
  "tauto_flags",
)

///|
/// [assoc_flags ist]
fn tauto_assoc_flags(ist : @ltac.InterpSign) -> TautoFlags raise {
  let v = match ist.lfun.get("tauto_flags") {
    Some(v) => v
    None => raise @clib.NotFound
  }
  match v.prj(tauto_tag_flags) {
    None => abort("Assert_failure: tauto.ml assoc_flags")
    Some(v) => v
  }
}

///|
/// Whether inner not are unfolded ([negation_unfolding])
let tauto_negation_unfolding : Ref[Bool] = Ref(true)

///|
/// The option "Intuition Negation Unfolding" (first [let ()] of tauto.ml).
fn tauto_declare_options() -> Unit {
  @library.declare_bool_option({
    optstage: @library.Stage::Interp,
    optdepr: None,
    optkey: ["Intuition", "Negation", "Unfolding"],
    optread: () => tauto_negation_unfolding.val,
    optwrite: b => tauto_negation_unfolding.val = b,
  }) catch {
    _ => abort("Tauto: declaring the option Intuition Negation Unfolding")
  }
}

// Base tactics

///|
/// [idtac]
fn tauto_idtac() -> @engine.Tactic[Unit] {
  @engine.tcl_unit(())
}

///|
/// [fail]
fn tauto_fail() -> @engine.Tactic[Unit] {
  @engine.tcl_independent(@tactics.tcl_fail(@lib.mt()))
}

///|
/// [intro]
fn tauto_intro() -> @engine.Tactic[Unit] {
  @tactics.intro()
}

///|
/// [assert_ ?by c]
fn tauto_assert(
  by? : @engine.Tactic[Unit],
  c : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  let tac = match by {
    None => None
    Some(tac) => Some(Some(tac))
  }
  @engine.tcl_independent(@tactics.forward(true, tac, None, c))
}

///|
/// [apply c]
fn tauto_apply(c : @kernel.Constr) -> @engine.Tactic[Unit] {
  @tactics.apply(c)
}

///|
/// [clear id]
fn tauto_clear(id : String) -> @engine.Tactic[Unit] {
  @tactics.clear(@list.List([id]))
}

///|
/// [assumption]
fn tauto_assumption() -> @engine.Tactic[Unit] {
  @tactics.assumption()
}

///|
/// [split]
fn tauto_split() -> @engine.Tactic[Unit] {
  @tactics.split_with_bindings(
    false,
    @list.List([@proofs.Bindings::NoBindings]),
  )
}

// Test

///|
/// [is_empty _ ist]
fn tauto_is_empty(
  _args : @list.List[@pretyping.Val],
  ist : @ltac.InterpSign,
) -> @engine.Tactic[Unit] {
  @engine.tcl_bind(@engine.tcl_env(), genv => {
    @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
      if @tactics.is_empty_type(genv, sigma, tauto_assoc_var("X1", ist)) {
        tauto_idtac()
      } else {
        tauto_fail()
      }
    })
  })
}

///|
/// [is_unit_or_eq _ ist]. Strictly speaking, this exceeds the propositional
/// fragment as it matches also equality types (and solves them if a
/// reflexivity)
fn tauto_is_unit_or_eq(
  _args : @list.List[@pretyping.Val],
  ist : @ltac.InterpSign,
) -> @engine.Tactic[Unit] {
  @engine.tcl_bind(@engine.tcl_env(), genv => {
    @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
      if @tactics.is_unit_or_eq_type(genv, sigma, tauto_assoc_var("X1", ist)) {
        tauto_idtac()
      } else {
        tauto_fail()
      }
    })
  })
}

// Dealing with conjunction

///|
/// [is_conj _ ist]
fn tauto_is_conj(
  _args : @list.List[@pretyping.Val],
  ist : @ltac.InterpSign,
) -> @engine.Tactic[Unit] {
  @engine.tcl_bind(@engine.tcl_env(), genv => {
    @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
      let flags = tauto_assoc_flags(ist)
      let ind = tauto_assoc_var("X1", ist)
      if @tactics.is_conjunction(
          genv,
          sigma,
          strict=flags.strict_in_hyp_and_ccl,
          onlybinary=flags.binary_mode,
          ind,
        ) {
        tauto_idtac()
      } else {
        tauto_fail()
      }
    })
  })
}

///|
/// [flatten_contravariant_conj _ ist]
fn tauto_flatten_contravariant_conj(
  _args : @list.List[@pretyping.Val],
  ist : @ltac.InterpSign,
) -> @engine.Tactic[Unit] {
  @engine.tcl_bind(@engine.tcl_env(), genv => {
    @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
      let flags = tauto_assoc_flags(ist)
      let typ = tauto_assoc_var("X1", ist)
      let c = tauto_assoc_var("X2", ist)
      let hyp = tauto_assoc_var("id", ist)
      match
        @tactics.match_with_conjunction(
          genv,
          sigma,
          strict=flags.strict_in_contravariant_hyp,
          onlybinary=flags.binary_mode,
          typ,
        ) {
        Some((_, args)) => {
          let newtyp = args
            .to_array()
            .rev_fold(init=c, (b, a) => {
              @engine.mk_arrow(a, @kernel.Relevance::Relevant, b)
            })
          let intros = @tactics.tcl_map(_ => tauto_intro(), args)
          let by = @tactics.tcl_thenlist(
            @list.List([
              intros,
              tauto_apply(hyp),
              tauto_split(),
              tauto_assumption(),
            ]),
          )
          @tactics.tcl_thenlist(
            @list.List([
              tauto_assert(by~, newtyp),
              tauto_clear(@engine.dest_var(sigma, hyp)),
            ]),
          )
        }
        _ => tauto_fail()
      }
    })
  })
}

// Dealing with disjunction

///|
/// [is_disj _ ist]
fn tauto_is_disj(
  _args : @list.List[@pretyping.Val],
  ist : @ltac.InterpSign,
) -> @engine.Tactic[Unit] {
  @engine.tcl_bind(@engine.tcl_env(), genv => {
    @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
      let flags = tauto_assoc_flags(ist)
      let t = tauto_assoc_var("X1", ist)
      if @tactics.is_disjunction(
          genv,
          sigma,
          strict=flags.strict_in_hyp_and_ccl,
          onlybinary=flags.binary_mode,
          t,
        ) {
        tauto_idtac()
      } else {
        tauto_fail()
      }
    })
  })
}

///|
/// [flatten_contravariant_disj _ ist]
fn tauto_flatten_contravariant_disj(
  _args : @list.List[@pretyping.Val],
  ist : @ltac.InterpSign,
) -> @engine.Tactic[Unit] {
  @engine.tcl_bind(@engine.tcl_env(), genv => {
    @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
      let flags = tauto_assoc_flags(ist)
      let typ = tauto_assoc_var("X1", ist)
      let c = tauto_assoc_var("X2", ist)
      let hyp = tauto_assoc_var("id", ist)
      match
        @tactics.match_with_disjunction(
          genv,
          sigma,
          strict=flags.strict_in_contravariant_hyp,
          onlybinary=flags.binary_mode,
          typ,
        ) {
        Some((_, args)) => {
          let map = (i : Int32, arg : @kernel.Constr) => {
            let typ = @engine.mk_arrow(arg, @kernel.Relevance::Relevant, c)
            let ci = @tactics.constructor_tac(
              false,
              None,
              i + 1,
              @proofs.Bindings::NoBindings,
            )
            let by = @tactics.tcl_thenlist(
              @list.List([
                tauto_intro(),
                tauto_apply(hyp),
                ci,
                tauto_assumption(),
              ]),
            )
            tauto_assert(by~, typ)
          }
          let tacs = args.mapi(map)
          let tac0 = tauto_clear(@engine.dest_var(sigma, hyp))
          @tactics.tcl_then(@tactics.tcl_thenlist(tacs), tac0)
        }
        _ => tauto_fail()
      }
    })
  })
}

///|
/// [evalglobref_of_globref]
fn tauto_evalglobref_of_globref(r : @kernel.GlobRef) -> @pretyping.EvaluableRef {
  match r {
    VarRef(v) => EvalVarRef(v)
    ConstRef(c) => EvalConstRef(c)
    IndRef(_) | ConstructRef(_) =>
      abort("Assert_failure: tauto.ml evalglobref_of_globref")
  }
}

///|
/// [make_unfold name]
fn tauto_make_unfold(
  name : String,
) -> (
  @pretyping.OccurrencesGen[@pretyping.OrVar[Int32]],
  @pretyping.OrVar[(@pretyping.EvaluableRef, @lib.CAst[String]?)],
) raise {
  let const_ = tauto_evalglobref_of_globref(@library.lib_ref(name))
  (AllOccurrences, ArgArg((const_, None)))
}

///|
/// [reduction_not_iff _ ist]
fn tauto_reduction_not_iff(
  _args : @list.List[@pretyping.Val],
  ist : @ltac.InterpSign,
) -> @engine.Tactic[Unit] raise {
  let make_reduce = (
    c : @list.List[
      (
        @pretyping.OccurrencesGen[@pretyping.OrVar[Int32]],
        @pretyping.OrVar[(@pretyping.EvaluableRef, @lib.CAst[String]?)],
      ),
    ],
  ) => {
    let t : @ltac.GlobTacticExpr = @lib.CAst::make(
      TacAtom(TacReduce(Unfold(c), @pretyping.all_hyps_and_concl())),
    )
    t
  }
  let tac : @ltac.GlobTacticExpr = match tauto_negation_unfolding.val {
    true => make_reduce(@list.List([tauto_make_unfold("core.not.type")]))
    false => @lib.CAst::make(TacId(@list.List([])))
  }
  @ltac.eval_tactic_ist(ist, tac)
}

///|
/// [apply_nnpp _ ist]
fn tauto_apply_nnpp(
  _args : @list.List[@pretyping.Val],
  _ist : @ltac.InterpSign,
) -> @engine.Tactic[Unit] {
  let nnpp = "core.nnpp.type"
  @engine.tcl_bind(@engine.tcl_unit(()), _ => {
    if @library.has_ref(nnpp) {
      @engine.tcl_bind(@tactics.pf_constr_of_global(@library.lib_ref(nnpp)), c => {
        tauto_apply(c)
      })
    } else {
      @tactics.tcl_fail(@lib.mt())
    }
  })
}

///|
/// This is the uniform mode dealing with ->, not, iff and types isomorphic
/// to /\ and *, \/ and +, False and Empty_set, True and unit, _and_ eq-like
/// types. For the moment not and iff are still always unfolded.
/// ([tauto_uniform_unit_flags])
let tauto_uniform_unit_flags : TautoFlags = {
  binary_mode: true,
  strict_in_contravariant_hyp: true,
  strict_in_hyp_and_ccl: true,
}

///|
/// This is the improved mode ([tauto_power_flags])
let tauto_power_flags : TautoFlags = {
  binary_mode: false, // support n-ary connectives
  strict_in_contravariant_hyp: false, // supports non-regular connectives
  strict_in_hyp_and_ccl: false,
}

///|
/// [with_flags flags _ ist]
fn tauto_with_flags(
  flags : TautoFlags,
  _args : @list.List[@pretyping.Val],
  ist : @ltac.InterpSign,
) -> @engine.Tactic[Unit] raise {
  let f = @lib.CAst::make("f")
  let x = @lib.CAst::make("x")
  let arg = @pretyping.Val::make(tauto_tag_flags, flags)
  let ist = { ..ist, lfun: ist.lfun.insert(x.v, arg), }
  @ltac.eval_tactic_ist(
    ist,
    @lib.CAst::make(
      TacArg(
        TacCall(
          @lib.CAst::make((ArgVar(f), @list.List([Reference(ArgVar(x))]))),
        ),
      ),
    ),
  )
}

///|
/// [val_of_id id]
fn tauto_val_of_id(id : String) -> @pretyping.Val {
  let id = @lib.CAst::make(
    @proofs.IntroPatternExpr::IntroNaming(IntroIdentifier(id)),
  )
  @pretyping.Geninterp::val_inject(
    @pretyping.Geninterp::val_tag(
      @pretyping.Genarg::topwit(@ltac.wit_intropattern),
    ),
    id,
  )
}

///|
/// [find_fun] of [find_cut]
fn tauto_find_fun(
  sigma : @engine.EvarMap,
  typ : @kernel.Constr,
  arg : String,
  hyps : @list.List[@kernel.NamedDecl],
) -> @engine.Tactic[(String, String, @kernel.Constr)] {
  match hyps {
    Empty => @tactics.tcl_fail(@lib.str("No matching clause"))
    More(fnc, tail=hyps) =>
      match @engine.kind(sigma, fnc.get_type()) {
        Prod(_, dom, codom) if @engine.Vars::noccurn(sigma, 1, codom) => {
          let f = fnc.id()
          if f == arg {
            tauto_find_fun(sigma, typ, arg, hyps)
          } else {
            @engine.tcl_or(
              @engine.tcl_bind(@engine.tcl_unit(()), _ => {
                tauto_find_fun(sigma, typ, arg, hyps)
              }),
              _ => {
                @engine.tcl_then(
                  @tactics.convert(dom, typ),
                  @engine.tcl_unit((f, arg, codom)),
                )
              },
            )
          }
        }
        _ => tauto_find_fun(sigma, typ, arg, hyps)
      }
  }
}

///|
/// [find_arg] of [find_cut]
fn tauto_find_arg(
  sigma : @engine.EvarMap,
  hyps0 : @list.List[@kernel.NamedDecl],
  hyps : @list.List[@kernel.NamedDecl],
) -> @engine.Tactic[(String, String, @kernel.Constr)] {
  match hyps {
    Empty => @tactics.tcl_fail(@lib.str("No matching clause"))
    More(arg, tail=hyps) => {
      let typ = arg.get_type()
      let arg = arg.id()
      @engine.tcl_or(
        @engine.tcl_bind(@engine.tcl_unit(()), _ => {
          tauto_find_arg(sigma, hyps0, hyps)
        }),
        _ => tauto_find_fun(sigma, typ, arg, hyps0),
      )
    }
  }
}

///|
/// [find_cut _ ist]
fn tauto_find_cut(
  _args : @list.List[@pretyping.Val],
  ist : @ltac.InterpSign,
) -> @engine.Tactic[Unit] raise {
  let k = match ist.lfun.get("k") {
    Some(k) => k
    None => raise @clib.NotFound
  }
  let k = match @ltac.Value::to_tacvalue(k) {
    Some(k) => k
    None => @lib.user_err(@lib.str("Argument to find_cut should be a tactic."))
  }
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let hyps0 = gl.hyps()
    // Beware of the relative order of hypothesis picking!
    let tac = @engine.tcl_bind(tauto_find_arg(sigma, hyps0, hyps0), fat => {
      let (f, arg, t) = fat
      @ltac.Value::apply(
        k,
        @list.List([
          tauto_val_of_id(f),
          tauto_val_of_id(arg),
          @ltac.Value::of_constr(t),
        ]),
      )
    })
    @engine.tcl_once(tac)
  })
}

///|
/// [register_tauto_tactic tac name0 args]
fn tauto_register_tactic(
  tac : @ltac.MlTactic,
  name0 : String,
  args : Array[String],
) -> Unit {
  let ids = @list.List(args)
  let ids = ids.map(id => @kernel.Name::Name(id))
  let name : @ltac.MlTacticName = {
    mltac_plugin: tauto_plugin,
    mltac_tactic: name0,
  }
  let entry : @ltac.MlTacticEntry = { mltac_name: name, mltac_index: 0, }
  @ltac.register_ml_tactic(name, [tac])
  let tac : @ltac.GlobTacticExpr = @lib.CAst::make(
    TacFun((ids, @lib.CAst::make(TacML(entry, @list.List([]))))),
  )
  let obj = () => @ltac.tacenv_register_ltac(true, true, name0, tac)
  @vernac.Mltop::declare_cache_obj_full(
    @vernac.Mltop::interp_only_obj(obj),
    tauto_plugin,
  )
}

///|
/// The plugin initialisation: the declaration of the plugin to Mltop, then
/// the [let () = ...] blocks of tauto.ml in order.
fn init {
  @vernac.Mltop::declare_static_plugin(tauto_plugin, deps=[
    "rocq-runtime.plugins.ltac",
  ])
  tauto_declare_options()
  tauto_register_tactic((a, i) => tauto_is_empty(a, i), "is_empty", [
    "tauto_flags", "X1",
  ])
  tauto_register_tactic((a, i) => tauto_is_unit_or_eq(a, i), "is_unit_or_eq", [
    "tauto_flags", "X1",
  ])
  tauto_register_tactic((a, i) => tauto_is_disj(a, i), "is_disj", [
    "tauto_flags", "X1",
  ])
  tauto_register_tactic((a, i) => tauto_is_conj(a, i), "is_conj", [
    "tauto_flags", "X1",
  ])
  tauto_register_tactic(
    (a, i) => tauto_flatten_contravariant_disj(a, i),
    "flatten_contravariant_disj",
    ["tauto_flags", "X1", "X2", "id"],
  )
  tauto_register_tactic(
    (a, i) => tauto_flatten_contravariant_conj(a, i),
    "flatten_contravariant_conj",
    ["tauto_flags", "X1", "X2", "id"],
  )
  tauto_register_tactic((a, i) => tauto_apply_nnpp(a, i), "apply_nnpp", [])
  tauto_register_tactic(
    (a, i) => tauto_reduction_not_iff(a, i),
    "reduction_not_iff",
    [],
  )
  tauto_register_tactic(
    (a, i) => tauto_with_flags(tauto_uniform_unit_flags, a, i),
    "with_uniform_flags",
    ["f"],
  )
  tauto_register_tactic(
    (a, i) => tauto_with_flags(tauto_power_flags, a, i),
    "with_power_flags",
    ["f"],
  )
  tauto_register_tactic((a, i) => tauto_find_cut(a, i), "find_cut", ["k"])
}
