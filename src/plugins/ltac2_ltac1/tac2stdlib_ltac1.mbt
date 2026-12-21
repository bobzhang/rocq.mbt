// Port of plugins/ltac2_ltac1/tac2stdlib_ltac1.ml: conversions between the
// Ltac1 and Ltac2 intro patterns.
//
// Deviations:
// * [ltac2_ltac1_plugin] is the package-level constant of
//   ltac2_ltac1_plugin.mbt; [pname], [define], [val_tag], [prj], [in_gen],
//   [out_gen] and the [to_*] conversions are private ([t2stdlib1_]).
// * [val_tag] returns the [Val.tag] of the witness after checking that it is
//   a [Base] tag ([assert false] aborts); [prj] (the type equality test of
//   [Val.eq]) is the projection of that tag.
// * The two [let () = define ...] blocks are [init_tac2stdlib_ltac1]
//   (nothing with an effect lies between them).

///|
/// [pname ?plugin s]
fn t2stdlib1_pname(
  plugin~ : String = ltac2_ltac1_plugin,
  s : String,
) -> @ltac2.MlTacticName {
  { mltac_plugin: plugin, mltac_tactic: s, }
}

///|
/// [define ?plugin s]
fn[F] t2stdlib1_define(
  plugin? : String,
  s : String,
  spec : @ltac2.Spec[F],
  f : F,
) -> Unit {
  @ltac2.define_(t2stdlib1_pname(plugin?, s), spec, f)
}

///|
/// [val_tag wit]
fn[R, G, T] t2stdlib1_val_tag(
  wit : @pretyping.GenargType[R, G, T],
) -> @pretyping.ValTag[T] {
  let tag = @pretyping.Geninterp::val_tag(@pretyping.Genarg::topwit(wit))
  match tag.repr() {
    VBase(_, _) => tag
    _ => abort("Assert_failure: Tac2stdlib_ltac1.val_tag")
  }
}

///|
/// [in_gen wit v]
fn[R, G, T] t2stdlib1_in_gen(
  wit : @pretyping.GenargType[R, G, T],
  v : T,
) -> @pretyping.Val {
  @pretyping.Geninterp::val_inject(t2stdlib1_val_tag(wit), v)
}

///|
/// [out_gen wit v]
fn[R, G, T] t2stdlib1_out_gen(
  wit : @pretyping.GenargType[R, G, T],
  v : @pretyping.Val,
) -> T? {
  @pretyping.Geninterp::val_project(t2stdlib1_val_tag(wit), v)
}

///|
/// [to_intro_pattern v]
fn t2stdlib1_to_intro_pattern(v : @ltac.IntroPattern) -> @ltac2.IntroPattern {
  match v.v {
    IntroForthcoming(b) => IntroForthcoming(b)
    IntroNaming(pat) => IntroNaming(t2stdlib1_to_intro_pattern_naming(pat))
    IntroAction(act) => IntroAction(t2stdlib1_to_intro_pattern_action(act))
  }
}

///|
/// [to_intro_pattern_naming]: these types have the same definition but
/// aren't equal.
fn t2stdlib1_to_intro_pattern_naming(
  v : @engine.IntroPatternNamingExpr,
) -> @ltac2.IntroPatternNaming {
  match v {
    IntroIdentifier(id) => IntroIdentifier(id)
    IntroFresh(id) => IntroFresh(id)
    IntroAnonymous => IntroAnonymous
  }
}

///|
/// [to_intro_pattern_action]
fn t2stdlib1_to_intro_pattern_action(
  v : @proofs.IntroPatternActionExpr[
    (@kernel.Env, @engine.EvarMap) -> (@engine.EvarMap, @kernel.Constr) raise,
  ],
) -> @ltac2.IntroPatternAction {
  match v {
    IntroWildcard => IntroWildcard
    IntroOrAndPattern(op) =>
      IntroOrAndPattern(t2stdlib1_to_or_and_intro_pattern(op))
    IntroInjection(inj) => IntroInjection(t2stdlib1_to_intro_patterns(inj))
    IntroApplyOn({ v: c, .. }, ipat) => {
      let c = @engine.Goal::enter_one(
        loc="plugins/ltac2_ltac1/tac2stdlib_ltac1.ml",
        gl => {
          let (sigma, c) = c(gl.env(), gl.sigma())
          @engine.tcl_bind(@engine.PvUnsafe::tcl_evars(sigma), _ => {
            @engine.tcl_unit(c)
          })
        },
      )
      let c : (Unit) -> @engine.Tactic[@kernel.Constr] raise = _ => c
      IntroApplyOn(c, t2stdlib1_to_intro_pattern(ipat))
    }
    IntroRewrite(b) => IntroRewrite(b)
  }
}

///|
/// [to_or_and_intro_pattern]
fn t2stdlib1_to_or_and_intro_pattern(
  v : @proofs.OrAndIntroPatternExpr[
    (@kernel.Env, @engine.EvarMap) -> (@engine.EvarMap, @kernel.Constr) raise,
  ],
) -> @ltac2.OrAndIntroPattern {
  match v {
    IntroOrPattern(ill) =>
      IntroOrPattern(ill.map(il => t2stdlib1_to_intro_patterns(il)))
    IntroAndPattern(il) => IntroAndPattern(t2stdlib1_to_intro_patterns(il))
  }
}

///|
/// [to_intro_patterns v]
fn t2stdlib1_to_intro_patterns(
  v : @list.List[@ltac.IntroPattern],
) -> @list.List[@ltac2.IntroPattern] {
  v.map(p => t2stdlib1_to_intro_pattern(p))
}

///|
/// The [let () = define ...] blocks of tac2stdlib_ltac1.ml, in source order.
fn init_tac2stdlib_ltac1() -> Unit {
  t2stdlib1_define(
    "ltac1_of_intro_pattern",
    @ltac2.arrow(@ltac2.intro_pattern, @ltac2.ret(ltac1)),
    v => {
      let v = @ltac2.mk_intro_pattern(v)
      t2stdlib1_in_gen(@ltac.wit_simple_intropattern, v)
    },
  )
  t2stdlib1_define(
    "ltac1_to_intro_pattern",
    @ltac2.arrow(ltac1, @ltac2.ret(@ltac2.option(@ltac2.intro_pattern))),
    v => {
      // should we be using Taccoerce.coerce_to_intro_pattern instead?
      // semantics are different: it also handles wit_hyp and Var constr
      match t2stdlib1_out_gen(@ltac.wit_simple_intropattern, v) {
        None => None
        Some(v) => {
          let v = t2stdlib1_to_intro_pattern(v)
          Some(v)
        }
      }
    },
  )
}
