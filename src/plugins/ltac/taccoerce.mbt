// Port of plugins/ltac/taccoerce.ml: coercions from highest level generic
// arguments to actual data used by Ltac interpretation. Those functions
// examine dynamic types and try to return something sensible according to
// the object content.
//
// Deviations:
// * [Taccoerce.Value] (extended by [Tacinterp.Value]) is the namespace
//   [Value]; [Value.t] is [@pretyping.Val]. [Taccoerce.pr_value] is
//   [taccoerce_pr_value] ([pr_value] is [Pptactic.pr_value]).
// * [val_tag wit] (asserting a [Val.Base] tag) returns the typed
//   [@pretyping.ValTag] together with the unique integer of its base type:
//   [has_type] compares it with [Val::typ_id], [out_gen] projects with the
//   tag ([assert false] on a mismatch is an [abort]).
// * [Value.cast]: OCaml's [prj] recurses over the GADT [Val.tag]; here the
//   recursion runs over the shape [ValTagRepr] of the tag of the witness
//   (raising the same [cast_error]s, in the same order: [List.map] from
//   the head, the second component of a pair before the first), and the
//   value is then projected with the typed tag.
// * [constr_context_tag] registers its printer through
//   [Pptactic.make_constr_printer] when the printer is first used (the
//   printer is a closure calling [make_constr_printer]), not at module
//   initialisation; the printed result is the same.
// * [Environ.lookup_named] raising [Not_found] in [constr_of_id] is an
//   [Option]; [Nametab.basename_of_global] raises [@library.NotFound]
//   (uncaught, as upstream).
// * [CoercionError] is a private suberror; its printer is registered with
//   [CErrors.register_handler] in [fn init]. If the printer raises (the
//   value printer of [pr_value] may), the message is
//   "<in exception printer>: <error>" (as in src/interp/constrintern.mbt),
//   a simplification of [CErrors.print_gen].

///|
/// [exception CannotCoerceTo of string]: raised whenever a coercion failed.
pub(all) suberror CannotCoerceTo {
  CannotCoerceTo(String)
}

///|
/// [pr_argument_type arg]: the name of the dynamic type of a value.
fn tcoerce_pr_argument_type(arg : @pretyping.Val) -> @lib.Pp {
  @lib.str(arg.typ_repr())
}

///|
/// [Taccoerce.pr_value env v]: displays a value.
pub fn taccoerce_pr_value(
  env : (@kernel.Env, @engine.EvarMap)?,
  v : @pretyping.Val,
) -> @lib.Pp raise {
  let ppty = @lib.spc() +
    @lib.str("of type") +
    @lib.spc() +
    tcoerce_pr_argument_type(v)
  fn pr_with_env(
    pr : (@kernel.Env, @engine.EvarMap) -> @lib.Pp raise,
  ) -> @lib.Pp raise {
    match env {
      Some((env, sigma)) => pr(env, sigma) + ppty
      None => @lib.str("a value") + ppty
    }
  }

  match @printing.generic_val_print(v) {
    TopPrinterBasic(pr) => pr() + ppty
    TopPrinterNeedsContext(pr) => pr_with_env(pr)
    TopPrinterNeedsContextAndLevel({ default_already_surrounded, printer, .. }) =>
      pr_with_env((env, sigma) => {
        printer(env, sigma, default_already_surrounded)
      })
  }
}

///|
fn tcoerce_make_constr_context_tag() -> @pretyping.ValTyp[
  @pretyping.MatchingContext,
] {
  let tag : @pretyping.ValTyp[@pretyping.MatchingContext] = @pretyping.Geninterp::val_create(
    "constr_context",
  )
  let pr = (
    env : @kernel.Env,
    sigma : @engine.EvarMap,
    lev : @interp.EntryRelativeLevel,
    c : @pretyping.MatchingContext,
  ) => @printing.pr_econstr_n_env(env, sigma, lev, @pretyping.repr_context(c))
  @printing.register_val_print0(tag, c => make_constr_printer(pr)(c))
  tag
}

///|
/// [constr_context_tag]
let tcoerce_constr_context_tag : @pretyping.ValTyp[@pretyping.MatchingContext] = tcoerce_make_constr_context_tag()

///|
fn tcoerce_make_constr_under_binders_tag() -> @pretyping.ValTyp[
  @pretyping.ConstrUnderBinders,
] {
  let tag : @pretyping.ValTyp[@pretyping.ConstrUnderBinders] = @pretyping.Geninterp::val_create(
    "constr_under_binders",
  )
  @printing.register_val_print0(tag, c => {
    TopPrinterNeedsContext((env, sigma) => {
      @printing.pr_constr_under_binders_env(env, sigma, c)
    })
  })
  tag
}

///|
/// [constr_under_binders_tag]: includes idents known to be bound and
/// references.
let tcoerce_constr_under_binders_tag : @pretyping.ValTyp[
  @pretyping.ConstrUnderBinders,
] = tcoerce_make_constr_under_binders_tag()

///|
/// [val_tag wit]: all the types considered here are base types. Returns the
/// tag and the unique integer of its base type.
fn[A] tcoerce_val_tag(
  wit : @pretyping.AbstractArgumentType[A, @pretyping.TLevel],
) -> (@pretyping.ValTag[A], Int32) {
  let tag = @pretyping.Geninterp::val_tag(wit)
  match tag.repr() {
    VBase(_, id) => (tag, id)
    _ => abort("Assert_failure: Taccoerce.val_tag")
  }
}

///|
/// [has_type v wit]
fn[A] tcoerce_has_type(
  v : @pretyping.Val,
  wit : @pretyping.AbstractArgumentType[A, @pretyping.TLevel],
) -> Bool {
  let (_, id) = tcoerce_val_tag(wit)
  v.typ_id() == id
}

///|
/// [in_gen wit v]
fn[A] tcoerce_in_gen(
  wit : @pretyping.AbstractArgumentType[A, @pretyping.TLevel],
  x : A,
) -> @pretyping.Val {
  let (tag, _) = tcoerce_val_tag(wit)
  @pretyping.Geninterp::val_inject(tag, x)
}

///|
/// [out_gen wit v]
fn[A] tcoerce_out_gen(
  wit : @pretyping.AbstractArgumentType[A, @pretyping.TLevel],
  v : @pretyping.Val,
) -> A {
  let (tag, _) = tcoerce_val_tag(wit)
  match @pretyping.Geninterp::val_project(tag, v) {
    Some(x) => x
    None => abort("Assert_failure: Taccoerce.out_gen")
  }
}

///|
/// [Taccoerce.Value] / [Tacinterp.Value]
pub enum Value {}

///|
/// [Value.of_tacvalue]
pub fn Value::of_tacvalue(v : TacValue) -> @pretyping.Val {
  tcoerce_in_gen(@pretyping.Genarg::topwit(wit_tactic), v)
}

///|
/// [Value.to_tacvalue]
pub fn Value::to_tacvalue(v : @pretyping.Val) -> TacValue? {
  let (tag, _) = tcoerce_val_tag(@pretyping.Genarg::topwit(wit_tactic))
  @pretyping.Geninterp::val_project(tag, v)
}

///|
/// [Value.of_constr]
pub fn Value::of_constr(c : @kernel.Constr) -> @pretyping.Val {
  tcoerce_in_gen(@pretyping.Genarg::topwit(@tactics.wit_constr), c)
}

///|
/// [Value.to_constr]
pub fn Value::to_constr(v : @pretyping.Val) -> @kernel.Constr? {
  if tcoerce_has_type(v, @pretyping.Genarg::topwit(@tactics.wit_constr)) {
    let c = tcoerce_out_gen(@pretyping.Genarg::topwit(@tactics.wit_constr), v)
    Some(c)
  } else {
    match v.prj(tcoerce_constr_under_binders_tag) {
      Some((vars, c)) =>
        match vars {
          Empty => Some(c)
          _ => None
        }
      None => None
    }
  }
}

///|
/// [Value.of_uconstr]
pub fn Value::of_uconstr(c : @pretyping.ClosedGlobConstr) -> @pretyping.Val {
  tcoerce_in_gen(@pretyping.Genarg::topwit(@tactics.wit_uconstr), c)
}

///|
/// [Value.to_uconstr]
pub fn Value::to_uconstr(v : @pretyping.Val) -> @pretyping.ClosedGlobConstr? {
  if tcoerce_has_type(v, @pretyping.Genarg::topwit(@tactics.wit_uconstr)) {
    Some(tcoerce_out_gen(@pretyping.Genarg::topwit(@tactics.wit_uconstr), v))
  } else {
    None
  }
}

///|
/// [Value.of_constr_context]
pub fn Value::of_constr_context(
  c : @pretyping.MatchingContext,
) -> @pretyping.Val {
  @pretyping.Val::make(tcoerce_constr_context_tag, c)
}

///|
/// [Value.to_constr_context]
pub fn Value::to_constr_context(
  v : @pretyping.Val,
) -> @pretyping.MatchingContext? {
  v.prj(tcoerce_constr_context_tag)
}

///|
/// [Value.of_constr_under_binders]
pub fn Value::of_constr_under_binders(
  c : @pretyping.ConstrUnderBinders,
) -> @pretyping.Val {
  @pretyping.Val::make(tcoerce_constr_under_binders_tag, c)
}

///|
/// [Value.of_int]
pub fn Value::of_int(n : Int32) -> @pretyping.Val {
  tcoerce_in_gen(@pretyping.Genarg::topwit(@tactics.wit_int), n)
}

///|
/// [Value.to_int]
pub fn Value::to_int(v : @pretyping.Val) -> Int32? {
  if tcoerce_has_type(v, @pretyping.Genarg::topwit(@tactics.wit_int)) {
    Some(tcoerce_out_gen(@pretyping.Genarg::topwit(@tactics.wit_int), v))
  } else {
    None
  }
}

///|
/// [Value.of_ident]
pub fn Value::of_ident(id : String) -> @pretyping.Val {
  tcoerce_in_gen(@pretyping.Genarg::topwit(@tactics.wit_ident), id)
}

///|
/// [Value.to_ident]
pub fn Value::to_ident(v : @pretyping.Val) -> String? {
  if tcoerce_has_type(v, @pretyping.Genarg::topwit(@tactics.wit_ident)) {
    Some(tcoerce_out_gen(@pretyping.Genarg::topwit(@tactics.wit_ident), v))
  } else {
    None
  }
}

///|
/// [Value.to_list]
pub fn Value::to_list(v : @pretyping.Val) -> @list.List[@pretyping.Val]? {
  v.prj(@pretyping.Geninterp::val_typ_list())
}

///|
/// [Value.to_option]
pub fn Value::to_option(v : @pretyping.Val) -> @pretyping.Val?? {
  v.prj(@pretyping.Geninterp::val_typ_opt())
}

///|
/// [Value.to_pair]
pub fn Value::to_pair(v : @pretyping.Val) -> (@pretyping.Val, @pretyping.Val)? {
  v.prj(@pretyping.Geninterp::val_typ_pair())
}

///|
/// [Value.cast_error wit v] ([wit] is given by its printed name).
fn[A] tcoerce_cast_error(wit : String, v : @pretyping.Val) -> A raise {
  let env = @library.Global::env()
  let pr_v = pr_value(env, @engine.EvarMap::from_env(env), ltop, v)
  let tag = @lib.str(v.typ_repr())
  @lib.user_err(
    @lib.str("Type error: value ") +
    pr_v +
    @lib.str(" is a ") +
    tag +
    @lib.str(" while type ") +
    @lib.str(wit) +
    @lib.str(" was expected."),
  )
}

///|
/// [Value.unbox wit v ans]
fn[A, B] tcoerce_unbox(
  wit : @pretyping.ValTyp[A],
  v : @pretyping.Val,
  ans : B?,
) -> B raise {
  match ans {
    None => tcoerce_cast_error(wit.repr(), v)
    Some(x) => x
  }
}

///|
/// [Value.prj tag v], on the shape of [tag]: raises the cast errors of
/// OCaml's [prj] (the projection itself is done by [Value::cast]).
fn tcoerce_prj_check(
  tag : @pretyping.ValTagRepr,
  v : @pretyping.Val,
) -> Unit raise {
  match tag {
    VList(tag) => {
      let l = tcoerce_unbox(
        @pretyping.Geninterp::val_typ_list(),
        v,
        Value::to_list(v),
      )
      for x in l {
        tcoerce_prj_check(tag, x)
      }
    }
    VOpt(tag) =>
      match
        tcoerce_unbox(
          @pretyping.Geninterp::val_typ_opt(),
          v,
          Value::to_option(v),
        ) {
        None => ()
        Some(x) => tcoerce_prj_check(tag, x)
      }
    VPair(tag1, tag2) => {
      let (x, y) = tcoerce_unbox(
        @pretyping.Geninterp::val_typ_pair(),
        v,
        Value::to_pair(v),
      )
      // OCaml evaluates the components of [(prj tag1 x, prj tag2 y)] right
      // to left.
      tcoerce_prj_check(tag2, y)
      tcoerce_prj_check(tag1, x)
    }
    VAny => ()
    VBase(name, id) => if v.typ_id() != id { tcoerce_cast_error(name, v) }
  }
}

///|
/// [Value.cast wit v]
pub fn[A] Value::cast(
  wit : @pretyping.AbstractArgumentType[A, @pretyping.TLevel],
  v : @pretyping.Val,
) -> A raise {
  let tag = @pretyping.Geninterp::val_tag(wit)
  tcoerce_prj_check(tag.repr(), v)
  match @pretyping.Geninterp::val_project(tag, v) {
    Some(x) => x
    None => abort("Assert_failure: Taccoerce.Value.cast")
  }
}

// Coercion functions --------------------------------------------------------

///|
/// [is_variable env id]
fn tcoerce_is_variable(env : @kernel.Env, id : String) -> Bool {
  @engine.ids_of_named_context(env.named_context()).contains(id)
}

///|
/// [constr_of_id env id]: transforms an id into a constr if possible
/// ([None] for OCaml's [Not_found]).
fn tcoerce_constr_of_id(env : @kernel.Env, id : String) -> @kernel.Constr? {
  match env.lookup_named(id) {
    Some(_) => Some(Var(id))
    None => None
  }
}

///|
/// [coerce_to_constr_context v]: gives the [Value.t] corresponding to a
/// Constr_context tactic_arg.
pub fn coerce_to_constr_context(
  v : @pretyping.Val,
) -> @pretyping.MatchingContext raise {
  match Value::to_constr_context(v) {
    Some(v) => v
    None => raise CannotCoerceTo("a term context")
  }
}

///|
/// [is_intro_pattern v]
fn tcoerce_is_intro_pattern(
  v : @pretyping.Val,
) -> @proofs.IntroPatternExpr[@proofs.DelayedOpenConstr]? {
  if tcoerce_has_type(v, @pretyping.Genarg::topwit(wit_intropattern)) {
    Some(tcoerce_out_gen(@pretyping.Genarg::topwit(wit_intropattern), v).v)
  } else {
    None
  }
}

///|
/// [coerce_var_to_ident fresh env sigma v]: interprets an identifier which
/// must be fresh.
pub fn coerce_var_to_ident(
  fresh : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  v : @pretyping.Val,
) -> String raise {
  fn fail() -> String raise {
    raise CannotCoerceTo("a fresh identifier")
  }

  match tcoerce_is_intro_pattern(v) {
    Some(IntroNaming(IntroIdentifier(id))) => id
    Some(_) => fail()
    None =>
      if tcoerce_has_type(v, @pretyping.Genarg::topwit(wit_intropattern)) {
        match tcoerce_out_gen(@pretyping.Genarg::topwit(wit_intropattern), v) {
          { v: IntroNaming(IntroIdentifier(id)), .. } => id
          _ => fail()
        }
      } else if tcoerce_has_type(v, @pretyping.Genarg::topwit(@tactics.wit_hyp)) {
        tcoerce_out_gen(@pretyping.Genarg::topwit(@tactics.wit_hyp), v)
      } else {
        match Value::to_constr(v) {
          None => fail()
          Some(c) =>
            // We need it fresh for intro e.g. in "Tac H = clear H; intro H"
            if @engine.is_var(sigma, c) &&
              !(fresh && tcoerce_is_variable(env, tcoerce_dest_var(sigma, c))) {
              tcoerce_dest_var(sigma, c)
            } else {
              fail()
            }
        }
      }
  }
}

///|
/// [destVar sigma c] on a term known to be a variable.
fn tcoerce_dest_var(sigma : @engine.EvarMap, c : @kernel.Constr) -> String {
  @engine.dest_var(sigma, c) catch {
    _ => abort("Taccoerce: destVar")
  }
}

///|
/// [coerce_to_ident_not_fresh sigma v]: interprets, if possible, a constr to
/// an identifier which may not be fresh but suitable to be given to the
/// fresh tactic. Works for vars, constants, inductive, constructors and
/// sorts.
pub fn coerce_to_ident_not_fresh(
  sigma : @engine.EvarMap,
  v : @pretyping.Val,
) -> String raise {
  fn fail() -> String raise {
    raise CannotCoerceTo("an identifier")
  }

  match tcoerce_is_intro_pattern(v) {
    Some(IntroNaming(IntroIdentifier(id))) => id
    Some(_) => fail()
    None =>
      if tcoerce_has_type(v, @pretyping.Genarg::topwit(@tactics.wit_hyp)) {
        tcoerce_out_gen(@pretyping.Genarg::topwit(@tactics.wit_hyp), v)
      } else {
        match Value::to_constr(v) {
          None => fail()
          Some(c) =>
            match @engine.kind(sigma, c) {
              Var(id) => id
              Meta(_) => "x"
              Evar(kn, _) =>
                match sigma.evar_ident(kn) {
                  None => fail()
                  Some(id) => {
                    let (dp, id) = @library.repr_path(id)
                    if dp.is_empty() {
                      id
                    } else {
                      fail()
                    }
                  }
                }
              Const(cst, _) => cst.get_label()
              Construct(cstr, _) => {
                let ref_ : @kernel.GlobRef = ConstructRef(cstr)
                let basename = @library.Nametab::basename_of_global(ref_)
                basename
              }
              Ind(ind, _) => {
                let ref_ : @kernel.GlobRef = IndRef(ind)
                let basename = @library.Nametab::basename_of_global(ref_)
                basename
              }
              Sort(s) =>
                match @engine.ESorts::kind(sigma, s) {
                  SProp => "SProp"
                  Prop => "Prop"
                  Set => "Set"
                  Type(_) | VSort(_) | GSort(_) => "Type"
                }
              _ => fail()
            }
        }
      }
  }
}

///|
/// [coerce_to_intro_pattern sigma v]
pub fn coerce_to_intro_pattern(
  sigma : @engine.EvarMap,
  v : @pretyping.Val,
) -> @proofs.IntroPatternExpr[@proofs.DelayedOpenConstr] raise {
  match tcoerce_is_intro_pattern(v) {
    Some(pat) => pat
    None =>
      if tcoerce_has_type(v, @pretyping.Genarg::topwit(@tactics.wit_hyp)) {
        let id = tcoerce_out_gen(@pretyping.Genarg::topwit(@tactics.wit_hyp), v)
        IntroNaming(IntroIdentifier(id))
      } else {
        match Value::to_constr(v) {
          Some(c) if @engine.is_var(sigma, c) =>
            // This happens e.g. in definitions like "Tac H = clear H; intro H"
            // but also in "destruct H as (H,H')"
            IntroNaming(IntroIdentifier(tcoerce_dest_var(sigma, c)))
          _ => raise CannotCoerceTo("an introduction pattern")
        }
      }
  }
}

///|
/// [coerce_to_intro_pattern_naming sigma v]
pub fn coerce_to_intro_pattern_naming(
  sigma : @engine.EvarMap,
  v : @pretyping.Val,
) -> @engine.IntroPatternNamingExpr raise {
  match coerce_to_intro_pattern(sigma, v) {
    IntroNaming(pat) => pat
    _ => raise CannotCoerceTo("a naming introduction pattern")
  }
}

///|
/// [coerce_to_hint_base v]
pub fn coerce_to_hint_base(v : @pretyping.Val) -> String raise {
  match tcoerce_is_intro_pattern(v) {
    Some(IntroNaming(IntroIdentifier(id))) => id
    Some(_) | None => raise CannotCoerceTo("a hint base name")
  }
}

///|
/// [coerce_to_int v]
pub fn coerce_to_int(v : @pretyping.Val) -> Int32 raise {
  if tcoerce_has_type(v, @pretyping.Genarg::topwit(@tactics.wit_int)) {
    tcoerce_out_gen(@pretyping.Genarg::topwit(@tactics.wit_int), v)
  } else {
    raise CannotCoerceTo("an integer")
  }
}

///|
/// [coerce_to_constr env v]
pub fn coerce_to_constr(
  env : @kernel.Env,
  v : @pretyping.Val,
) -> @pretyping.ConstrUnderBinders raise {
  fn fail() -> @pretyping.ConstrUnderBinders raise {
    raise CannotCoerceTo("a term")
  }

  match tcoerce_is_intro_pattern(v) {
    Some(IntroNaming(IntroIdentifier(id))) =>
      match tcoerce_constr_of_id(env, id) {
        Some(c) => (@list.List([]), c)
        None => fail()
      }
    Some(_) => fail()
    None =>
      if tcoerce_has_type(v, @pretyping.Genarg::topwit(@tactics.wit_constr)) {
        let c = tcoerce_out_gen(
          @pretyping.Genarg::topwit(@tactics.wit_constr),
          v,
        )
        (@list.List([]), c)
      } else {
        match v.prj(tcoerce_constr_under_binders_tag) {
          Some(v) => v
          None =>
            if tcoerce_has_type(v, @pretyping.Genarg::topwit(@tactics.wit_hyp)) {
              let id = tcoerce_out_gen(
                @pretyping.Genarg::topwit(@tactics.wit_hyp),
                v,
              )
              match tcoerce_constr_of_id(env, id) {
                Some(c) => (@list.List([]), c)
                None => fail()
              }
            } else {
              fail()
            }
        }
      }
  }
}

///|
/// [coerce_to_uconstr v]
pub fn coerce_to_uconstr(
  v : @pretyping.Val,
) -> @pretyping.ClosedGlobConstr raise {
  if tcoerce_has_type(v, @pretyping.Genarg::topwit(@tactics.wit_uconstr)) {
    tcoerce_out_gen(@pretyping.Genarg::topwit(@tactics.wit_uconstr), v)
  } else {
    raise CannotCoerceTo("an untyped term")
  }
}

///|
/// [coerce_to_closed_constr env v]
pub fn coerce_to_closed_constr(
  env : @kernel.Env,
  v : @pretyping.Val,
) -> @kernel.Constr raise {
  let (ids, c) = coerce_to_constr(env, v)
  if !ids.is_empty() {
    raise CannotCoerceTo("a term")
  }
  c
}

///|
/// [coerce_to_evaluable_ref env sigma v]
pub fn coerce_to_evaluable_ref(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  v : @pretyping.Val,
) -> @pretyping.EvaluableRef raise {
  fn fail() -> @pretyping.EvaluableRef raise {
    raise CannotCoerceTo("an evaluable reference")
  }

  let ev : @pretyping.EvaluableRef = match tcoerce_is_intro_pattern(v) {
    Some(IntroNaming(IntroIdentifier(id))) if tcoerce_is_variable(env, id) =>
      EvalVarRef(id)
    Some(_) => fail()
    None =>
      if tcoerce_has_type(v, @pretyping.Genarg::topwit(@tactics.wit_hyp)) {
        let id = tcoerce_out_gen(@pretyping.Genarg::topwit(@tactics.wit_hyp), v)
        if @engine.ids_of_context(env).contains(id) {
          EvalVarRef(id)
        } else {
          fail()
        }
      } else if tcoerce_has_type(v, @pretyping.Genarg::topwit(@tactics.wit_ref)) {
        let r = tcoerce_out_gen(@pretyping.Genarg::topwit(@tactics.wit_ref), v)
        match r {
          VarRef(var_) => EvalVarRef(var_)
          ConstRef(c) => EvalConstRef(c)
          IndRef(_) | ConstructRef(_) => fail()
        }
      } else if tcoerce_has_type(
          v,
          @pretyping.Genarg::topwit(@tactics.wit_smart_global),
        ) {
        let r = tcoerce_out_gen(
          @pretyping.Genarg::topwit(@tactics.wit_smart_global),
          v,
        )
        match r {
          VarRef(var_) => EvalVarRef(var_)
          ConstRef(c) => EvalConstRef(c)
          IndRef(_) | ConstructRef(_) => fail()
        }
      } else {
        match Value::to_constr(v) {
          Some(c) if @engine.is_const(sigma, c) =>
            EvalConstRef(
              (@engine.dest_const(sigma, c) catch {
                _ => abort("Taccoerce: destConst")
              }).0,
            )
          Some(c) if @engine.is_var(sigma, c) =>
            EvalVarRef(tcoerce_dest_var(sigma, c))
          _ => fail()
        }
      }
  }
  if @pretyping.is_evaluable(env, sigma, ev) {
    ev
  } else {
    fail()
  }
}

///|
/// [coerce_to_constr_list env v]
pub fn coerce_to_constr_list(
  env : @kernel.Env,
  v : @pretyping.Val,
) -> @list.List[@kernel.Constr] raise {
  let v = Value::to_list(v)
  match v {
    Some(l) => {
      let map = v => coerce_to_closed_constr(env, v)
      l.map(map)
    }
    None => raise CannotCoerceTo("a term list")
  }
}

///|
/// [coerce_to_intro_pattern_list ?loc sigma v]
pub fn coerce_to_intro_pattern_list(
  loc? : @lib.Loc,
  sigma : @engine.EvarMap,
  v : @pretyping.Val,
) -> IntroPatterns raise {
  match Value::to_list(v) {
    None => raise CannotCoerceTo("an intro pattern list")
    Some(l) => {
      let map = v => @lib.CAst::make(coerce_to_intro_pattern(sigma, v), loc?)
      l.map(map)
    }
  }
}

///|
/// [coerce_to_hyp env sigma v]
pub fn coerce_to_hyp(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  v : @pretyping.Val,
) -> String raise {
  fn fail() -> String raise {
    raise CannotCoerceTo("a variable")
  }

  match tcoerce_is_intro_pattern(v) {
    Some(IntroNaming(IntroIdentifier(id))) if tcoerce_is_variable(env, id) => id
    Some(_) => fail()
    None =>
      if tcoerce_has_type(v, @pretyping.Genarg::topwit(@tactics.wit_hyp)) {
        let id = tcoerce_out_gen(@pretyping.Genarg::topwit(@tactics.wit_hyp), v)
        if tcoerce_is_variable(env, id) {
          id
        } else {
          fail()
        }
      } else {
        match Value::to_constr(v) {
          Some(c) if @engine.is_var(sigma, c) => tcoerce_dest_var(sigma, c)
          _ => fail()
        }
      }
  }
}

///|
/// [coerce_to_hyp_list env sigma v]
pub fn coerce_to_hyp_list(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  v : @pretyping.Val,
) -> @list.List[String] raise {
  let v = Value::to_list(v)
  match v {
    Some(l) => {
      let map = n => coerce_to_hyp(env, sigma, n)
      l.map(map)
    }
    None => raise CannotCoerceTo("a variable list")
  }
}

///|
/// [coerce_to_reference sigma v]: interprets a qualified name.
pub fn coerce_to_reference(
  sigma : @engine.EvarMap,
  v : @pretyping.Val,
) -> @kernel.GlobRef raise {
  match Value::to_constr(v) {
    Some(c) =>
      (@engine.dest_ref(sigma, c) catch {
        @engine.DestKO => raise CannotCoerceTo("a reference")
      }).0
    None => raise CannotCoerceTo("a reference")
  }
}

///|
/// [coerce_to_quantified_hypothesis sigma v]: quantified named or numbered
/// hypothesis or hypothesis in context (as in Inversion).
pub fn coerce_to_quantified_hypothesis(
  sigma : @engine.EvarMap,
  v : @pretyping.Val,
) -> @proofs.QuantifiedHypothesis raise {
  match tcoerce_is_intro_pattern(v) {
    Some(IntroNaming(IntroIdentifier(id))) => NamedHyp(@lib.CAst::make(id))
    Some(_) => raise CannotCoerceTo("a quantified hypothesis")
    None =>
      if tcoerce_has_type(v, @pretyping.Genarg::topwit(@tactics.wit_hyp)) {
        let id = tcoerce_out_gen(@pretyping.Genarg::topwit(@tactics.wit_hyp), v)
        NamedHyp(@lib.CAst::make(id))
      } else if tcoerce_has_type(v, @pretyping.Genarg::topwit(@tactics.wit_int)) {
        AnonHyp(tcoerce_out_gen(@pretyping.Genarg::topwit(@tactics.wit_int), v))
      } else {
        match Value::to_constr(v) {
          Some(c) if @engine.is_var(sigma, c) =>
            NamedHyp(@lib.CAst::make(tcoerce_dest_var(sigma, c)))
          _ => raise CannotCoerceTo("a quantified hypothesis")
        }
      }
  }
}

///|
/// [coerce_to_decl_or_quant_hyp sigma v]: quantified named or numbered
/// hypothesis or hypothesis in context (as in Inversion).
pub fn coerce_to_decl_or_quant_hyp(
  sigma : @engine.EvarMap,
  v : @pretyping.Val,
) -> @proofs.QuantifiedHypothesis raise {
  if tcoerce_has_type(v, @pretyping.Genarg::topwit(@tactics.wit_int)) {
    AnonHyp(tcoerce_out_gen(@pretyping.Genarg::topwit(@tactics.wit_int), v))
  } else {
    coerce_to_quantified_hypothesis(sigma, v) catch {
      CannotCoerceTo(_) =>
        raise CannotCoerceTo("a declared or quantified hypothesis")
      e => raise e
    }
  }
}

///|
/// [coerce_to_int_list v]
pub fn coerce_to_int_list(v : @pretyping.Val) -> @list.List[Int32] raise {
  match Value::to_list(v) {
    None => raise CannotCoerceTo("an int list")
    Some(l) => l.map(coerce_to_int)
  }
}

///|
/// [exception CoercionError of Id.t * (Environ.env * Evd.evar_map) option *
/// Val.t * string]
priv suberror TcoerceCoercionError {
  CoercionError(String, (@kernel.Env, @engine.EvarMap)?, @pretyping.Val, String)
}

///|
fn init_taccoerce() -> Unit {
  @lib.CErrors::register_handler(e => {
    match e {
      CoercionError(id, env, v, s) => {
        let pp = (fn() raise {
          let pv = taccoerce_pr_value(env, v)
          @lib.str("Ltac variable ") +
          @lib.str(id) +
          @lib.strbrk(" is bound to") +
          @lib.spc() +
          pv +
          @lib.spc() +
          @lib.strbrk("which cannot be coerced to ") +
          @lib.str(s) +
          @lib.str(".")
        })() catch {
          e2 =>
            return Some(
              @lib.str("<in exception printer>:") +
              @lib.spc() +
              @lib.CErrors::print(e2),
            )
        }
        Some(pp)
      }
      _ => None
    }
  })
}

///|
/// [error_ltac_variable ?loc id env v s]
pub fn[A] error_ltac_variable(
  loc? : @lib.Loc,
  id : String,
  env : (@kernel.Env, @engine.EvarMap)?,
  v : @pretyping.Val,
  s : String,
) -> A raise {
  @lib.Loc::raise_with_loc(CoercionError(id, env, v, s), loc?)
}
