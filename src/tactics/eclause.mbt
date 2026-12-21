// Port of tactics/eClause.ml: evar-based clauses.
//
// The following code is an adaptation of the [Clenv.make_clenv_*]
// functions, except that it uses evars instead of metas, and naturally fits
// in the new refinement monad. It should eventually replace all uses of the
// aforementioned functions.
//
// A clause is constructed as follows: assume a type
// [t := forall (x1 : A1) ... (xn : An), T], we instantiate all the [xi]
// with a fresh evar [ei] and return [T(xi := ei)] together with the [ei]
// enriched with a bit of additional data. This is the simple part done by
// [make_evar_clause].
//
// The problem lies in the fact we want to solve such holes with some
// [constr bindings]. This entails some subtleties, because the provided
// terms may only be well-typed up to a coercion, which we can only infer if
// we have enough typing information. The meta machinery could insert
// coercions through tricky instantiation delays. The only solution we have
// now is to delay the tentative resolution of clauses by providing the
// [solve_evar_clause] function, to be called at a smart enough time.
//
// Deviations:
// * [hole] is [EClauseHole], [clause] is [EClause] (fields as in OCaml).
// * The private exception [IncompatibleBinder] is the private suberror
//   [EclauseIncompatibleBinder]; its printer is registered in [fn init].
//   [Evarconv.UnableToUnify] is also caught under a location wrapper
//   ([@lib.LocatedError]), which OCaml's [Loc.raise] does not introduce.
// * [explain_no_such_bound_variable], [check_bindings] and
//   [error_not_right_number_missing_arguments] return [T] by raising
//   [@lib.UserError] (same messages as the private copies in
//   src/proofs/clenv.mbt).
// * [make_evar_clause]'s [?ext] / [?len] are optional arguments placed
//   last; [assert (0 <= n)] aborts.
// * [List.nth] on a too short list or a negative index ([Failure] /
//   [Invalid_argument], caught as non-critical) is the same "No such
//   binder." user error.

///|
/// [hole]
pub(all) struct EClauseHole {
  /// The hole itself. Guaranteed to be an evar.
  hole_evar : @kernel.Constr
  /// Type of the hole in the current environment.
  hole_type : @kernel.Constr
  /// Whether the remainder of the clause was dependent in the hole. Note
  /// that because let binders are substituted, it does not mean that it
  /// actually appears somewhere in the returned clause.
  hole_deps : Bool
  /// Name of the hole coming from its binder.
  hole_name : @kernel.Name
  /// Internal evar key of the hole.
  hole_evar_key : Int32
}

///|
/// [clause]
pub(all) struct EClause {
  cl_holes : @list.List[EClauseHole]
  cl_concl : @kernel.Constr
}

///|
fn eclause_qhyp_eq(
  h1 : @proofs.QuantifiedHypothesis,
  h2 : @proofs.QuantifiedHypothesis,
) -> Bool {
  match (h1, h2) {
    (NamedHyp(n1), NamedHyp(n2)) => n1.v == n2.v
    (AnonHyp(i1), AnonHyp(i2)) => i1 == i2
    _ => false
  }
}

///|
/// [CList.duplicates qhyp_eq]
fn eclause_qhyp_duplicates(
  l : @list.List[@proofs.QuantifiedHypothesis],
) -> @list.List[@proofs.QuantifiedHypothesis] {
  match l {
    Empty => @list.List([])
    More(x, tail=l) => {
      let l2 = eclause_qhyp_duplicates(l)
      if l.iter().any(y => eclause_qhyp_eq(x, y)) {
        if l2.iter().any(y => eclause_qhyp_eq(x, y)) {
          l2
        } else {
          l2.prepend(x)
        }
      } else {
        l2
      }
    }
  }
}

///|
/// [check_bindings bl]: fails if a binder occurs twice.
pub fn[A] check_bindings(
  bl : @proofs.ExplicitBindingsList[A],
) -> Unit raise @lib.UserError {
  match eclause_qhyp_duplicates(bl.map(b => b.v.0)) {
    More(NamedHyp(s), ..) =>
      @lib.user_err(
        loc?=s.loc,
        @lib.str("The variable ") +
        @lib.str(s.v) +
        @lib.str(" occurs more than once in binding list."),
      )
    More(AnonHyp(n), ..) =>
      @lib.user_err(
        @lib.str("The position ") +
        @lib.int(n) +
        @lib.str(" occurs more than once in binding list."),
      )
    Empty => ()
  }
}

///|
/// [explain_no_such_bound_variable mvl lid]
pub fn[T] explain_no_such_bound_variable(
  mvl : @list.List[String],
  lid : @lib.CAst[String],
) -> T raise @lib.UserError {
  let expl = match mvl {
    Empty => @lib.str("(no bound variables at all in the expression).")
    More(id, tail=Empty) =>
      @lib.str("(possible name is: ") + @lib.str(id) + @lib.str(").")
    _ =>
      @lib.str("(possible names are: ") +
      @lib.pr_enum(@lib.str, mvl) +
      @lib.str(").")
  }
  @lib.user_err(
    loc?=lid.loc,
    @lib.str("No such bound variable ") + @lib.str(lid.v) + @lib.spc() + expl,
  )
}

///|
/// [error_not_right_number_missing_arguments n]
pub fn[T] error_not_right_number_missing_arguments(
  n : Int32,
) -> T raise @lib.UserError {
  @lib.user_err(
    @lib.strbrk("Not the right number of missing arguments (expected ") +
    @lib.int(n) +
    @lib.str(")."),
  )
}

///|
/// An evar version of [make_clenv_binding]. Given a type [t],
/// [make_evar_clause env sigma ~len t] tries to eliminate at most [len]
/// products of the type [t] by filling it with evars. It returns the
/// resulting type together with the list of holes generated. Assumes that
/// [t] is well-typed in the environment.
pub fn make_evar_clause(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ext? : @engine.ExtNamedContext,
  len? : Int32,
  t : @kernel.Constr,
) -> (@engine.EvarMap, EClause) raise {
  let bound = match len {
    None => -1
    Some(n) => {
      guard 0 <= n else { abort("Assert_failure: EClause.make_evar_clause") }
      n
    }
  }
  // Share the evar instances as we are living in the same context
  let mut inst : (
    @kernel.NamedContextVal,
    @clib.SList[@kernel.Constr],
    @engine.CSubst,
  )? = None
  let mut sigma = sigma
  let mut holes : @list.List[EClauseHole] = @list.List([])
  let mut n = bound
  let mut t = t
  while n != 0 {
    match @engine.kind(sigma, t) {
      Cast(t2, _, _) => t = t2
      Prod(na, t1, t2) => {
        let (ctx, args, subst) = match inst {
          None => {
            let (ctx, args, subst) = match ext {
              None => {
                // Dummy type
                let (ctx, _, args, subst) = @engine.push_rel_context_to_named_context(
                  env, sigma, @engine.mk_prop,
                )
                (ctx, args, subst)
              }
              Some(ext) =>
                (
                  @engine.ext_named_context_val(ext),
                  @engine.default_ext_instance(ext),
                  @engine.ext_csubst(ext),
                )
            }
            inst = Some((ctx, args, subst))
            (ctx, args, subst)
          }
          Some(i) => i
        }
        let (sigma2, evk) = @engine.new_pure_evar(
          typeclass_candidate=false,
          ctx,
          sigma,
          relevance=na.relevance,
          @engine.csubst_subst(sigma, subst, t1),
        )
        sigma = sigma2
        let ev = @engine.mk_evar((evk, args))
        let dep = !@engine.Vars::noccurn(sigma, 1, t2)
        let hole : EClauseHole = {
          hole_evar: ev,
          hole_type: t1,
          hole_deps: dep,
          // We fix it later
          hole_name: na.name,
          hole_evar_key: evk,
        }
        holes = holes.prepend(hole)
        t = @engine.Vars::subst1(ev, t2)
        n = n - 1
      }
      LetIn(_, b, _, t2) => t = @engine.Vars::subst1(b, t2)
      _ => break
    }
  }
  let holes = holes.rev()
  let clause : EClause = { cl_concl: t, cl_holes: holes, }
  (sigma, clause)
}

///|
fn eclause_evar_with_name(
  holes : @list.List[EClauseHole],
  lid : @lib.CAst[String],
) -> @kernel.Constr raise @lib.UserError {
  let id = lid.v
  let hole = holes.filter(h => h.hole_name is Name(id2) && id == id2)
  match hole {
    Empty => {
      let mvl = holes
        .rev()
        .fold(init=@list.List([]), (accu, h) => {
          match h.hole_name {
            Anonymous => accu
            Name(id) => accu.prepend(id)
          }
        })
      explain_no_such_bound_variable(mvl, lid)
    }
    More(h, ..) => h.hole_evar
  }
}

///|
fn eclause_evar_of_binder(
  holes : @list.List[EClauseHole],
  b : @proofs.QuantifiedHypothesis,
) -> @kernel.Constr raise @lib.UserError {
  match b {
    NamedHyp(s) => eclause_evar_with_name(holes, s)
    AnonHyp(n) => {
      let nondeps = holes.filter(hole => !hole.hole_deps)
      // [List.nth nondeps (pred n)]
      let i = n - 1
      match (if i < 0 { None } else { nondeps.nth(i) }) {
        Some(h) => h.hole_evar
        None => @lib.user_err(@lib.str("No such binder."))
      }
    }
  }
}

///|
/// [IncompatibleBinder]
priv suberror EclauseIncompatibleBinder {
  EclauseIncompatibleBinder(
    @kernel.Env,
    @engine.EvarMap,
    @kernel.Constr,
    @kernel.Constr,
    @pretyping.UnificationError,
  )
}

///|
fn init_eclause() -> Unit {
  @lib.CErrors::register_handler(e => {
    match e {
      EclauseIncompatibleBinder(env, sigma, c1, c2, e) =>
        Some(
          @lib.str("Binder already defined with incompatible value:") +
          @lib.spc() +
          @lib.CErrors::print(
            @pretyping.PretypeError(env, sigma, CannotUnify(c1, c2, Some(e))),
          ),
        )
      _ => None
    }
  })
}

///|
fn eclause_define_with_type(
  sigma : @engine.EvarMap,
  env : @kernel.Env,
  ev : @kernel.Constr,
  c : @kernel.Constr,
) -> @engine.EvarMap raise {
  let t = @pretyping.get_type_of(env, sigma, ev)
  let ty = @pretyping.get_type_of(env, sigma, c)
  let j = @kernel.make_judge(c, ty)
  let (sigma, j, _trace) = @pretyping.inh_conv_coerce_to(
    program_mode=false,
    resolve_tc=true,
    env,
    sigma,
    j,
    t,
  )
  match @engine.kind(sigma, ev) {
    Evar(ev, _) => sigma.define_(ev, j.uj_val)
    _ =>
      @pretyping.unify_delay(env, sigma, ev, j.uj_val) catch {
        @pretyping.UnableToUnify(sigma, e) =>
          raise EclauseIncompatibleBinder(env, sigma, ev, j.uj_val, e)
        @lib.LocatedError(_, @pretyping.UnableToUnify(sigma, e)) =>
          raise EclauseIncompatibleBinder(env, sigma, ev, j.uj_val, e)
        e => raise e
      }
  }
}

///|
/// [solve_evar_clause env sigma hyps cl bl] tries to solve the holes
/// contained in [cl] according to the [bl] argument. Assumes that [bl] are
/// well-typed in the environment. The boolean [hyps] is a compatibility flag
/// that allows to consider arguments to be dependent only when they appear
/// in hypotheses and not in the conclusion. This boolean is only used when
/// [bl] is of the form [ImplicitBindings _].
pub fn solve_evar_clause(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  hyp_only : Bool,
  clause : EClause,
  bl : @proofs.Bindings[@kernel.Constr],
) -> @engine.EvarMap raise {
  match bl {
    NoBindings => sigma
    ImplicitBindings(largs) => {
      // [List.fold_left fold [] (List.rev clause.cl_holes)]; [destEvar]
      // raises [DestKO] on a defined hole, as upstream
      let mut holes : @list.List[EClauseHole] = @list.List([])
      for h in clause.cl_holes.rev() {
        if h.hole_deps {
          // Some subsequent term uses the hole
          let (ev, _) = @engine.dest_evar(sigma, h.hole_evar)
          let is_dep = (hole : EClauseHole) => {
            @engine.occur_evar(sigma, ev, hole.hole_type)
          }
          let in_hyp = holes.iter().any(is_dep)
          let in_ccl = @engine.occur_evar(sigma, ev, clause.cl_concl)
          let dep = if hyp_only { in_hyp && !in_ccl } else { in_hyp || in_ccl }
          let h = { ..h, hole_deps: dep, }
          holes = holes.prepend(h)
        } else {
          // The hole does not occur anywhere
          holes = holes.prepend(h)
        }
      }
      let evs = holes.filter_map(h => {
        if h.hole_deps {
          Some(h.hole_evar)
        } else {
          None
        }
      })
      let len = evs.length()
      if len == largs.length() {
        let mut sigma = sigma
        for p in evs.zip(largs) {
          let (ev, arg) = p
          sigma = eclause_define_with_type(sigma, env, ev, arg)
        }
        sigma
      } else {
        error_not_right_number_missing_arguments(len)
      }
    }
    ExplicitBindings(lbind) => {
      check_bindings(lbind)
      let mut sigma = sigma
      for b in lbind {
        let (binder, c) = b.v
        let ev = eclause_evar_of_binder(clause.cl_holes, binder)
        sigma = eclause_define_with_type(sigma, env, ev, c)
      }
      sigma
    }
  }
}

///|
/// [check_evar_clause env sigma sigma' eq_clause]: fails with
/// [RefinerError (UnresolvedBindings ...)] if a dependent hole of the clause
/// is still a fresh undefined evar of [sigma'].
pub fn check_evar_clause(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  sigma2 : @engine.EvarMap,
  eq_clause : EClause,
) -> Unit raise {
  let f = (h : EClauseHole) => {
    if h.hole_deps {
      Some(h.hole_evar_key)
    } else {
      None
    }
  }
  let evs = @sorted_set.SortedSet::from_iter(
    eq_clause.cl_holes.filter_map(f).iter(),
  )
  match check_evar_list(env, sigma2, evs, sigma) {
    Empty => ()
    evkl => {
      let filter = (h : EClauseHole) => {
        if evkl.iter().any(k => k == h.hole_evar_key) {
          Some(h.hole_name)
        } else {
          None
        }
      }
      let bindings = eq_clause.cl_holes.filter_map(filter)
      raise @proofs.RefinerError(env, sigma, UnresolvedBindings(bindings))
    }
  }
}
