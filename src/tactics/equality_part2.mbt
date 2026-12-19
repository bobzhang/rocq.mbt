// Port of tactics/equality.ml, second part (lines 760-1505 of the OCaml
// file): [find_positions], the discriminators and injectors,
// [discr*]/[discriminate], [inj*]/[injection], [dEq], and the
// [intro_decomp_eq] function installed in Tactics.
//
// Deviations:
// * [discriminator] is the private enum [EqDiscriminator]; the exception
//   [DiscrFound] is the private suberror [EqDiscrFound]; the [(_, _) union]
//   result of [find_positions] is the private enum [EqPositions]
//   ([EqDiscr] = [Inl], [EqInj] = [Inr]).
// * The record [equality] is the private struct [EqEquality].
// * [Exit] (in [inject_if_homogenous_dependent_pair]) is the private
//   suberror [EqExit]; [failwith "caught"] (in [build_injrec]) raises the
//   builtin [Failure], caught as in OCaml by [inject_at_positions].
// * [Exninfo] is dropped.
// * [Float64.equal] is [eq_float64_equal] (NaNs are equal, -0 <> +0).
// * [eq_dec_scheme_kind_name] is a [Ref] holding a thunk; its default
//   raises [Failure("eq_dec_scheme undefined")] as upstream.
// * The "Keep Proof Equalities" option is declared in [fn init]; the
//   [KeepEqualities] reference table is [eq_keep_equalities_table].
//   Non-raising closure: its Goptions printer cannot raise, so a
//   [Not_found] of [Nametab.pr_global_env] there aborts.
// * [injConcl flags ?injection_in_context ()] has no unit argument.
// * The warning printer of [injection-missing-eqdep-dec] aborts if
//   [Printer.pr_inductive] raises [Not_found] (it cannot raise upstream
//   for a declared inductive).

///|
/// [discriminator]
priv enum EqDiscriminator {
  DConstruct(@kernel.Constructor, @kernel.Constructor)
  DInt(Int64, Int64)
  DFloat(Double, Double)
  DString(Bytes, Bytes)
}

///|
/// [exception DiscrFound of (constructor * int) list * discriminator]
priv suberror EqDiscrFound {
  EqDiscrFound(@list.List[(@kernel.Constructor, Int32)], EqDiscriminator)
}

///|
/// Result of [find_positions] ([Inl] / [Inr]).
priv enum EqPositions {
  EqDiscr(@list.List[(@kernel.Constructor, Int32)], EqDiscriminator)
  EqInj(
    @list.List[
      (@list.List[(@kernel.Constructor, Int32)], @kernel.Constr, @kernel.Constr),
    ],
  )
}

///|
let eq_keep_proof_equalities_for_injection : Ref[Bool] = Ref(false)

///|
fn init_equality_part2_1() -> Unit {
  @library.declare_bool_option({
    optstage: Interp,
    optdepr: None,
    optkey: ["Keep", "Proof", "Equalities"],
    optread: () => eq_keep_proof_equalities_for_injection.val,
    optwrite: b => eq_keep_proof_equalities_for_injection.val = b,
  }) catch {
    e =>
      abort(
        "Equality: cannot declare option: " +
        @lib.string_of_ppcmds(@lib.CErrors::print(e)),
      )
  }
}

///|
fn eq_keep_proof_equalities(flags : InjFlags?) -> Bool {
  match flags {
    None => eq_keep_proof_equalities_for_injection.val
    Some(flags) => flags.keep_proof_equalities
  }
}

///|
fn eq_keep_equalities_printer(ind : @kernel.Inductive) -> @lib.Pp {
  @library.Nametab::pr_global_env(@sorted_set.SortedSet::empty(), IndRef(ind)) catch {
    _ => abort("Not_found: Equality.KeepEqualities.printer")
  }
}

///|
/// [KeepEqualitiesTable = Goptions.MakeRefTable(KeepEqualities)]
let eq_keep_equalities_table : @library.Table[@kernel.Inductive] = @library.make_ref_table({
    encode: (_env, r) => @library.Nametab::global_inductive(r),
    subst: (subst, obj) => @kernel.subst_ind(subst, obj),
    check_local: (_, _) => (),
    discharge: i => i,
    printer: eq_keep_equalities_printer,
    key: ["Keep", "Equalities"],
    title: "Prop-valued inductive types for which injection keeps equality proofs",
    member_message: (ind, b) => {
      let b = if b { @lib.mt() } else { @lib.str("not ") }
      @lib.str("Equality proofs over ") +
      eq_keep_equalities_printer(ind) +
      @lib.str(" are ") +
      b +
      @lib.str("kept by injection")
    },
  },
)

///|
/// [set_keep_equality locality ind b]
pub fn set_keep_equality(
  local_ : @library.Locality,
  ind : @kernel.Inductive,
  b : Bool,
) -> Unit raise {
  eq_keep_equalities_table.set(local_, ind, b)
}

///|
/// Take an index in an instance of a context and returns its index wrt to
/// the full context (e.g. 2 in [x:A;y:=b;z:C] is 3, i.e. a reference to z)
fn eq_adjust_rel_to_rel_context(sign : @kernel.RelContext, n : Int32) -> Int32 {
  // [aux] recurses to the oldest declaration first
  let mut n1 = 0
  let mut p = n
  for d in sign.oldest_first() {
    match d {
      LocalAssum(_) => n1 = n1 + 1
      LocalDef(_) => {
        if n1 < p {
          p = p + 1
        }
        n1 = n1 + 1
      }
    }
  }
  p
}

///|
/// [keep_proofs] is relevant for types in Prop with elimination in Type.
/// In particular, it is relevant for injection but not for discriminate.
fn eq_keep_head_inductive(sigma : @engine.EvarMap, c : @kernel.Constr) -> Bool {
  // Note that we do not weak-head normalize c before checking it is an
  // applied inductive, because [get_sort_of] did not use to either.
  // As a matter of fact, if it reduces to an applied template inductive
  // type but is not syntactically equal to it, it will fail to project.
  let (_, hd) = @engine.decompose_prod_e(sigma, c)
  let (hd, _) = @engine.decompose_app_e(sigma, hd)
  match @engine.kind(sigma, hd) {
    Ind(ind, _) => eq_keep_equalities_table.active(ind)
    _ => false
  }
}

///|
fn eq_float64_equal(f1 : Double, f2 : Double) -> Bool {
  if f1 == f2 {
    f1 != 0.0 || @kernel.float64_sign(f1) == @kernel.float64_sign(f2)
  } else {
    @kernel.float64_is_nan(f1) && @kernel.float64_is_nan(f2)
  }
}

///|
fn eq_find_positions(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  keep_proofs~ : Bool,
  no_discr~ : Bool,
  eqsort~ : @kernel.Sort,
  goalsort~ : @kernel.Sort,
  t1 : @kernel.Constr,
  t2 : @kernel.Constr,
) -> EqPositions raise {
  let project = (
    env : @kernel.Env,
    posn : @list.List[(@kernel.Constructor, Int32)],
    allowed_elim : Bool,
    t1 : @kernel.Constr,
    t2 : @kernel.Constr,
  ) => {
    let ty1 = @pretyping.get_type_of(env, sigma, t1)
    let keep = if eq_keep_head_inductive(sigma, ty1) {
      true
    } else {
      let s = @pretyping.get_sort_quality_of(env, sigma, ty1)
      (keep_proofs || s != QConstant(QProp)) &&
      s != QConstant(QSProp) &&
      allowed_elim
    }
    if keep {
      @list.List([(posn.rev(), t1, t2)])
    } else {
      @list.List([])
    }
  }
  let false_ref = @library.dest_ind_ref(@library.lib_ref("core.False.type"))
  let eqqual = @engine.ESorts::kind(sigma, eqsort).quality()
  let goalsort = @engine.ESorts::kind(sigma, goalsort)
  let false_inst : @kernel.Instance = { quals: [eqqual], univs: [], }
  // the steps of [findrec] (see there), given [findrec]
  fn findrec_step(
    findrec : (
      @list.List[(@kernel.Constructor, Int32)],
      @kernel.Quality,
      @kernel.Constr,
      @kernel.Constr,
    ) -> @list.List[
      (@list.List[(@kernel.Constructor, Int32)], @kernel.Constr, @kernel.Constr),
    ] raise,
    posn : @list.List[(@kernel.Constructor, Int32)],
    s : @kernel.Quality,
    t1 : @kernel.Constr,
    t2 : @kernel.Constr,
  ) -> EqFindStep raise {
    let (hd1, args1) = @pretyping.whd_all_stack(env, sigma, t1)
    let (hd2, args2) = @pretyping.whd_all_stack(env, sigma, t2)
    let ty1 = @pretyping.get_type_of(env, sigma, t1)
    let s1 = @pretyping.get_sort_quality_of(env, sigma, ty1)
    let g = sigma.elim_graph()
    let allowed_elim_on_sort = g.eliminates_to(s, s1)
    match (@engine.kind(sigma, hd1), @engine.kind(sigma, hd2)) {
      (Construct(sp1, u1), Construct(sp2, _)) if args1.length() ==
        @pretyping.constructor_nallargs(env, sp1) => {
        let ind1 = sp1.ind
        let i1 = sp1.idx
        let mind_specif = @kernel.lookup_mind_specif(env, ind1)
        let (mib, mip) = mind_specif
        let false_mind_specif = @kernel.lookup_mind_specif(env, false_ref)
        let ind_allowed_elim = @kernel.is_allowed_elimination(
          env,
          mind_specif,
          @engine.EInstance::kind(sigma, u1),
          @kernel.type1_sort,
        )
        let eq_allowed_elim = @kernel.is_allowed_elimination(
          env, false_mind_specif, false_inst, goalsort,
        )
        // both sides are fully applied constructors, so either we descend,
        // or we can discriminate here.
        if sp1 == sp2 && allowed_elim_on_sort {
          let nparams = @pretyping.inductive_nparams(env, ind1)
          let args1 = args1.to_array()
          let args2 = args2.to_array()
          guard nparams <= args1.length() && nparams <= args2.length() else {
            raise Failure("List.chop")
          }
          let params1 = @list.List(args1[0:nparams].to_owned())
          let rargs1 = args1[nparams:].to_owned()
          let rargs2 = args2[nparams:].to_owned()
          guard rargs1.length() == rargs2.length() else {
            raise @clib.InvalidArgument("List.map2_i")
          }
          let ctxt = @pretyping.get_constructor(
              (ind1, u1),
              mib,
              mip,
              params1,
              i1,
            ).cs_args
          let adjust = (i : Int32) => {
            eq_adjust_rel_to_rel_context(ctxt, i + 1) - 1
          }
          let n = rargs1.length()
          if n == 0 {
            return EqFindDone(@list.List([]))
          }
          let res = []
          for i in 0..<(n - 1) {
            res.push(
              findrec(posn.prepend((sp1, adjust(i))), s1, rargs1[i], rargs2[i]),
            )
          }
          // the last argument: by the loop of [findrec]
          EqFindLast(
            res.fold(init=@list.List([]), (acc, l) => acc.concat(l)),
            posn.prepend((sp1, adjust(n - 1))),
            s1,
            rargs1[n - 1],
            rargs2[n - 1],
          )
        } else if ind_allowed_elim &&
          eq_allowed_elim &&
          allowed_elim_on_sort &&
          !no_discr {
          // see build_discriminator
          raise EqDiscrFound(posn.rev(), DConstruct(sp1, sp2))
        } else {
          // if we cannot eliminate to Type, we cannot discriminate but we
          // may still try to project
          EqFindDone(
            project(
              env,
              posn,
              allowed_elim_on_sort,
              @engine.applist(hd1, args1),
              @engine.applist(hd2, args2),
            ),
          )
        }
      }
      (Int(i1), Int(i2)) =>
        if @kernel.uint63_equal(i1, i2) {
          EqFindDone(@list.List([]))
        } else {
          raise EqDiscrFound(posn.rev(), DInt(i1, i2))
        }
      (Float(f1), Float(f2)) =>
        if eq_float64_equal(f1, f2) {
          EqFindDone(@list.List([]))
        } else {
          raise EqDiscrFound(posn.rev(), DFloat(f1, f2))
        }
      (String(s1), String(s2)) =>
        if @kernel.pstring_equal(s1, s2) {
          EqFindDone(@list.List([]))
        } else {
          raise EqDiscrFound(posn.rev(), DString(s1, s2))
        }
      _ => {
        let t1_0 = @engine.applist(hd1, args1)
        let t2_0 = @engine.applist(hd2, args2)
        if @pretyping.is_conv(env, sigma, t1_0, t2_0) {
          EqFindDone(@list.List([]))
        } else {
          EqFindDone(project(env, posn, allowed_elim_on_sort, t1_0, t2_0))
        }
      }
    }
  }

  // Not as upstream, which recurses into every argument of two applications
  // of the same constructor: the last ones are compared by a loop, so that
  // deep terms do not exhaust a small stack (a browser's); the steps are the
  // same, in the same order, and so are the positions found.
  fn findrec(
    posn : @list.List[(@kernel.Constructor, Int32)],
    s : @kernel.Quality,
    t1 : @kernel.Constr,
    t2 : @kernel.Constr,
  ) -> @list.List[
    (@list.List[(@kernel.Constructor, Int32)], @kernel.Constr, @kernel.Constr),
  ] raise {
    let prefixes : Array[
      @list.List[
        (
          @list.List[(@kernel.Constructor, Int32)],
          @kernel.Constr,
          @kernel.Constr,
        ),
      ],
    ] = []
    let last = for posn = posn, s = s, t1 = t1, t2 = t2 {
      match findrec_step(findrec, posn, s, t1, t2) {
        EqFindDone(l) => break l
        EqFindLast(pre, posn, s, t1, t2) => {
          prefixes.push(pre)
          continue posn, s, t1, t2
        }
      }
    }
    let mut r = last
    for i = prefixes.length() - 1; i >= 0; i = i - 1 {
      r = prefixes[i].concat(r)
    }
    r
  }

  try {
    let ty1 = @pretyping.get_type_of(env, sigma, t1)
    let s = @pretyping.get_sort_quality_of(env, sigma, ty1)
    EqInj(findrec(@list.List([]), s, t1, t2))
  } catch {
    EqDiscrFound(path, d) => EqDiscr(path, d)
    e => raise e
  }
}

///|
/// A step of [findrec]: its result; or, for two applications of the same
/// constructor, the positions of the arguments but the last one and the
/// last ones to compare (with their position and sort).
priv enum EqFindStep {
  EqFindDone(
    @list.List[
      (@list.List[(@kernel.Constructor, Int32)], @kernel.Constr, @kernel.Constr),
    ],
  )
  EqFindLast(
    @list.List[
      (@list.List[(@kernel.Constructor, Int32)], @kernel.Constr, @kernel.Constr),
    ],
    @list.List[(@kernel.Constructor, Int32)],
    @kernel.Quality,
    @kernel.Constr,
    @kernel.Constr,
  )
}

///|
fn eq_use_keep_proofs(b : Bool?) -> Bool {
  match b {
    None => eq_keep_proof_equalities_for_injection.val
    Some(b) => b
  }
}

// Once we have found a position, we need to project down to it. If we are
// discriminating, then we need to produce False on one of the branches of
// the discriminator, and True on the other one. So the result type of the
// case-expressions is always Prop.
//
// If we are injecting, then we need to discover the result-type. This can
// be difficult, since the type of the two terms at the injection-position
// can be different, and we need to find a dependent sigma-type which
// generalizes them both. (See the OCaml sources for the full explanation.)

///|
/// [descend_then env sigma head dirn] returns the number of products
/// introduced, and the environment which is active, in the body of the
/// case-branch given by [dirn], along with a continuation, which expects to
/// be fed: (1) the value of the body of the branch given by [dirn], (2) the
/// default-value, (3) the type of the default-value, which must also be the
/// type of the body of the [dirn] branch; the continuation then constructs
/// the case-split.
fn eq_descend_then(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  head : @kernel.Constr,
  dirn : Int32,
) -> (
  Int32,
  @kernel.Env,
  (@engine.EvarMap, @kernel.Constr, (@kernel.Constr, @kernel.Constr)) -> @kernel.Constr raise,
) raise {
  let indt = match
    @pretyping.find_rectype(
      env,
      sigma,
      @pretyping.get_type_of(env, sigma, head),
    ) {
    Some(indt) => indt
    None =>
      @lib.user_err(
        @lib.str(
          "Cannot project on an inductive type derived from a dependency.",
        ),
      )
  }
  let IndType(indf, _) = indt
  let ((ind, _), _) = @pretyping.dest_ind_family(indf)
  @pretyping.check_privacy(env, ind)
  let (_, mip) = @kernel.lookup_mind_specif(env, ind)
  let cstr = @pretyping.get_constructors(env, indf)
  let dirn_nlams = cstr[dirn - 1].cs_nargs
  let dirn_env = @engine.push_rel_context(cstr[dirn - 1].cs_args, env)
  (
    dirn_nlams,
    dirn_env,
    (sigma, dirnval, dr) => {
      let (dfltval, resty) = dr
      let deparsign = @pretyping.make_arity_signature(env, sigma, true, indf)
      let p = @engine.it_mk_lambda_or_letin_e(
        @kernel.lift(mip.mind_nrealargs + 1, resty),
        deparsign,
      )
      let build_branch = (i : Int32) => {
        let result = if i == dirn { dirnval } else { dfltval }
        let cs_args = cstr[i - 1].cs_args
        let args = @engine.name_context(env, sigma, cs_args)
        @engine.it_mk_lambda_or_letin_e(result, args)
      }
      let brl = Array::makei(mip.mind_consnames.length(), i => {
        build_branch(i + 1)
      })
      let rci = @engine.ERelevance::relevant() // TODO relevance
      let ci = @pretyping.make_case_info(env, ind, MatchStyle)
      @pretyping.make_case_or_project(env, sigma, indt, ci, (p, rci), head, brl)
    },
  )
}

// Now we need to construct the discriminator, given a discriminable
// position. This boils down to:
//
// (1) If the position is directly beneath us, then we need to do a
// case-split, with result-type Prop, and stick True and False into the
// branches, as is convenient.
//
// (2) If the position is not directly beneath us, then we need to call
// descend_then, to descend one step, and then recursively construct the
// discriminator.

///|
fn eq_build_rocq_false() -> @engine.Tactic[@kernel.Constr] raise {
  pf_constr_of_global(@library.lib_ref("core.False.type"))
}

///|
fn eq_build_rocq_true() -> @engine.Tactic[@kernel.Constr] raise {
  pf_constr_of_global(@library.lib_ref("core.True.type"))
}

///|
fn eq_build_rocq_I() -> @engine.Tactic[@kernel.Constr] raise {
  pf_constr_of_global(@library.lib_ref("core.True.I"))
}

///|
fn eq_build_discriminator(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  true_0 : @kernel.Constr,
  false_0 : (@kernel.Constr, @kernel.Constr),
  pos : EqDiscriminator,
  c : @kernel.Constr,
  path : @list.List[(@kernel.Constructor, Int32)],
) -> @kernel.Constr raise {
  // Not as upstream, which recurses once per constructor of the path: a
  // loop descends along it and the continuations are applied afterwards,
  // from the innermost one, so that deep positions (in unary numbers,
  // lists) do not exhaust a small stack (a browser's)
  let konts = []
  let base = for env = env, c = c, path = path {
    match path {
      More(({ idx: cnum, .. }, argnum), tail=l) => {
        let (cnum_nlams, cnum_env, kont) = eq_descend_then(env, sigma, c, cnum)
        konts.push(kont)
        continue cnum_env, @engine.mk_rel(cnum_nlams - argnum), l
      }
      Empty =>
        break eq_build_discriminator_node(
          env, sigma, true_0, false_0, pos, c, path,
        )
    }
  }
  let mut r = base
  for i = konts.length() - 1; i >= 0; i = i - 1 {
    r = konts[i](sigma, r, false_0)
  }
  r
}

///|
/// The steps of [eq_build_discriminator] (see there).
fn eq_build_discriminator_node(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  true_0 : @kernel.Constr,
  false_0 : (@kernel.Constr, @kernel.Constr),
  pos : EqDiscriminator,
  c : @kernel.Constr,
  path : @list.List[(@kernel.Constructor, Int32)],
) -> @kernel.Constr raise {
  match path {
    Empty =>
      match pos {
        DConstruct({ idx: dirn, .. }, _) => {
          let cty = @pretyping.get_type_of(env, sigma, c)
          @pretyping.make_selector(
            env,
            sigma,
            pos=dirn,
            special=true_0,
            default=false_0.0,
            c,
            cty,
          )
        }
        DInt(i, _) => {
          let inteq = @library.lib_ref("num.int63.eqb")
          // ints ought to be monomorphic
          let inteq = @engine.mk_ref_e(inteq, @engine.EInstance::empty())
          let c = @kernel.mk_app(inteq, [@kernel.Constr::Int(i), c])
          let cty = @pretyping.get_type_of(env, sigma, c)
          @pretyping.make_selector(
            env,
            sigma,
            pos=1,
            special=true_0,
            default=false_0.0,
            c,
            cty,
          )
        }
        DFloat(f, _) => {
          let floateq = @library.lib_ref("num.float.leibniz.eqb")
          // ints ought to be monomorphic
          let floateq = @engine.mk_ref_e(floateq, @engine.EInstance::empty())
          let c = @kernel.mk_app(floateq, [@kernel.Constr::Float(f), c])
          let cty = @pretyping.get_type_of(env, sigma, c)
          @pretyping.make_selector(
            env,
            sigma,
            pos=1,
            special=true_0,
            default=false_0.0,
            c,
            cty,
          )
        }
        DString(s, _) => {
          let streq = @library.lib_ref("strings.pstring.eqb")
          // strings ought to be monomorphic
          let streq = @engine.mk_ref_e(streq, @engine.EInstance::empty())
          let c = @kernel.mk_app(streq, [@kernel.Constr::String(s), c])
          let cty = @pretyping.get_type_of(env, sigma, c)
          @pretyping.make_selector(
            env,
            sigma,
            pos=1,
            special=true_0,
            default=false_0.0,
            c,
            cty,
          )
        }
      }
    More(({ idx: cnum, .. }, argnum), tail=l) => {
      let (cnum_nlams, cnum_env, kont) = eq_descend_then(env, sigma, c, cnum)
      let newc = @engine.mk_rel(cnum_nlams - argnum)
      let subval = eq_build_discriminator(
        cnum_env, sigma, true_0, false_0, pos, newc, l,
      )
      kont(sigma, subval, false_0)
    }
  }
}

// Note: discrimination could be more clever: if some elimination is not
// allowed because of a large impredicative constructor in the path (see
// allowed_sorts in find_positions), the positions could still be
// discrimated by projecting first instead of putting the discrimination
// combinator inside the projecting combinator. Example of relevant
// situation:
//
//   Inductive t:Set := c : forall A:Set, A -> nat -> t.
//   Goal ~ c _ 0 0 = c _ 0 1. intro. discriminate H.

///|
fn eq_gen_absurdity(id : String) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let hyp_typ = @proofs.pf_get_hyp_typ(id, gl)
    if is_empty_type(env, sigma, hyp_typ) {
      simplest_elim(@engine.mk_var(id))
    } else {
      tcl_zeromsg(@lib.str("Not the negation of an equality."))
    }
  })
}

///|
/// Precondition: eq is leibniz equality.
///
/// returns ((eq_elim t t1 P i t2), absurd_term) where P=[e:t]discriminator
/// absurd_term=False
fn eq_ind_scheme_of_eq(
  lbeq : @library.RocqEqData,
  to_kind : @engine.QualityOrSet,
) -> @engine.Tactic[@kernel.GlobRef] raise {
  // use ind rather than case by compatibility
  let kind = elim_scheme(dep=false, to_kind~)
  let ind = @library.dest_ind_ref(lbeq.eq)
  @engine.tcl_bind(eq_find_scheme(Minimality(to_kind), kind, ind), c => {
    @engine.tcl_unit(c)
  })
}

///|
fn eq_discrimination_pf(
  e : String,
  eq_data : (
    @kernel.Constr,
    @kernel.GlobRef,
    @kernel.Sort,
    (@kernel.Constr, @kernel.Constr, @kernel.Constr),
  ),
  discriminator : @kernel.Constr,
  p_sort : @kernel.Sort,
) -> @engine.Tactic[@kernel.Constr] raise {
  let (eq, _, s, (t, t1, t2)) = eq_data
  @engine.tcl_bind(eq_build_rocq_I(), i => {
    @engine.Goal::enter_one(gl => {
      let env = gl.env()
      let sigma = gl.sigma()
      let ((sigma, c), _) = lookup_eq_eliminator_with_error(
        env,
        sigma,
        eq,
        dep=false,
        inccl=true,
        l2r=false,
        e_sort=s,
        c_sort=@pretyping.get_sort_of(env, sigma, t),
        p_sort~,
      )
      @engine.tcl_bind(
        @engine.tcl_then(
          @engine.PvUnsafe::tcl_evars(sigma),
          @engine.tcl_unit(c),
        ),
        eq_elim => {
          @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
            let term = @engine.applist(
              eq_elim,
              @list.List([
                t,
                t1,
                @engine.mk_named_lambda(
                  sigma,
                  e,
                  @engine.ERelevance::relevant(),
                  t,
                  discriminator,
                ),
                i,
                t2,
              ]),
            )
            let (sigma, _) = @pretyping.solve_evars(env, sigma, term)
            @engine.tcl_bind(@engine.PvUnsafe::tcl_evars(sigma), _ => {
              @engine.tcl_unit(term)
            })
          })
        },
      )
    })
  })
}

///|
/// [equality]
priv struct EqEquality {
  /// equality data + A : Type, t1 : A, t2 : A
  eq_data : (
    @kernel.Constr,
    @kernel.GlobRef,
    @kernel.Sort,
    (@kernel.Constr, @kernel.Constr, @kernel.Constr),
  )
  /// term [M : R A t1 t2] where [R] is the equality from above
  eq_term : @kernel.Constr
  /// List of implicit hypotheses on which the data above depends.
  eq_evar : @list.List[(Int32, @engine.Store)]
}

///|
let eq_baseid : String = "e"

///|
fn eq_discr_positions(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  eq : EqEquality,
  cpath : @list.List[(@kernel.Constructor, Int32)],
  dirn : EqDiscriminator,
) -> @engine.Tactic[Unit] raise {
  let eq_data = eq.eq_data
  let (_, _, _, (t, _, _)) = eq_data
  let v = eq.eq_term
  let evs = eq.eq_evar
  @engine.tcl_bind(eq_build_rocq_true(), true_0 => {
    @engine.tcl_bind(eq_build_rocq_false(), false_0 => {
      let false_ty = @pretyping.get_type_of(env, sigma, false_0)
      let false_kind = @pretyping.get_sort_of(env, sigma, false_0)
      let e = @engine.next_ident_away(eq_baseid, @engine.vars_of_env(env))
      let e_env = @engine.push_named(
        ProofVar,
        NLocalAssum(e, @engine.ERelevance::relevant(), t),
        env,
      )
      let discriminator = @engine.tcl_unit(
        eq_build_discriminator(
          e_env,
          sigma,
          true_0,
          (false_0, false_ty),
          dirn,
          @engine.mk_var(e),
          cpath,
        ),
      ) catch {
        @lib.UserError(_, _) as ex => @engine.tcl_zero(ex)
        ex => raise ex
      }
      @engine.tcl_bind(discriminator, discriminator => {
        @engine.tcl_bind(
          eq_discrimination_pf(e, eq_data, discriminator, false_kind),
          pf => {
            let pf = @kernel.mk_app(pf, [v])
            tcl_thens(
              assert_after(Anonymous, false_0),
              @list.List([
                on_last_hyp_id(id => eq_gen_absurdity(id)),
                @engine.tcl_then(
                  exact_check(pf),
                  @engine.PvUnsafe::tcl_newgoals(evs),
                ),
              ]),
            )
          },
        )
      })
    })
  })
}

///|
fn eq_discr_eq(eq : EqEquality) -> @engine.Tactic[Unit] {
  let (_, _, s, (_, t1, t2)) = eq.eq_data
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let goalsort = @pretyping.get_sort_of(env, sigma, gl.concl())
    match
      eq_find_positions(
        env,
        sigma,
        keep_proofs=false,
        no_discr=false,
        eqsort=s,
        goalsort~,
        t1,
        t2,
      ) {
      EqInj(_) => tcl_zeromsg(@lib.str("Not a discriminable equality."))
      EqDiscr(cpath, discr) => eq_discr_positions(env, sigma, eq, cpath, discr)
    }
  })
}

///|
fn eq_make_clause(
  with_evars : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
  lbindc : @proofs.Bindings[@kernel.Constr],
) -> (@engine.EvarMap, EClause) raise {
  let (sigma1, eq_clause) = make_evar_clause(env, sigma, t)
  let sigma1 = solve_evar_clause(env, sigma1, false, eq_clause, lbindc)
  if !with_evars {
    check_evar_clause(env, sigma, sigma1, eq_clause)
  }
  (sigma1, eq_clause)
}

///|
fn eq_on_equality(
  with_evars : Bool,
  tac : (EqEquality) -> @engine.Tactic[Unit] raise,
  cb : (@kernel.Constr, @proofs.Bindings[@kernel.Constr]),
) -> @engine.Tactic[Unit] {
  let (c, lbindc) = cb
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let state = gl.state()
    let t = @pretyping.get_type_of(env, sigma, c)
    let s = @pretyping.get_sort_of(env, sigma, t)
    let t1 = @pretyping.reduce_to_quantified_ind(env, sigma, t).1 catch {
        @lib.UserError(_, _) => t
        e => raise e
      }
    let (sigma, eq_clause) = eq_make_clause(with_evars, env, sigma, t1, lbindc)
    let filter = (h : EClauseHole) => {
      if h.hole_deps {
        None
      } else {
        try {
          let (ev, _) = @engine.dest_evar(sigma, h.hole_evar)
          Some(@engine.goal_with_state(ev, state))
        } catch {
          _ => None
        }
      }
    }
    let goals = @list.List(
      eq_clause.cl_holes.iter().filter_map(filter).collect(),
    )
    let cl_args = eq_clause.cl_holes.iter().map(h => h.hole_evar).collect()
    let (eq, u, eq_args) = find_this_eq_data_decompose(
      env,
      sigma,
      eq_clause.cl_concl,
    )
    let eq_ind = @library.dest_ind_ref(eq.eq)
    let eq = {
      eq_data: (@engine.mk_ind_u(eq_ind, u), eq.congr, s, eq_args),
      eq_term: @kernel.mk_app(c, cl_args),
      eq_evar: goals,
    }
    @engine.tcl_then(@engine.PvUnsafe::tcl_evars(sigma), tac(eq))
  })
}

///|
fn eq_on_negated_equality(
  with_evars : Bool,
  tac : (EqEquality) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let ccl = gl.concl()
    let env = gl.env()
    match @engine.kind(sigma, @pretyping.hnf_constr0(env, sigma, ccl)) {
      Prod(na, t, u) => {
        let u = @pretyping.nf_betaiota(
          @engine.push_rel_assum((na, t), env),
          sigma,
          u,
        )
        if is_empty_type(env, sigma, u) {
          tcl_then(
            introf(),
            on_last_hyp_id(id => {
              eq_on_equality(with_evars, tac, (@engine.mk_var(id), NoBindings))
            }),
          )
        } else {
          tcl_zeromsg(@lib.str("Not a negated primitive equality."))
        }
      }
      _ => tcl_zeromsg(@lib.str("Not a negated primitive equality."))
    }
  })
}

///|
fn eq_discr_simple_clause(
  with_evars : Bool,
  cls : String?,
) -> @engine.Tactic[Unit] {
  match cls {
    None => eq_on_negated_equality(with_evars, eq => eq_discr_eq(eq))
    Some(id) =>
      eq_on_equality(
        with_evars,
        eq => eq_discr_eq(eq),
        (@engine.mk_var(id), NoBindings),
      )
  }
}

///|
/// [discr with_evars (c, lbindc)]
pub fn discr(
  with_evars : Bool,
  cb : (@kernel.Constr, @proofs.Bindings[@kernel.Constr]),
) -> @engine.Tactic[Unit] {
  eq_on_equality(with_evars, eq => eq_discr_eq(eq), cb)
}

///|
fn eq_discr_clause(
  with_evars : Bool,
  cl : @pretyping.Clause,
) -> @engine.Tactic[Unit] {
  on_clause(cls => eq_discr_simple_clause(with_evars, cls), cl)
}

///|
/// [discrEverywhere with_evars]
pub fn discr_everywhere(with_evars : Bool) -> @engine.Tactic[Unit] {
  tcl_then(
    @engine.tcl_unit(()),
    // Delay the interpretation of side-effect
    tcl_then(
      tcl_repeat(introf()),
      try_all_hyps(id => {
        tcl_complete(discr(with_evars, (@engine.mk_var(id), NoBindings)))
      }),
    ),
  )
}

///|
/// [discr_tac with_evars arg]
pub fn discr_tac(
  with_evars : Bool,
  arg : DestructionArg[(@kernel.Constr, @proofs.Bindings[@kernel.Constr])]?,
) -> @engine.Tactic[Unit] raise {
  match arg {
    None => discr_everywhere(with_evars)
    Some(c) => on_induction_arg((_clear_flag, cb) => discr(with_evars, cb), c)
  }
}

///|
/// [discrConcl]
pub fn discr_concl() -> @engine.Tactic[Unit] {
  eq_discr_clause(false, @pretyping.on_concl())
}

///|
/// [discrHyp id]
pub fn discr_hyp(id : String) -> @engine.Tactic[Unit] {
  eq_discr_clause(false, @pretyping.on_hyp(id))
}

// The problem is to build a destructor (a generalization of the
// predecessor) which, when applied to a term made of constructors (say
// [Ci(e1,Cj(e2,Ck(...,term,...),...),...)]), returns a given subterm of the
// term (say [term]). If [term] has dependencies in the [e1], [e2], etc, the
// destructor encapsulates them into a dependent tuple built by
// [make_iterated_tuple] (see the OCaml sources for the full explanation).

///|
fn eq_build_injrec(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  default_ : @kernel.Constr,
  c : @kernel.Constr,
  path : @list.List[(@kernel.Constructor, Int32)],
) -> (@engine.EvarMap, (@kernel.Constr, @kernel.Constr, @kernel.Constr)) raise {
  // Not as upstream, which recurses once per constructor of the path: a
  // loop descends along it and the continuations are applied afterwards,
  // from the innermost one, so that deep positions (in unary numbers,
  // lists) do not exhaust a small stack (a browser's). A user error below a
  // constructor of the path is a failure, as upstream.
  if path is Empty {
    return eq_build_injrec_node(env, sigma, default_, c, path)
  }
  try {
    let konts = []
    let (sigma, (subval, tuplety, dfltval)) = for env = env, c = c, path = path {
      match path {
        More(({ idx: cnum, .. }, argnum), tail=l) => {
          let (cnum_nlams, cnum_env, kont) = eq_descend_then(
            env, sigma, c, cnum,
          )
          konts.push(kont)
          continue cnum_env, @engine.mk_rel(cnum_nlams - argnum), l
        }
        Empty => break eq_build_injrec_node(env, sigma, default_, c, path)
      }
    }
    let mut res = subval
    for i = konts.length() - 1; i >= 0; i = i - 1 {
      res = konts[i](sigma, res, (dfltval, tuplety))
    }
    (sigma, (res, tuplety, dfltval))
  } catch {
    @lib.UserError(_, _) => raise Failure("caught")
    e => raise e
  }
}

///|
/// The steps of [eq_build_injrec] (see there).
fn eq_build_injrec_node(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  default_ : @kernel.Constr,
  c : @kernel.Constr,
  path : @list.List[(@kernel.Constructor, Int32)],
) -> (@engine.EvarMap, (@kernel.Constr, @kernel.Constr, @kernel.Constr)) raise {
  match path {
    Empty => {
      let cty = @pretyping.get_type_of(env, sigma, c)
      let (sigma, tele, dfltval) = @pretyping.make_iterated_tuple(
        env,
        sigma,
        default=default_,
        c,
        cty,
      )
      (sigma, (tele.telescope_value, tele.telescope_type, dfltval))
    }
    More(({ idx: cnum, .. }, argnum), tail=l) =>
      try {
        let (cnum_nlams, cnum_env, kont) = eq_descend_then(env, sigma, c, cnum)
        let newc = @engine.mk_rel(cnum_nlams - argnum)
        let (sigma, (subval, tuplety, dfltval)) = eq_build_injrec(
          cnum_env, sigma, default_, newc, l,
        )
        let res = kont(sigma, subval, (dfltval, tuplety))
        (sigma, (res, tuplety, dfltval))
      } catch {
        @lib.UserError(_, _) => raise Failure("caught")
        e => raise e
      }
  }
}

///|
fn eq_build_injector(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  dflt : @kernel.Constr,
  c : @kernel.Constr,
  cpath : @list.List[(@kernel.Constructor, Int32)],
) -> (@engine.EvarMap, (@kernel.Constr, @kernel.Constr)) raise {
  let (sigma, (injcode, resty, _)) = eq_build_injrec(env, sigma, dflt, c, cpath)
  (sigma, (injcode, resty))
}

///|
let eq_dec_scheme_kind_name : Ref[() -> SchemeKind[Mutual] raise] = Ref(() => {
  raise Failure("eq_dec_scheme undefined")
})

///|
/// [set_eq_dec_scheme_kind k]
pub fn set_eq_dec_scheme_kind(k : SchemeKind[Mutual]) -> Unit {
  eq_dec_scheme_kind_name.val = () => k
}

///|
let eq_warn_inject_no_eqdep_dec : @lib.WarnMsg[(@kernel.Env, @kernel.Inductive)] = @lib.CWarnings::create(
  name="injection-missing-eqdep-dec",
  category=@lib.CoreCategories::tactics(),
  x => {
    let (env, ind) = x
    let pr_ind = @printing.pr_inductive(env, ind) catch {
      _ => abort("Not_found: Equality.warn_inject_no_eqdep_dec")
    }
    @lib.str("The equality scheme for") +
    @lib.spc() +
    pr_ind +
    @lib.spc() +
    @lib.str(
      "could not be used as Stdlib.Logic.Eqdep_dec has not been required.",
    )
  },
)

///|
/// OCaml's [Exit].
priv suberror EqExit

///|
fn eq_inject_if_homogenous_dependent_pair(
  ty : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    try {
      let env = gl.env()
      let sigma = gl.sigma()
      let (_, _, (t, t1, t2)) = find_this_eq_data_decompose(env, sigma, ty)
      // fetch the informations of the pair
      let sigTconstr = @library.lib_ref("core.sigT.type")
      let existTconstr = @library.lib_ref("core.sigT.intro")
      // check whether the equality deals with dep pairs or not
      let eqTypeDest = @engine.decompose_app_e(sigma, t).0
      if !@engine.is_ref_x(env, sigma, sigTconstr, eqTypeDest) {
        raise EqExit
      }
      let (hd1, ar1) = @engine.decompose_app_e(sigma, t1)
      let (hd2, ar2) = @engine.decompose_app_e(sigma, t2)
      if !@engine.is_ref_x(env, sigma, existTconstr, hd1) {
        raise EqExit
      }
      if !@engine.is_ref_x(env, sigma, existTconstr, hd2) {
        raise EqExit
      }
      let ind = match @pretyping.find_mrectype(env, sigma, ar1[0]) {
        Some(((ind, _), _)) => ind
        None => raise EqExit
      }
      // check if the user has declared the dec principle
      // and compare the fst arguments of the dep pair
      // Note: should work even if not an inductive type, but the table only
      // knows inductive types
      if !(lookup_scheme((eq_dec_scheme_kind_name.val)(), ind) is Some(_) &&
        @pretyping.is_conv(env, sigma, ar1[2], ar2[2])) {
        raise EqExit
      }
      let inj2 = match @library.lib_ref_opt("core.eqdep_dec.inj_pair2") {
        None => {
          eq_warn_inject_no_eqdep_dec.warn((env, ind))
          raise EqExit
        }
        Some(v) => v
      }
      let new_eq_args = [
        @pretyping.get_type_of(env, sigma, ar1[3]),
        ar1[3],
        ar2[3],
      ]
      @engine.tcl_bind(
        eq_find_scheme(Equality, (eq_dec_scheme_kind_name.val)(), ind),
        c => {
          let (_, c) = sigma.fresh_global(env, c)
          // cut with the good equality and prove the requested goal
          tcl_thenlist(
            @list.List([
              intro(),
              on_last_hyp(hyp => {
                @engine.tcl_bind(
                  pf_constr_of_global(@library.lib_ref("core.eq.type")),
                  ceq => {
                    tcl_thens(
                      cut(@kernel.mk_app(ceq, new_eq_args)),
                      @list.List([
                        clear(@list.List([@engine.dest_var(sigma, hyp)])),
                        @engine.tcl_bind(pf_constr_of_global(inj2), inj2 => {
                          exact_check(
                            @kernel.mk_app(inj2, [
                              ar1[0],
                              c,
                              ar1[1],
                              ar1[2],
                              ar1[3],
                              ar2[3],
                              hyp,
                            ]),
                          )
                        }),
                      ]),
                    )
                  },
                )
              }),
            ]),
          )
        },
      )
    } catch {
      EqExit => @engine.tcl_unit(())
      e => raise e
    }
  })
}

///|
/// Given t1=t2 Inj calculates the whd normal forms of t1 and t2 and it
/// expands then only when the whdnf has a constructor of an inductive type
/// in hd position, otherwise delta expansion is not done.
fn eq_simplify_args(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  // Quick hack to reduce in arguments of eq only
  match @engine.decompose_app_e(sigma, t) {
    (eq, [t, c1, c2]) => {
      let c2 = @pretyping.simpl(env, sigma, c2)
      let c1 = @pretyping.simpl(env, sigma, c1)
      @engine.applist(eq, @list.List([t, c1, c2]))
    }
    (eq, [t1, c1, t2, c2]) => {
      let c2 = @pretyping.simpl(env, sigma, c2)
      let c1 = @pretyping.simpl(env, sigma, c1)
      @engine.applist(eq, @list.List([t1, c1, t2, c2]))
    }
    _ => t
  }
}

///|
fn eq_inject_at_positions(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  l2r : Bool,
  eq : EqEquality,
  posns : @list.List[
    (@list.List[(@kernel.Constructor, Int32)], @kernel.Constr, @kernel.Constr),
  ],
  tac : (Int32) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] raise {
  let (_, congr, _, (t, t1, t2)) = eq.eq_data
  let v = eq.eq_term
  let evs = eq.eq_evar
  let e = @engine.next_ident_away(eq_baseid, @engine.vars_of_env(env))
  let e_env = @engine.push_named(
    ProofVar,
    NLocalAssum(e, @engine.ERelevance::relevant(), t),
    env,
  )
  let evdref = Ref(sigma)
  let filter = (
    p : (
      @list.List[(@kernel.Constructor, Int32)],
      @kernel.Constr,
      @kernel.Constr,
    ),
  ) => {
    let (cpath, t1_, _) = p
    try {
      // arbitrarily take t1' as the injector default value
      let (sigma, (injbody, resty)) = eq_build_injector(
        e_env,
        evdref.val,
        t1_,
        @engine.mk_var(e),
        cpath,
      )
      let injfun = @engine.mk_named_lambda(
        sigma,
        e,
        @engine.ERelevance::relevant(),
        t,
        injbody,
      )
      let (sigma, congr) = sigma.fresh_global(env, congr)
      // pf : eq t t1 t2 -> eq resty (injfun t1) (injfun t2)
      let mk = (c : @kernel.Constr) => @pretyping.get_judgment_of(env, sigma, c)
      let args = [mk(t), mk(resty), mk(injfun), mk(t1), mk(t2)]
      let (sigma, pf) = @pretyping.judge_of_apply(env, sigma, mk(congr), args)
      let pf_typ = pf.uj_type
      let pf = pf.uj_val
      let pf_typ = @kernel.subst1(
        @engine.mk_sort(@engine.ESorts::prop()),
        @engine.dest_prod(sigma, pf_typ).2,
      )
      let pf = @kernel.mk_app(pf, [v])
      let ty = eq_simplify_args(env, sigma, pf_typ)
      evdref.val = sigma
      Some((pf, ty))
    } catch {
      Failure(_) => None
      e => raise e
    }
  }
  let injectors = []
  for p in posns {
    match filter(p) {
      Some(x) => injectors.push(x)
      None => ()
    }
  }
  let injectors = @list.List(injectors)
  if injectors.is_empty() {
    tcl_zeromsg(@lib.str("Failed to decompose the equality."))
  } else {
    let map = (x : (@kernel.Constr, @kernel.Constr)) => {
      let (pf, ty) = x
      tcl_thens(
        cut(ty),
        @list.List([
          eq_inject_if_homogenous_dependent_pair(ty),
          @engine.tcl_then(exact_check(pf), @engine.PvUnsafe::tcl_newgoals(evs)),
        ]),
      )
    }
    @engine.tcl_then(
      @engine.PvUnsafe::tcl_evars(evdref.val),
      tcl_thenfirst(
        tcl_map(map, if l2r { injectors.rev() } else { injectors }),
        tac(injectors.length()),
      ),
    )
  }
}

///|
/// [exception NothingToInject]
pub(all) suberror NothingToInject

///|
fn init_equality_part2_2() -> Unit {
  @lib.CErrors::register_handler(e => {
    match e {
      NothingToInject => Some(@lib.str("Nothing to inject."))
      _ => None
    }
  })
}

///|
fn eq_inj_eq_then(
  keep_proofs : Bool,
  tac : (String?) -> (Int32) -> @engine.Tactic[Unit] raise,
  l2r : Bool,
  eql : EqEquality,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let (_, _, s, (_, t1, t2)) = eql.eq_data
    let sigma = gl.sigma()
    let env = gl.env()
    let goalsort = @pretyping.get_sort_of(env, sigma, gl.concl())
    let id = Some(@engine.dest_var(sigma, eql.eq_term)) catch { _ => None }
    match
      eq_find_positions(
        env,
        sigma,
        keep_proofs~,
        no_discr=true,
        eqsort=s,
        goalsort~,
        t1,
        t2,
      ) {
      EqDiscr(_) => abort("Assert_failure: Equality.injEqThen")
      EqInj(Empty) => {
        let suggestion = if keep_proofs {
          ""
        } else {
          " You can try to use option Set Keep Proof Equalities."
        }
        tcl_zeromsg(
          @lib.strbrk(
            "No information can be deduced from this equality and the injectivity of constructors. This may be because the terms are convertible, or due to pattern matching restrictions in the sort Prop." +
            suggestion,
          ),
        )
      }
      EqInj(More((Empty, _, _), tail=Empty)) =>
        @engine.tcl_zero(NothingToInject)
      EqInj(posns) =>
        eq_inject_at_positions(env, sigma, l2r, eql, posns, tac(id))
    }
  })
}

///|
fn eq_get_previous_hyp_position(
  id : String,
  gl : @engine.Goal,
) -> @proofs.MoveLocation[String] raise {
  let env = gl.env()
  let sigma = gl.sigma()
  let mut dest : @proofs.MoveLocation[String] = MoveLast
  for d in gl.hyps() {
    let hyp = d.id()
    if hyp == id {
      return dest
    }
    dest = MoveAfter(hyp)
  }
  raise @proofs.RefinerError(env, sigma, NoSuchHyp(id))
}

///|
fn eq_inj_eq(
  flags : InjFlags?,
  injection_in_context? : Bool,
  with_evars : Bool,
  clear_flag : Bool?,
  ipats : @proofs.IntroPatterns?,
) -> (EqEquality) -> @engine.Tactic[Unit] raise {
  let injection_in_context = match injection_in_context {
    Some(b) => b
    None => eq_injection_in_context_flag()
  }
  // Decide which compatibility mode to use
  let (ipats_style, l2r, dft_clear_flag, bounded_intro) : (
    @proofs.IntroPatterns?,
    Bool,
    Bool,
    Bool,
  ) = match ipats {
    None if injection_in_context => (Some(@list.List([])), true, true, true)
    None => (None, false, false, false)
    _ => {
      let b = eq_use_injection_pattern_l2r_order(flags)
      (ipats, b, b, b)
    }
  }
  // Built the post tactic depending on compatibility mode
  let post_tac = (id : String?) => {
    (n : Int32) => {
      match ipats_style {
        Some(ipats) =>
          @engine.Goal::enter(gl => {
            let destopt : @proofs.MoveLocation[String] = match id {
              Some(id) => eq_get_previous_hyp_position(id, gl)
              None => MoveLast
            }
            let clear_tac = tcl_try(
              apply_clear_request(clear_flag, dft_clear_flag, id),
            )
            // Try should be removal if dependency were treated
            let intro_tac = if bounded_intro {
              intro_patterns_bound_to(with_evars, n, destopt, ipats)
            } else {
              intro_patterns_to(with_evars, destopt, ipats)
            }
            tcl_then(clear_tac, intro_tac)
          })
        None => tcl_idtac()
      }
    }
  }
  let keep = eq_keep_proof_equalities(flags)
  eql => eq_inj_eq_then(keep, id => n => post_tac(id)(n), l2r, eql)
}

///|
/// [inj flags ?injection_in_context ipats with_evars clear_flag (c, l)]
pub fn inj(
  flags : InjFlags?,
  injection_in_context? : Bool,
  ipats : @proofs.IntroPatterns?,
  with_evars : Bool,
  clear_flag : Bool?,
  cb : (@kernel.Constr, @proofs.Bindings[@kernel.Constr]),
) -> @engine.Tactic[Unit] {
  eq_on_equality(
    with_evars,
    eq_inj_eq(flags, injection_in_context?, with_evars, clear_flag, ipats),
    cb,
  )
}

///|
/// [injClause flags ?injection_in_context ipats with_evars arg]
pub fn inj_clause(
  flags : InjFlags?,
  injection_in_context? : Bool,
  ipats : @proofs.IntroPatterns?,
  with_evars : Bool,
  arg : DestructionArg[(@kernel.Constr, @proofs.Bindings[@kernel.Constr])]?,
) -> @engine.Tactic[Unit] raise {
  match arg {
    None =>
      eq_on_negated_equality(
        with_evars,
        eq_inj_eq(flags, injection_in_context?, with_evars, None, ipats),
      )
    Some(c) =>
      on_induction_arg(
        (clear_flag, cb) => {
          inj(flags, injection_in_context?, ipats, with_evars, clear_flag, cb)
        },
        c,
      )
  }
}

///|
/// [simpleInjClause flags with_evars arg]
pub fn simple_inj_clause(
  flags : InjFlags?,
  with_evars : Bool,
  arg : DestructionArg[(@kernel.Constr, @proofs.Bindings[@kernel.Constr])]?,
) -> @engine.Tactic[Unit] raise {
  match arg {
    None =>
      eq_on_negated_equality(
        with_evars,
        eq_inj_eq(flags, injection_in_context=false, with_evars, None, None),
      )
    Some(c) =>
      on_induction_arg(
        (clear_flag, cb) => {
          eq_on_equality(
            with_evars,
            eq_inj_eq(
              flags,
              injection_in_context=false,
              with_evars,
              clear_flag,
              None,
            ),
            cb,
          )
        },
        c,
      )
  }
}

///|
/// [injConcl flags ?injection_in_context ()]
pub fn inj_concl(
  flags : InjFlags?,
  injection_in_context? : Bool,
) -> @engine.Tactic[Unit] raise {
  inj_clause(flags, injection_in_context?, None, false, None)
}

///|
/// [injHyp flags ?injection_in_context clear_flag id]
pub fn inj_hyp(
  flags : InjFlags?,
  injection_in_context? : Bool,
  clear_flag : Bool?,
  id : String,
) -> @engine.Tactic[Unit] raise {
  inj_clause(
    flags,
    injection_in_context?,
    None,
    false,
    Some((clear_flag, ElimOnIdent(@lib.CAst::make(id)))),
  )
}

///|
fn eq_decomp_eq_then(
  keep_proofs : Bool,
  ntac : (String?, Int32) -> @engine.Tactic[Unit] raise,
  eq : EqEquality,
) -> @engine.Tactic[Unit] {
  let (_, _, eqsort, (_, t1, t2)) = eq.eq_data
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let goalsort = @pretyping.get_sort_of(env, sigma, gl.concl())
    let ido = Some(@engine.dest_var(sigma, eq.eq_term)) catch { _ => None }
    match
      eq_find_positions(
        env,
        sigma,
        keep_proofs~,
        no_discr=false,
        eqsort~,
        goalsort~,
        t1,
        t2,
      ) {
      EqDiscr(cpath, discr) => eq_discr_positions(env, sigma, eq, cpath, discr)
      // Change: do not fail, simplify clear this trivial hyp
      EqInj(Empty) => ntac(ido, 0)
      EqInj(posns) =>
        eq_inject_at_positions(env, sigma, true, eq, posns, n => ntac(ido, n))
    }
  })
}

///|
fn eq_d_eq_then0(
  keep_proofs~ : Bool?,
  with_evars : Bool,
  ntac : (Bool?, String?, Int32) -> @engine.Tactic[Unit] raise,
  arg : DestructionArg[(@kernel.Constr, @proofs.Bindings[@kernel.Constr])]?,
) -> @engine.Tactic[Unit] raise {
  match arg {
    None => {
      // [use_keep_proofs keep_proofs] is evaluated when the tactic is built
      let kp = eq_use_keep_proofs(keep_proofs)
      eq_on_negated_equality(with_evars, eq => {
        eq_decomp_eq_then(kp, (ido, n) => ntac(None, ido, n), eq)
      })
    }
    Some(c) =>
      on_induction_arg(
        (clear_flag, cb) => {
          let kp = eq_use_keep_proofs(keep_proofs)
          eq_on_equality(
            with_evars,
            eq => {
              eq_decomp_eq_then(kp, (ido, n) => ntac(clear_flag, ido, n), eq)
            },
            cb,
          )
        },
        c,
      )
  }
}

///|
/// [dEq ~keep_proofs with_evars arg]
pub fn d_eq(
  keep_proofs~ : Bool?,
  with_evars : Bool,
  arg : DestructionArg[(@kernel.Constr, @proofs.Bindings[@kernel.Constr])]?,
) -> @engine.Tactic[Unit] raise {
  eq_d_eq_then0(
    keep_proofs~,
    with_evars,
    (clear_flag, ido, _) => {
      apply_clear_request(clear_flag, use_clear_hyp_by_default(), ido)
    },
    arg,
  )
}

///|
/// [dEqThen ~keep_proofs with_evars ntac where]
pub fn d_eq_then(
  keep_proofs~ : Bool?,
  with_evars : Bool,
  ntac : (Int32) -> @engine.Tactic[Unit] raise,
  where_ : DestructionArg[(@kernel.Constr, @proofs.Bindings[@kernel.Constr])]?,
) -> @engine.Tactic[Unit] raise {
  eq_d_eq_then0(keep_proofs~, with_evars, (_, _, n) => ntac(n), where_)
}

///|
/// [intro_decomp_eq tac (eq, congr, _, data) (c, t)], installed in Tactics
/// ([Tactics.declare_intro_decomp_eq]) in [fn init].
fn eq_intro_decomp_eq(
  tac : (Int32) -> @engine.Tactic[Unit] raise,
  eqd : (
    @kernel.Constr,
    @kernel.GlobRef,
    @kernel.Constr,
    (@kernel.Constr, @kernel.Constr, @kernel.Constr),
  ),
  ct : (@kernel.Constr, @kernel.Constr),
) -> @engine.Tactic[Unit] {
  let (eq, congr, _, data) = eqd
  let (c, t) = ct
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let s = @pretyping.get_sort_of(env, sigma, t)
    let eq = {
      eq_data: (eq, congr, s, data),
      eq_term: c,
      eq_evar: @list.List([]),
    }
    eq_decomp_eq_then(
      eq_keep_proof_equalities_for_injection.val,
      (_, n) => tac(n),
      eq,
    )
  })
}

///|
fn init_equality_part2_3() -> Unit {
  declare_intro_decomp_eq((tac, eqd, ct) => eq_intro_decomp_eq(tac, eqd, ct))
}
