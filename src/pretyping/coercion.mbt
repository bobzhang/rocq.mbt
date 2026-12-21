// Port of pretyping/coercion.ml (first part): coercion application,
// pattern coercions and the Program (subset) coercions. The traces, the
// hooks, the delayed application bodies and the [inh_*] entry points are in
// coercion_part2.mbt.
//
// Deviations:
// * The local exceptions [NoCoercion], [NoCoercionNoUnifier] and
//   [NoSubtacCoercion] are the package-private suberrors [NoCoercion],
//   [NoCoercionNoUnifier] and [NoSubtacCoercion]. The explicit
//   [raise Not_found] of the OCaml code, and the [Not_found] raised by the
//   [Coercionops] lookups (which return options here), are modelled by the
//   private suberror [CoercionNotFound]; it never escapes this file pair:
//   every OCaml handler that catches [Not_found] catches [CoercionNotFound]
//   at the same place. [Not_found] raised by other callees (an OCaml
//   implementation accident) is not modelled.
// * [inh_pattern_coerce_to] returns [None] instead of raising [Not_found].
// * [Evarconv.UnableToUnify] and [Pretype_errors.PretypeError] are matched
//   through [@lib.Loc::strip] (a located error is wrapped in
//   [@lib.LocatedError] here, while OCaml keeps the location in the
//   exception info); the original (possibly located) error is re-raised
//   when it is not handled. The exception infos captured with
//   [Exninfo.capture] / re-raised with [Exninfo.iraise] are not modelled
//   (only locations are, see [inh_conv_coerce_to_gen]).
// * The mutually recursive local functions [coerce_unify] / [coerce'] /
//   [subset_inferred] of [coerce] are the top-level private functions
//   [program_coerce_unify] / [program_coerce_prime] /
//   [program_subset_inferred], taking [?loc] explicitly.
// * [delayed_force r] is [r ()]: the [Program] references raise
//   [@library.NotFoundRef] when not registered, as in OCaml.
//   [Globnames.destIndRef] on a non-inductive reference raises
//   [Failure "destIndRef"] as in OCaml; [Environ.QInd.equal] is [==]
//   (the canonical equality).
// * Identifiers reserved in MoonBit: the optional argument [?opaque] of
//   [make_existential] is [opaque_?], and [?override] of [register_hook]
//   is [override_?] (coercion_part2.mbt).
// * [anomaly] stays the catchable [@lib.Anomaly]; [assert false] is an
//   [abort]; [CList.skipn] on a too short list raises
//   [Failure "List.skipn"].
// * [Reductionops.whd_decompose_prod_n] raising [Invalid_argument] (not
//   caught by [coerce]) propagates as [InvalidArgument].
// * The option [Typeclass Resolution For Conversion] is the ref
//   [coe_use_typeclasses_for_conversion], declared in [fn init].

///|
/// [get_use_typeclasses_for_conversion]
let coe_use_typeclasses_for_conversion : Ref[Bool] = Ref(true)

///|
fn get_use_typeclasses_for_conversion() -> Bool {
  coe_use_typeclasses_for_conversion.val
}

///|
fn init_coercion() -> Unit {
  @library.declare_bool_option({
    optstage: Interp,
    optdepr: None,
    optkey: ["Typeclass", "Resolution", "For", "Conversion"],
    optread: () => coe_use_typeclasses_for_conversion.val,
    optwrite: b => coe_use_typeclasses_for_conversion.val = b,
  }) catch {
    e =>
      abort(
        "Coercion: cannot declare option: " +
        @lib.string_of_ppcmds(@lib.CErrors::print(e)),
      )
  }
}

///|
/// [exception NoCoercion]
priv suberror NoCoercion

///|
/// [exception NoCoercionNoUnifier of evar_map * unification_error]
priv suberror NoCoercionNoUnifier {
  NoCoercionNoUnifier(@engine.EvarMap, UnificationError)
}

///|
/// [exception NoSubtacCoercion]
priv suberror NoSubtacCoercion

///|
/// [Not_found], as raised (or caught) by the coercion code itself.
priv suberror CoercionNotFound

///|
/// A Program coercion function.
type CoeFun = (@engine.EvarMap, @kernel.Constr) -> (
  @engine.EvarMap,
  @kernel.Constr,
) raise

///|
/// [CList.skipn]; raises [Failure "List.skipn"] on a too short list.
fn coe_skipn(
  n : Int32,
  l : @list.List[@kernel.Constr],
) -> @list.List[@kernel.Constr] raise {
  let mut n = n
  let mut l = l
  while n > 0 {
    match l {
      Empty => raise Failure("List.skipn")
      More(_, tail=rest) => {
        l = rest
        n = n - 1
      }
    }
  }
  l
}

///|
/// [Globnames.destIndRef]
fn coe_dest_ind_ref(gr : @kernel.GlobRef) -> @kernel.Inductive raise {
  match gr {
    IndRef(i) => i
    _ => raise Failure("destIndRef")
  }
}

///|
/// [apply_coercion_args env sigma isproj bo ty arg arg_ty nparams]
fn apply_coercion_args(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  isproj : (@kernel.ProjRepr, @kernel.Relevance)?,
  bo : @kernel.Constr,
  ty : @kernel.Constr,
  arg : @kernel.Constr,
  arg_ty : @kernel.Constr,
  nparams : Int32,
) -> (
  @engine.EvarMap,
  @kernel.Constr,
  @list.List[@kernel.Constr],
  @kernel.Constr,
) raise {
  fn dest_prod(
    sigma : @engine.EvarMap,
    typ : @kernel.Constr,
  ) -> (@kernel.Constr, @kernel.Constr) raise {
    match @engine.kind(sigma, whd_all(env, sigma, typ)) {
      Prod(_, c1, c2) => (c1, c2)
      _ => @lib.anomaly(@lib.str("apply_coercion_args."))
    }
  }

  let params : Array[@kernel.Constr] = []
  let mut sigma = sigma
  let mut typ = ty
  let mut nparams = nparams
  while nparams > 0 {
    let (c1, c2) = dest_prod(sigma, typ)
    let typeclass_candidate = is_maybe_class_type(env, sigma, c1)
    let (sigma2, x) = @engine.new_evar(typeclass_candidate~, env, sigma, c1)
    sigma = sigma2
    params.push(x)
    typ = @engine.Vars::subst1(x, c2)
    nparams = nparams - 1
  }
  let (sigma, args, typ) = {
    let (c1, c2) = dest_prod(sigma, typ)
    let sigma = {
      let arg_ty = whd_zeta(env, sigma, arg_ty)
      unify_leq_delay(env, sigma, arg_ty, c1) catch {
        e =>
          match @lib.Loc::strip(e) {
            UnableToUnify(_) => raise NoCoercion
            _ => raise e
          }
      }
    }
    let args = @list.List(params).concat(@list.List([arg]))
    (sigma, args, @engine.Vars::subst1(arg, c2))
  }
  let (bo, args) = match isproj {
    None => (bo, args)
    Some((p, r)) => {
      let npars = p.npars
      let p : @kernel.Projection = { repr: p, unfolded: false, }
      let args = coe_skipn(npars, args)
      match args {
        More(hd, tail=tl) => (@engine.mk_proj(p, r, hd), tl)
        Empty => abort("Coercion.apply_coercion_args: assert false")
      }
    }
  }
  (sigma, @engine.applist(bo, args), @list.List(params), typ)
}

///|
/// [apply_pattern_coercion ?loc pat p]: apply the path of pattern
/// coercions [p].
fn apply_pattern_coercion(
  loc? : @lib.Loc,
  pat : CasesPattern,
  p : @list.List[(@kernel.Constructor, Int32)],
) -> CasesPattern {
  p.fold(init=pat, (pat, cn) => {
    let (co, n) = cn
    let args : Array[CasesPattern] = []
    for i in 0..<(n + 1) {
      args.push(
        if i < n {
          @lib.DAst::make(PatVar(Anonymous), loc?)
        } else {
          pat
        },
      )
    }
    @lib.DAst::make(PatCstr(co, @list.List(args), Anonymous), loc?)
  })
}

///|
/// [inh_pattern_coerce_to ?loc env pat ind1 ind2] coerces the Cases pattern
/// [pat] typed in [ind1] into a pattern typed in [ind2]; [None] if no
/// coercion is found (OCaml raises [Not_found]).
pub fn inh_pattern_coerce_to(
  loc? : @lib.Loc,
  env : @kernel.Env,
  pat : CasesPattern,
  ind1 : @kernel.Inductive,
  ind2 : @kernel.Inductive,
) -> CasesPattern? raise {
  match lookup_pattern_path_between(env, (ind1, ind2)) {
    None => None
    Some(p) => Some(apply_pattern_coercion(loc?, pat, p))
  }
}

// Program coercions -----------------------------------------------------------

///|
/// [make_existential ?loc ?opaque na env sigma c]
fn make_existential(
  loc? : @lib.Loc,
  opaque_~ : Bool = !get_proofs_transparency(),
  na : @kernel.Name,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let src = (
    loc,
    @engine.EvarKind::QuestionMark({
      ..@engine.default_question_mark,
      qm_obligation: Define(opaque_),
      qm_name: na,
    }),
  )
  let typeclass_candidate = is_maybe_class_type(env, sigma, c)
  let (sigma, v) = @engine.new_evar(typeclass_candidate~, src~, env, sigma, c)
  let sigma = sigma.set_obligation_evar(@engine.dest_evar(sigma, v).0)
  (sigma, v)
}

///|
/// [app_opt env sigma f t]
fn app_opt(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  f : CoeFun?,
  t : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let (sigma, t) = match f {
    None => (sigma, t)
    Some(f) => f(sigma, t)
  }
  (sigma, whd_betaiota(env, sigma, t))
}

///|
/// [pair_of_array a]
fn pair_of_array(a : Array[@kernel.Constr]) -> (@kernel.Constr, @kernel.Constr) {
  (a[0], a[1])
}

///|
/// [disc_subset env sigma x]: [Some (a, p)] if [x] is [sig a p].
fn disc_subset(
  _env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
) -> (@kernel.Constr, @kernel.Constr)? raise {
  match @engine.kind(sigma, x) {
    App(c, l) =>
      match @engine.kind(sigma, c) {
        Ind(i, _) => {
          let len = l.length()
          let sigty = sig_typ()
          if len == 2 && i == coe_dest_ind_ref(sigty) {
            let (a, b) = pair_of_array(l)
            Some((a, b))
          } else {
            None
          }
        }
        _ => None
      }
    _ => None
  }
}

///|
/// [hnf env sigma c]
fn hnf(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  whd_all(env, sigma, c)
}

///|
/// [hnf_nodelta env sigma c]
fn hnf_nodelta(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  whd_betaiota(env, sigma, c)
}

///|
/// [has_undefined_head_evar sigma c]
fn has_undefined_head_evar(sigma : @engine.EvarMap, c : @kernel.Constr) -> Bool {
  let mut c = c
  while true {
    match @engine.kind(sigma, c) {
      Evar(_) => return true
      Case(_, _, _, _, _, c2, _) => c = c2
      App(c2, _) => c = c2
      Cast(c2, _, _) => c = c2
      Proj(_, _, c2) => c = c2
      _ => return false
    }
  }
  false
}

///|
/// [lift_args n sign]
fn lift_args(
  n : Int32,
  sign : @list.List[@kernel.Constr],
) -> @list.List[@kernel.Constr] {
  let res : Array[@kernel.Constr] = []
  let mut k = sign.length()
  for t in sign {
    res.push(@engine.Vars::liftn(n, k, t))
    k = k - 1
  }
  @list.List(res)
}

///|
/// [coerce_unify env sigma x y] (local to [coerce])
fn program_coerce_unify(
  loc : @lib.Loc?,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
  y : @kernel.Constr,
) -> (@engine.EvarMap, CoeFun?) raise {
  let x = hnf(env, sigma, x)
  let y = hnf(env, sigma, y)
  try unify_leq_delay(env, sigma, x, y) catch {
    e =>
      match @lib.Loc::strip(e) {
        UnableToUnify(_) => program_coerce_prime(loc, env, sigma, x, y)
        _ => raise e
      }
  } noraise {
    sigma => (sigma, None)
  }
}

///|
/// [coerce_application] (local to [coerce'])
fn program_coerce_application(
  loc : @lib.Loc?,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  typ : @kernel.Constr,
  typ2 : @kernel.Constr,
  c : @kernel.Constr,
  c2 : @kernel.Constr,
  l : Array[@kernel.Constr],
  l2 : Array[@kernel.Constr],
  orig_sigma~ : @engine.EvarMap,
) -> (@engine.EvarMap, CoeFun?) raise {
  // closes over the sigma coerce' was entered with, as in OCaml
  fn whd_decompose_prod(
    c : @kernel.Constr,
  ) -> ((@kernel.BinderAnnot, @kernel.Constr), @kernel.Constr) raise {
    match whd_decompose_prod_n(env, orig_sigma, 1, c) {
      (More((na, t), tail=Empty), c) => ((na, t), c)
      // should not happen: there are arguments to consume
      _ => raise NoSubtacCoercion
    }
  }

  let len = l.length()
  fn aux(
    sigma : @engine.EvarMap,
    tele : @list.List[@kernel.Constr],
    typ : @kernel.Constr,
    typ2 : @kernel.Constr,
    i : Int32,
    co : CoeFun,
  ) -> (@engine.EvarMap, CoeFun?) raise {
    if i < len {
      let hdx = l[i]
      let hdy = l2[i]
      try {
        let sigma = unify_leq_delay(env, sigma, hdx, hdy)
        let (_, restT) = whd_decompose_prod(typ)
        let (_, restT2) = whd_decompose_prod(typ2)
        aux(
          sigma,
          tele.prepend(hdx),
          @engine.Vars::subst1(hdx, restT),
          @engine.Vars::subst1(hdy, restT2),
          i + 1,
          co,
        )
      } catch {
        e =>
          match @lib.Loc::strip(e) {
            UnableToUnify(_) => {
              let ((n, eqT), restT) = whd_decompose_prod(typ)
              let ((_, eqT2), restT2) = whd_decompose_prod(typ2)
              let sigma = unify_leq_delay(env, sigma, eqT, eqT2) catch {
                e2 =>
                  match @lib.Loc::strip(e2) {
                    UnableToUnify(_) => raise NoSubtacCoercion
                    _ => raise e2
                  }
              }
              // Disallow equalities on arities
              if is_arity(env, sigma, eqT) {
                raise NoSubtacCoercion
              }
              let restargs = lift_args(
                1,
                @list.List(l[i + 1:len].to_owned()).rev(),
              )
              let args = restargs
                .concat(
                  tele
                  .map(t => @engine.Vars::lift(1, t))
                  .prepend(@engine.mk_rel(1)),
                )
                .rev()
              let pred = @engine.mk_lambda(
                n,
                eqT,
                @engine.applist(@engine.Vars::lift(1, c), args),
              )
              let (sigma, eq) = papp(env, sigma, () => coq_eq_ind(), [
                eqT, hdx, hdy,
              ])
              let (sigma, evar) = make_existential(loc?, n.name, env, sigma, eq)
              let eq_app = (sigma : @engine.EvarMap, x : @kernel.Constr) => {
                papp(env, sigma, () => coq_eq_rect(), [
                  eqT, hdx, pred, x, hdy, evar,
                ])
              }
              aux(
                sigma,
                tele.prepend(hdy),
                @engine.Vars::subst1(hdx, restT),
                @engine.Vars::subst1(hdy, restT2),
                i + 1,
                (sigma, x) => {
                  let (sigma, x) = co(sigma, x)
                  eq_app(sigma, x)
                },
              )
            }
            _ => raise e
          }
      }
    } else {
      (
        sigma,
        Some((sigma, x) => {
          let (sigma, term) = co(sigma, x)
          let (sigma, term) = solve_evars(env, sigma, term)
          (sigma, term)
        }),
      )
    }
  }

  if @engine.is_evar(sigma, c) ||
    @engine.is_evar(sigma, c2) ||
    !is_program_generalized_coercion() {
    // Second-order unification needed.
    raise NoSubtacCoercion
  }
  aux(sigma, @list.List([]), typ, typ2, 0, (sigma, x) => (sigma, x))
}

///|
/// [remove_head sigma a c] (local to the sigma-type case of [coerce'])
fn program_remove_head(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  a : @kernel.Constr,
  c : @kernel.Constr,
) -> (@engine.EvarMap, (@kernel.Constr, @kernel.Constr)) raise {
  match @engine.kind(sigma, c) {
    Lambda(_, _, t2) => (sigma, (c, t2))
    Evar(k, args) => {
      let (sigma, t) = define_evar_as_lambda(env, sigma, (k, args))
      let (_, dom, rng) = @engine.dest_lambda(sigma, t)
      let sigma = if @engine.is_evar(sigma, dom) {
        let (domk, _) = @engine.dest_evar(sigma, dom)
        sigma.define_(domk, a)
      } else {
        sigma
      }
      (sigma, (t, rng))
    }
    _ => raise NoSubtacCoercion
  }
}

///|
/// [coerce' env sigma x y] (local to [coerce])
fn program_coerce_prime(
  loc : @lib.Loc?,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
  y : @kernel.Constr,
) -> (@engine.EvarMap, CoeFun?) raise {
  let orig_sigma = sigma
  let subco = (sigma : @engine.EvarMap) => {
    program_subset_inferred(loc, env, sigma, x, y)
  }
  match (@engine.kind(sigma, x), @engine.kind(sigma, y)) {
    (Sort(s), Sort(s2)) =>
      match (@engine.ESorts::kind(sigma, s), @engine.ESorts::kind(sigma, s2)) {
        (Prop, Prop) | (Set, Set) => (sigma, None)
        (Prop | Set, Type(_)) => (sigma, None)
        (Type(x), Type(y)) if x == y => (sigma, None) // false
        _ => subco(sigma)
      }
    (Prod(_, a, b), Prod(name2, a2, b2)) => {
      let name2 : @kernel.BinderAnnot = {
        ..name2,
        name: Name(
          @engine.next_ident_away(
            @engine.default_dependent_ident,
            @engine.vars_of_env(env),
          ),
        ),
      }
      let env2 = env.push_rel(LocalAssum(name2, a2))
      let (sigma, c1) = program_coerce_unify(
        loc,
        env2,
        sigma,
        @engine.Vars::lift(1, a2),
        @engine.Vars::lift(1, a),
      )
      // env, x : a' |- c1 : lift 1 a' > lift 1 a
      let (sigma, coec1) = app_opt(env2, sigma, c1, @engine.mk_rel(1))
      // env, x : a' |- c1[x] : lift 1 a
      let (sigma, c2) = program_coerce_unify(
        loc,
        env2,
        sigma,
        @engine.Vars::subst1(coec1, @engine.Vars::liftn(1, 2, b)),
        b2,
      )
      // env, x : a' |- c2 : b[c1[x]/x]] > b'
      match (c1, c2) {
        (None, None) => (sigma, None)
        _ =>
          (
            sigma,
            Some((sigma, f) => {
              let (sigma, t) = app_opt(
                env2,
                sigma,
                c2,
                @engine.mk_app_e(@engine.Vars::lift(1, f), [coec1]),
              )
              (sigma, @engine.mk_lambda(name2, a2, t))
            }),
          )
      }
    }
    (App(c, l), App(c2, l2)) =>
      match (@engine.kind(sigma, c), @engine.kind(sigma, c2)) {
        (Ind(i, _), Ind(i2, _)) => {
          // Inductive types
          let len = l.length()
          let sigT = sigT_typ()
          let prod = prod_typ()
          // Sigma types
          if len == l2.length() &&
            len == 2 &&
            i == i2 &&
            (i == coe_dest_ind_ref(sigT) || i == coe_dest_ind_ref(prod)) {
            if i == coe_dest_ind_ref(sigT) {
              let (a, pb) = pair_of_array(l)
              let (a2, pb2) = pair_of_array(l2)
              let (sigma, c1) = program_coerce_unify(loc, env, sigma, a, a2)
              let (sigma, (pb, b)) = program_remove_head(env, sigma, a, pb)
              let (sigma, (pb2, b2)) = program_remove_head(env, sigma, a2, pb2)
              let ra = relevance_of_type(env, sigma, a)
              let env2 = env.push_rel(
                LocalAssum(
                  {
                    name: Name(@engine.default_dependent_ident),
                    relevance: ra,
                  },
                  a,
                ),
              )
              let (sigma, c2) = program_coerce_unify(loc, env2, sigma, b, b2)
              match (c1, c2) {
                (None, None) => (sigma, None)
                _ =>
                  (
                    sigma,
                    Some((sigma, x) => {
                      let (sigma, t1) = papp(env, sigma, () => sigT_proj1(), [
                        a, pb, x,
                      ])
                      let (sigma, t2) = papp(env, sigma, () => sigT_proj2(), [
                        a, pb, x,
                      ])
                      let (sigma, x) = app_opt(env2, sigma, c1, t1)
                      let (sigma, y) = app_opt(env2, sigma, c2, t2)
                      papp(env, sigma, () => sigT_intro(), [a2, pb2, x, y])
                    }),
                  )
              }
            } else {
              let (a, b) = pair_of_array(l)
              let (a2, b2) = pair_of_array(l2)
              let (sigma, c1) = program_coerce_unify(loc, env, sigma, a, a2)
              let (sigma, c2) = program_coerce_unify(loc, env, sigma, b, b2)
              match (c1, c2) {
                (None, None) => (sigma, None)
                _ =>
                  (
                    sigma,
                    Some((sigma, x) => {
                      let (sigma, t1) = papp(env, sigma, () => prod_proj1(), [
                        a, b, x,
                      ])
                      let (sigma, t2) = papp(env, sigma, () => prod_proj2(), [
                        a, b, x,
                      ])
                      let (sigma, x) = app_opt(env, sigma, c1, t1)
                      let (sigma, y) = app_opt(env, sigma, c2, t2)
                      papp(env, sigma, () => prod_intro(), [a2, b2, x, y])
                    }),
                  )
              }
            }
          } else if i == i2 && len == l2.length() {
            subco(sigma) catch {
              NoSubtacCoercion => {
                let (sigma, typ) = type_of(env, sigma, c)
                let (sigma, typ2) = type_of(env, sigma, c2)
                program_coerce_application(
                  loc,
                  env,
                  sigma,
                  typ,
                  typ2,
                  c,
                  c2,
                  l,
                  l2,
                  orig_sigma~,
                )
              }
              e => raise e
            }
          } else {
            subco(sigma)
          }
        }
        _ if @engine.eq_constr_e(sigma, c, c2) =>
          if l.length() == l2.length() {
            let (sigma, lam_type) = type_of(env, sigma, c)
            let (sigma, lam_type2) = type_of(env, sigma, c2)
            program_coerce_application(
              loc,
              env,
              sigma,
              lam_type,
              lam_type2,
              c,
              c2,
              l,
              l2,
              orig_sigma~,
            )
          } else {
            subco(sigma)
          }
        _ => subco(sigma)
      }
    _ => subco(sigma)
  }
}

///|
/// [subset_inferred env sigma x y] (local to [coerce])
fn program_subset_inferred(
  loc : @lib.Loc?,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
  y : @kernel.Constr,
) -> (@engine.EvarMap, CoeFun?) raise {
  match disc_subset(env, sigma, x) {
    Some((u, p)) => {
      let (sigma, c) = program_coerce_unify(loc, env, sigma, u, y)
      let f = (sigma : @engine.EvarMap, x : @kernel.Constr) => {
        let (sigma, t) = papp(env, sigma, () => sig_proj1(), [u, p, x])
        app_opt(env, sigma, c, t)
      }
      (sigma, Some(f))
    }
    None =>
      match disc_subset(env, sigma, y) {
        Some((u, p)) => {
          let (sigma, c) = program_coerce_unify(loc, env, sigma, x, u)
          (
            sigma,
            Some((sigma, x) => {
              let (sigma, cx) = app_opt(env, sigma, c, x)
              let (sigma, evar) = make_existential(
                loc?,
                Anonymous,
                env,
                sigma,
                @engine.mk_app_e(p, [cx]),
              )
              papp(env, sigma, () => sig_intro(), [u, p, cx, evar])
            }),
          )
        }
        None => raise NoSubtacCoercion
      }
  }
}

///|
/// [coerce ?loc env sigma x y]
fn coerce(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : @kernel.Constr,
  y : @kernel.Constr,
) -> (@engine.EvarMap, CoeFun?) raise {
  program_coerce_unify(loc, env, sigma, x, y)
}

///|
/// [app_coercion env sigma coercion v]
fn app_coercion(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  coercion : CoeFun?,
  v : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  match coercion {
    None => (sigma, v)
    Some(f) => {
      let (sigma, v2) = f(sigma, v)
      let (sigma, v2) = solve_evars(env, sigma, v2)
      (sigma, whd_betaiota(env, sigma, v2))
    }
  }
}

///|
/// [coerce_itf ?loc env sigma v t c1]
fn coerce_itf(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  v : @kernel.Constr,
  t : @kernel.Constr,
  c1 : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let (sigma, coercion) = coerce(loc?, env, sigma, t, c1)
  app_coercion(env, sigma, coercion, v)
}

///|
/// [saturate_evd env sigma]
fn saturate_evd(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> @engine.EvarMap raise {
  resolve_typeclasses(filter=no_goals, fail=false, env, sigma)
}
