// Port of the remaining part of tactics/allScheme.ml: the computation of the
// positivity of the uniform parameters requested by the user
// ([compute_positive_uparams_and_suffix]) and the generation of the [all]
// predicate ([generate_all_predicate]) and of its theorem
// ([generate_all_theorem]), used by the "Scheme All" command.
//
// The scheme-independent part of allScheme.ml (strict positivity of uniform
// parameters, lookup and instantiation of the [all] predicate and of its
// theorem, [view_argument], [Warning_scheme_all]) is in
// src/pretyping/indrec_support.mbt (see its header); it is used from there
// ([@pretyping.compute_params_rec_strpos], [@pretyping.view_argument],
// [@pretyping.make_all_predicate], ...).
//
// The code is written in the [LibBinding] state monad (see
// src/pretyping/lib_binding.mbt): OCaml's [let*] (bind) and [let@]
// (continuation passing) are written out as explicit closures over the
// state [(s, sigma)].
//
// Deviations:
// * The private helpers of allScheme.ml that indrec_support.mbt keeps
//   private ([split_uparams_nuparams], [partial_suffix],
//   [get_inductive_sort], ...) are ported again here with the [allsch_]
//   prefix.
// * [dbg_strpos] is [@pretyping.allscheme_dbg_strpos] (the strict
//   positivity analysis is in src/pretyping/indrec_support.mbt).
// * [type ('a, 'b) vars_or_kn] is the private enum [AllschVarsOrKn].
// * [List.nth] / [List.combine] failures raise [Failure("nth")] /
//   [@clib.InvalidArgument]; [EConstr.destSort] on a non-sort raises
//   [DestKO], as upstream. The [List.chop] and [List.assign] failures,
//   which cannot happen (see the sites), and [assert false] abort.
//   Strict-positivity lists are [@list.List[Bool]]; [Pp.fmt] is written
//   out with [str]/[spc].
// * The unused [m] argument of [rebind_applied_arity] is dropped.

///|
type AllschKeys = @list.List[@pretyping.AccessKey]

///|
type AllschT[A] = @pretyping.LibBindingT[A]

///|
/// [dbg]
let allsch_dbg : @lib.CDebugT = @lib.CDebug::create(name="scheme-all") catch {
  _ => abort("CDebug.create scheme-all")
}

///|
fn[A] allsch_return(x : A) -> AllschT[A] {
  (_, sigma) => (sigma, x)
}

///|
fn[A] allsch_list_nth(l : @list.List[A], n : Int32) -> A raise {
  match l.nth(n) {
    Some(x) => x
    None => raise Failure("nth")
  }
}

///|
/// [Context.Rel.chop_nhyps n ctx] on a list of declarations.
fn allsch_rel_chop_nhyps(
  n : Int32,
  ctx : @list.List[@kernel.RelDecl],
) -> (@list.List[@kernel.RelDecl], @list.List[@kernel.RelDecl]) {
  let acc = []
  let mut n = n
  let mut l = ctx
  while n != 0 {
    match l {
      Empty => abort("Anomaly: chop_nhyps: not enough hypotheses.")
      More(LocalDef(_) as h, tail~) => {
        acc.push(h)
        l = tail
      }
      More(LocalAssum(_) as h, tail~) => {
        acc.push(h)
        l = tail
        n = n - 1
      }
    }
  }
  (@list.List(acc), l)
}

///|
/// [split_uparams_nuparams mib params]
fn allsch_split_uparams_nuparams(
  mib : @kernel.MutualInductiveBody,
  params : @kernel.RelContext,
) -> (@kernel.RelContext, @kernel.RelContext) {
  let (uparams, nuparams) = allsch_rel_chop_nhyps(
    mib.mind_nparams_rec,
    params.decls.rev(),
  )
  ({ decls: uparams.rev(), }, { decls: nuparams.rev(), })
}

///|
/// [get_inductive_sort (mib, mip) u]
fn allsch_get_inductive_sort(
  mib : @kernel.MutualInductiveBody,
  mip : @kernel.OneInductiveBody,
  u : @kernel.Instance,
) -> @kernel.Sort {
  match mib.mind_template {
    None => @kernel.subst_instance_sort(u, mip.mind_sort)
    Some(templ) => {
      if !u.is_empty() {
        abort("AllScheme.get_inductive_sort: assert")
      }
      @kernel.subst_instance_sort(templ.template_defaults, mip.mind_sort)
    }
  }
}

// Lookup All Predicate and its Theorem -----------------------------------------

///|
/// [default_suffix]
let allsch_default_suffix : ((String, String), (String, String)) = (
  ("_all", "_all_forall"),
  ("All", "AllForall"),
)

///|
fn allsch_bool_list_to_string(lb : @list.List[Bool]) -> String {
  let buf = StringBuilder()
  for b in lb {
    buf.write_string(if b { "1" } else { "0" })
  }
  buf.to_string()
}

///|
/// [partial_suffix strpos]
fn allsch_partial_suffix(
  strpos : @list.List[Bool],
) -> ((String, String), (String, String)) {
  let ((a, b), (c, d)) = allsch_default_suffix
  let s = "_" + allsch_bool_list_to_string(strpos)
  ((a + s, b + s), (c + s, d + s))
}

///|
fn allsch_compute_user_strpos_aux(
  user_names : @list.List[@kernel.Name],
  allowed_uparams : @list.List[@kernel.Name],
  strpos : @list.List[Bool],
) -> @list.List[Bool] raise {
  match user_names {
    Empty => strpos
    More(name, tail=user_names) => {
      let i = match allowed_uparams.find_index(n => name == n) {
        Some(i) => i
        None => {
          let allowed_uparams = allowed_uparams.filter(n => n is Name(_))
          @lib.user_err(
            @lib.str("The variable ") +
            @lib.str(name.to_string()) +
            @lib.str(
              " is not included in the uniform parameters that are strictly positive and can be nested on",
            ) +
            (if allowed_uparams.is_empty() {
              @lib.strbrk(" because there are no such parameters.")
            } else {
              @lib.str(".") +
              @lib.spc() +
              @lib.str("Allowed parameters are ") +
              @lib.pr_enum(
                (n : @kernel.Name) => @lib.str(n.to_string()),
                allowed_uparams,
              ) +
              @lib.str(".")
            }),
          )
        }
      }
      @pretyping.allscheme_dbg_strpos(() => {
        @lib.str("POSITION IS =") + @lib.int(i)
      })
      if i >= strpos.length() {
        abort("Invalid_argument: List.assign")
      }
      allsch_compute_user_strpos_aux(
        user_names,
        allowed_uparams,
        strpos.mapi((j, b) => if j == i { true } else { b }),
      )
    }
  }
}

///|
fn allsch_compute_user_strpos(
  mib : @kernel.MutualInductiveBody,
  user_id : @list.List[String],
  default_strpos : @list.List[Bool],
) -> @list.List[Bool] raise {
  let user_names = user_id.map(i => @kernel.Name::Name(i))
  let uparams = allsch_split_uparams_nuparams(mib, mib.mind_params_ctxt).0
  let uparams_decl = uparams.decls.filter(d => d.is_local_assum())
  let uparams_decl_name = uparams_decl.map(d => d.name())
  let names_rev = uparams_decl_name.rev()
  if names_rev.length() != default_strpos.length() {
    raise @clib.InvalidArgument("List.combine")
  }
  let allowed_uparams = names_rev
    .zip(default_strpos)
    .map(p => if p.1 { p.0 } else { @kernel.Name::Anonymous })
  let strpos = uparams_decl.map(_ => false)
  allsch_compute_user_strpos_aux(user_names, allowed_uparams, strpos)
}

///|
/// [compute_positive_uparams_and_suffix env kn mib user_id]: computes the
/// default positivity of the uniform parameters, and the suffixes for
/// naming the [all] predicate and its theorem, as well as the keys for
/// registering. If a positivity specification is given by users, it is
/// checked to be included in the default one, and the suffixes are modified
/// accordingly.
pub fn compute_positive_uparams_and_suffix(
  env : @kernel.Env,
  kn : @kernel.MutInd,
  mib : @kernel.MutualInductiveBody,
  user_id : @list.List[String]?,
) -> (@list.List[Bool], (String, String), (String, String)) raise {
  let default_strpos = @pretyping.compute_params_rec_strpos(env, kn, mib)
  match user_id {
    None => (default_strpos, allsch_default_suffix.0, allsch_default_suffix.1)
    Some(user_id) => {
      let user_strpos = allsch_compute_user_strpos(mib, user_id, default_strpos)
      let partial_suffix = allsch_partial_suffix(user_strpos)
      (user_strpos, partial_suffix.0, partial_suffix.1)
    }
  }
}

// Functions on Parameters ------------------------------------------------------

///|
/// [get_params_sep sigma mib u]
fn allsch_get_params_sep(
  sigma : @engine.EvarMap,
  mib : @kernel.MutualInductiveBody,
  u : @kernel.Instance,
) -> (
  @engine.EvarMap,
  @kernel.RelContext,
  @kernel.RelContext,
  @kernel.TemplateSubst?,
) raise {
  let (sigma, params, sub_temp) = @pretyping.paramdecls_fresh_template(
    sigma, mib, u,
  )
  let (uparams, nuparams) = allsch_split_uparams_nuparams(mib, params)
  (sigma, uparams, nuparams, sub_temp)
}

///|
/// [closure_nuparams m binder naming_scheme nuparams]: closure of the
/// non-uniform parameters, forgetting let-ins.
fn[A] allsch_closure_nuparams(
  m : ((@kernel.Constr) -> @kernel.Constr, A) -> A,
  binder : @pretyping.LibBindingBinder,
  naming_scheme : @pretyping.NamingScheme,
  nuparams : @kernel.RelContext,
  cc : (AllschKeys) -> AllschT[A],
) -> AllschT[A] {
  @pretyping.LibBinding::closure_context(
    m,
    binder,
    Old,
    naming_scheme,
    nuparams,
    cc,
  )
}

///|
/// [add_context_nuparams naming_scheme nuparams]
fn[A] allsch_add_context_nuparams(
  naming_scheme : @pretyping.NamingScheme,
  nuparams : @kernel.RelContext,
  cc : (AllschKeys) -> AllschT[A],
) -> AllschT[A] {
  @pretyping.LibBinding::add_context(Old, naming_scheme, nuparams, cc)
}

///|
/// [closure_indices m binder freshness naming_scheme indb u f]: closure of
/// the indices; they are considered as [Fresh] as they are not in the
/// context of the arguments.
fn[A] allsch_closure_indices(
  m : ((@kernel.Constr) -> @kernel.Constr, A) -> A,
  binder : @pretyping.LibBindingBinder,
  freshness : @pretyping.Freshness,
  naming_scheme : @pretyping.NamingScheme,
  indb : @kernel.OneInductiveBody,
  u : @kernel.Instance,
  f : (AllschKeys) -> AllschT[A],
) -> AllschT[A] {
  (s, sigma) => {
    let (sigma, i) = @pretyping.LibBinding::get_indices(indb, u)(s, sigma)
    @pretyping.LibBinding::closure_context(
      m, binder, freshness, naming_scheme, i, f,
    )(s, sigma)
  }
}

// Create Fresh Sorts -------------------------------------------------------------

///|
fn allsch_nb_sorts(strpos : @list.List[Bool]) -> Int32 {
  strpos.fold(init=0, (n, b) => if b { n + 1 } else { n })
}

///|
/// [create_fresh_sorts_ql strpos]: a fresh quality and level for each
/// positive uniform parameter.
fn allsch_create_fresh_sorts_ql(
  strpos : @list.List[Bool],
) -> AllschT[@list.List[(@kernel.QVar, @kernel.Universe)]] {
  let init = @list.List(Array::make(allsch_nb_sorts(strpos), 0))
  @pretyping.LibBindingState::list_mapi(
    (_, _) => @pretyping.LibBinding::fresh_sort_ql(sort_rigid=true, UnivRigid),
    init,
  )
}

///|
/// [create_fresh_sorts strpos]: a fresh sort for each positive uniform
/// parameter.
fn allsch_create_fresh_sorts(
  strpos : @list.List[Bool],
) -> AllschT[@list.List[@kernel.Sort]] {
  let init = @list.List(Array::make(allsch_nb_sorts(strpos), 0))
  @pretyping.LibBindingState::list_mapi(
    (_, _) => {
      (s, sigma) => {
        let (sigma, (q, l)) = @pretyping.LibBinding::fresh_sort_ql(
          sort_rigid=true,
          UnivRigid,
        )(s, sigma)
        (sigma, @kernel.Sort::VSort(q, l))
      }
    },
    init,
  )
}

// Compute the Return Sort ----------------------------------------------------------
//
// Compute if an inductive is nested including for positive parameters to be
// able to create a fresh universe to handle the constraints created due to
// the lack of algebraic universes.

///|
fn allsch_is_nested_arg_gen(
  nested_only : Bool,
  kn : @kernel.MutInd,
  mib : @kernel.MutualInductiveBody,
  key_uparams : AllschKeys,
  strpos : @list.List[Bool],
  arg : @kernel.Constr,
) -> AllschT[Bool] {
  (s, sigma) => {
    let (sigma, (locs, hd)) = @pretyping.view_argument(
      kn, mib, key_uparams, strpos, arg,
    )(s, sigma)
    @pretyping.LibBinding::add_context(
      Old,
      @pretyping.LibBinding::naming_id,
      locs,
      _ => {
        (s, sigma) => {
          match hd {
            ArgIsNested(_, _, uparams_nested, inst_uparams, _) => {
              let (sigma, inst_uparams) = @pretyping.LibBinding::eta_expand_instantiation(
                inst_uparams, uparams_nested,
              )(s, sigma)
              let is_nested_arg_nested = (_ : Int32, arg : @kernel.Constr) => {
                (s : @pretyping.LibBindingState, sigma : @engine.EvarMap) => {
                  let (sigma, (loc, hd)) = @pretyping.LibBinding::decompose_lambda_decls(
                    arg,
                  )(s, sigma)
                  @pretyping.LibBinding::add_context(
                    Old,
                    @pretyping.LibBinding::naming_hd,
                    loc,
                    _ => {
                      allsch_is_nested_arg_gen(
                        false, kn, mib, key_uparams, strpos, hd,
                      )
                    },
                  )(s, sigma)
                }
              }
              let (sigma, inst_uparams) = @pretyping.LibBindingState::array_mapi(
                is_nested_arg_nested, inst_uparams,
              )(s, sigma)
              (sigma, inst_uparams.any(x => x))
            }
            ArgIsSPUparam(_) | ArgIsInd(_) if !nested_only => (sigma, true)
            _ => (sigma, false)
          }
        }
      },
    )(s, sigma)
  }
}

///|
/// [is_nested_arg kn mib key_uparams strpos arg]
fn allsch_is_nested_arg(
  kn : @kernel.MutInd,
  mib : @kernel.MutualInductiveBody,
  key_uparams : AllschKeys,
  strpos : @list.List[Bool],
  arg : @kernel.Constr,
) -> AllschT[Bool] {
  allsch_is_nested_arg_gen(true, kn, mib, key_uparams, strpos, arg)
}

///|
/// [is_nested_ind kn mib ind uparams nuparams strpos]: whether an inductive
/// is nested, including for positive uniform parameters.
fn allsch_is_nested_ind(
  kn : @kernel.MutInd,
  mib : @kernel.MutualInductiveBody,
  ind : @kernel.OneInductiveBody,
  uparams : @kernel.RelContext,
  nuparams : @kernel.RelContext,
  strpos : @list.List[Bool],
) -> AllschT[Bool] {
  @pretyping.LibBinding::add_context(
    Old,
    @pretyping.LibBinding::naming_id,
    uparams,
    key_uparams => {
      @pretyping.LibBinding::add_context(
        Old,
        @pretyping.LibBinding::naming_id,
        nuparams,
        _ => {
          (s, sigma) => {
            let mut res = false
            for ctor in ind.mind_nf_lc {
              let t : AllschT[Bool] = (s, sigma) => {
                let (sigma, (args, _)) = @pretyping.LibBinding::get_args(
                  mib, @kernel.empty_instance, ctor,
                )(s, sigma)
                @pretyping.LibBinding::fold_left_state(
                  (a : @pretyping.AccessKey, l : AllschKeys) => l.prepend(a),
                  args.decls,
                  (
                    _,
                    arg : @kernel.RelDecl,
                    cc : (@pretyping.AccessKey) -> AllschT[Bool],
                  ) => {
                    (s, sigma) => {
                      let (sigma, arg_is_nested) = allsch_is_nested_arg(
                        kn,
                        mib,
                        key_uparams,
                        strpos,
                        arg.get_type(),
                      )(s, sigma)
                      @pretyping.LibBinding::add_decl(
                        Old,
                        @pretyping.LibBinding::naming_id,
                        arg,
                        key_arg => {
                          (s, sigma) => {
                            let (sigma, b) = cc(key_arg)(s, sigma)
                            (sigma, arg_is_nested || b)
                          }
                        },
                      )(s, sigma)
                    }
                  },
                  _ => allsch_return(false),
                )(s, sigma)
              }
              let (_, b) = @pretyping.LibBindingState::run_state(s, sigma, t)
              if b {
                res = true
                break
              }
            }
            (sigma, res)
          }
        },
      )
    },
  )
}

///|
/// [compute_one_return_sort mib ind is_nested u sub_temp fresh_sorts_ql]:
/// the return sort of the [all] predicate: the sort of the original
/// inductive type, plus the level of the fresh sort of each fresh predicate,
/// plus, if the inductive is nested (including with a positive uniform
/// parameter), a new universe level accumulating the constraints coming
/// from the instantiation of the [all] predicates for nested arguments
/// (needed due to the lack of algebraic universes).
fn allsch_compute_one_return_sort(
  mib : @kernel.MutualInductiveBody,
  ind : @kernel.OneInductiveBody,
  is_nested : Bool,
  u : @kernel.Instance,
  sub_temp : @kernel.TemplateSubst?,
  fresh_sorts_ql : @list.List[(@kernel.QVar, @kernel.Universe)],
) -> AllschT[(@kernel.Constr?, @kernel.Constr)] {
  (s, sigma) => {
    // Recover the sort of the original inductive type
    let u = @engine.EInstance::kind(sigma, u)
    let ind_sort = allsch_get_inductive_sort(mib, ind, u)
    let ind_sort = match (sub_temp, mib.mind_template) {
      (Some(sub_temp), Some(temp)) =>
        @kernel.template_subst_sort(sub_temp, temp.template_concl)
      (_, _) => ind_sort
    }
    // Sup of the original levels + a fresh universe if it is nested.
    // Returns the new universe, if there is one, and the return sort
    let sort_if_nested = (
      is_nested : Bool,
      make_sort : (@kernel.Universe) -> @kernel.Sort,
      u : @kernel.Universe,
    ) => {
      let mk_sort = (u : @kernel.Universe) => @kernel.Constr::Sort(make_sort(u))
      let fresh_sorts_levels = fresh_sorts_ql.map(p => p.1)
      let new_u = fresh_sorts_levels.rev().fold(init=u, (acc, l) => l.sup(acc))
      if !is_nested {
        (sigma, (None, mk_sort(new_u)))
      } else {
        let (sigma, l_alg) = @pretyping.LibBinding::new_univ_level_variable(
          UnivRigid,
        )(s, sigma)
        let u_alg = @kernel.Universe::make(l_alg)
        let u_return_sort = new_u.sup(u_alg)
        (sigma, (Some(mk_sort(u_alg)), mk_sort(u_return_sort)))
      }
    }
    // Compute the new sort, preserving impredicativity
    if s.env.is_impredicative_sort(ind_sort) {
      (sigma, (None, Sort(ind_sort)))
    } else {
      sort_if_nested(
        is_nested,
        u => @kernel.Sort::make(ind_sort.quality(), u),
        ind_sort.univ(),
      )
    }
  }
}

///|
/// [compute_return_sort kn u sub_temp mib uparams nuparams strpos
/// fresh_sorts_ql]
fn allsch_compute_return_sort(
  kn : @kernel.MutInd,
  u : @kernel.Instance,
  sub_temp : @kernel.TemplateSubst?,
  mib : @kernel.MutualInductiveBody,
  uparams : @kernel.RelContext,
  nuparams : @kernel.RelContext,
  strpos : @list.List[Bool],
  fresh_sorts_ql : @list.List[(@kernel.QVar, @kernel.Universe)],
) -> AllschT[Array[(@kernel.Constr?, @kernel.Constr)]] {
  @pretyping.LibBindingState::array_mapi(
    (_, ind) => {
      (s, sigma) => {
        let (sigma, ind_is_nested) = allsch_is_nested_ind(
          kn, mib, ind, uparams, nuparams, strpos,
        )(s, sigma)
        allsch_compute_one_return_sort(
          mib, ind, ind_is_nested, u, sub_temp, fresh_sorts_ql,
        )(s, sigma)
      }
    },
    mib.mind_packets,
  )
}

// Generate the Type of All -----------------------------------------------------------

///|
/// [rebind_applied_arity m naming_scheme key_arg cc]
fn allsch_rebind_applied_arity(
  naming_scheme : @pretyping.NamingScheme,
  key_arg : @pretyping.AccessKey,
  cc : ((AllschKeys, @pretyping.AccessKey)) -> AllschT[@kernel.Constr],
) -> AllschT[@kernel.Constr] {
  (s, sigma) => {
    // decompose the arity
    let (sigma, arg_ty) = @pretyping.LibBindingState::get_type(key_arg)(
      s, sigma,
    )
    let (sigma, (locs, hd)) = @pretyping.LibBinding::whd_decompose_prod_decls(
      arg_ty,
    )(s, sigma)
    @pretyping.LibBinding::closure_context(
      @pretyping.LibBinding::fid,
      BinderProd,
      Fresh,
      naming_scheme,
      locs,
      key_locs => {
        (s, sigma) => {
          // make args
          let (sigma, locs_tm) = @pretyping.LibBindingState::get_terms(key_locs)(
            s, sigma,
          )
          let (sigma, arg_tm) = @pretyping.LibBindingState::get_term(key_arg)(
            s, sigma,
          )
          let head = @engine.mk_app_e(arg_tm, locs_tm)
          // rebind the arity apply to the local variables
          let hd_sort = @engine.dest_sort(sigma, hd)
          let head_rev = @engine.ESorts::relevance_of_sort(hd_sort)
          let head_name = @kernel.BinderAnnot::make(Anonymous, head_rev)
          @pretyping.LibBinding::build_binder(
            @pretyping.LibBinding::fid,
            BinderProd,
            Fresh,
            naming_scheme,
            LocalAssum(head_name, head),
            key_head => cc((key_locs, key_head)),
          )(s, sigma)
        }
      },
    )(s, sigma)
  }
}

///|
/// [mkPred key_arg sort]: a fresh predicate [PA : A -> Type] given a
/// variable that is an arity.
fn allsch_mk_pred(
  key_arg : @pretyping.AccessKey,
  sort : @kernel.Constr,
) -> AllschT[@kernel.Constr] {
  allsch_rebind_applied_arity(@pretyping.LibBinding::naming_hd, key_arg, _ => {
    allsch_return(sort)
  })
}

///|
/// [mkPredHold key_arg key_pred]: the assumption that a predicate
/// [PA : A -> Type] holds, [forall a, PA a], given a variable that is an
/// arity.
fn allsch_mk_pred_hold(
  key_arg : @pretyping.AccessKey,
  key_pred : @pretyping.AccessKey,
) -> AllschT[@kernel.Constr] {
  allsch_rebind_applied_arity(@pretyping.LibBinding::naming_hd, key_arg, kk => {
    (s, sigma) => {
      let (key_locs, key_head) = kk
      // Return PA x1 ... xn a
      let (sigma, locs) = @pretyping.LibBindingState::get_terms(key_locs)(
        s, sigma,
      )
      let (sigma, head) = @pretyping.LibBindingState::get_term(key_head)(
        s, sigma,
      )
      let (sigma, pred) = @pretyping.LibBindingState::get_term(key_pred)(
        s, sigma,
      )
      (sigma, @engine.mk_app_e(pred, locs + [head]))
    }
  })
}

///|
/// [pos_uparams_to_pos_spuparams j strpos]: given the position of a uniform
/// parameter that is positive, its position among the positive uniform
/// parameters.
fn allsch_pos_uparams_to_pos_spuparams(
  j : Int32,
  strpos : @list.List[Bool],
) -> Int32 {
  let mut i = 0
  let mut n = 0
  for x in strpos {
    if x && i == j {
      return n
    } else if x {
      i = i + 1
      n = n + 1
    } else {
      i = i + 1
    }
  }
  abort("AllScheme.pos_uparams_to_pos_spuparams: assert")
}

///|
/// The keys [(key_uparams, key_preds, key_uparams_preds)].
type AllschKeyUp = (AllschKeys, AllschKeys, AllschKeys)

///|
/// [closure_uparams_preds_hold_gen ~mk_pred_hold binder uparams strpos
/// fresh_sorts cc]: closure of the uniform parameters, adding fresh
/// predicates [PA : A -> Type] for strictly positive uniform parameters,
/// and that they hold [forall a, PA a] if [mk_pred_hold].
fn[A] allsch_closure_uparams_preds_hold_gen(
  mk_pred_hold~ : Bool,
  binder : (
    @pretyping.Freshness,
    @pretyping.NamingScheme,
    @kernel.RelDecl,
    (@pretyping.AccessKey) -> AllschT[A],
  ) -> AllschT[A],
  uparams : @kernel.RelContext,
  strpos : @list.List[Bool],
  fresh_sorts : @list.List[@kernel.Sort],
  cc : ((AllschKeyUp, AllschKeys)) -> AllschT[A],
) -> AllschT[A] {
  fn aux(
    i : Int32,
    key_uparams : AllschKeys,
    key_preds : AllschKeys,
    key_uparams_preds : AllschKeys,
    key_preds_hold : AllschKeys,
    tel : @list.List[@kernel.RelDecl],
  ) -> AllschT[A] {
    match tel {
      Empty =>
        cc(
          (
            (key_uparams.rev(), key_preds.rev(), key_uparams_preds.rev()),
            key_preds_hold.rev(),
          ),
        )
      More(decl, tail=tel) =>
        // the [List.nth] failures are raised when the continuation runs,
        // as upstream
        binder(Old, @pretyping.LibBinding::naming_id, decl, key_up => {
          (s0, sigma0) => {
            let k : AllschT[A] = if decl.get_value() is Some(_) {
              aux(
                i, key_uparams, key_preds, key_uparams_preds, key_preds_hold, tel,
              )
            } else if !allsch_list_nth(strpos, i) {
              aux(
                i + 1,
                key_uparams.prepend(key_up),
                key_preds,
                key_uparams_preds.prepend(key_up),
                key_preds_hold,
                tel,
              )
            } else {
              (s, sigma) => {
                let pred_sort = allsch_list_nth(
                  fresh_sorts,
                  allsch_pos_uparams_to_pos_spuparams(i, strpos),
                )
                // create (PA : A -> s)
                let pred_id : @kernel.Name = match decl.name() {
                  Name(id) => Name("P" + id)
                  Anonymous => Anonymous
                }
                let pred_name = @kernel.BinderAnnot::make(pred_id, Relevant)
                let (sigma, pred_type) = allsch_mk_pred(key_up, Sort(pred_sort))(
                  s, sigma,
                )
                binder(
                  Fresh,
                  @pretyping.LibBinding::naming_id,
                  LocalAssum(pred_name, pred_type),
                  key_pred => {
                    // create (HPA : forall a, PA a)
                    if !mk_pred_hold {
                      aux(
                        i + 1,
                        key_uparams.prepend(key_up),
                        key_preds.prepend(key_pred),
                        key_uparams_preds.prepend(key_up).prepend(key_pred),
                        @list.List([]),
                        tel,
                      )
                    } else {
                      (s, sigma) => {
                        let pred_hold_id : @kernel.Name = match decl.name() {
                          Name(id) => Name("HP" + id)
                          Anonymous => Anonymous
                        }
                        let pred_hold_rev = @engine.ESorts::relevance_of_sort(
                          pred_sort,
                        )
                        let pred_hold_name = @kernel.BinderAnnot::make(
                          pred_hold_id, pred_hold_rev,
                        )
                        let (sigma, pred_hold_type) = allsch_mk_pred_hold(
                          key_up, key_pred,
                        )(s, sigma)
                        binder(
                          Fresh,
                          @pretyping.LibBinding::naming_id,
                          LocalAssum(pred_hold_name, pred_hold_type),
                          key_pred_hold => {
                            aux(
                              i + 1,
                              key_uparams.prepend(key_up),
                              key_preds.prepend(key_pred),
                              key_uparams_preds
                              .prepend(key_up)
                              .prepend(key_pred),
                              key_preds_hold.prepend(key_pred_hold),
                              tel,
                            )
                          },
                        )(s, sigma)
                      }
                    }
                  },
                )(s, sigma)
              }
            }
            k(s0, sigma0)
          }
        })
    }
  }

  aux(
    0,
    @list.List([]),
    @list.List([]),
    @list.List([]),
    @list.List([]),
    uparams.decls.rev(),
  )
}

///|
/// [closure_uparams_preds fid binder uparams strpos fresh_sorts cc]
fn allsch_closure_uparams_preds(
  binder : @pretyping.LibBindingBinder,
  uparams : @kernel.RelContext,
  strpos : @list.List[Bool],
  fresh_sorts : @list.List[@kernel.Sort],
  cc : (AllschKeyUp) -> AllschT[@kernel.Constr],
) -> AllschT[@kernel.Constr] {
  allsch_closure_uparams_preds_hold_gen(
    mk_pred_hold=false,
    (fresh, naming, decl, k) => {
      @pretyping.LibBinding::build_binder(
        @pretyping.LibBinding::fid,
        binder,
        fresh,
        naming,
        decl,
        k,
      )
    },
    uparams,
    strpos,
    fresh_sorts,
    x => cc(x.0),
  )
}

///|
/// [context_uparams_preds uparams strpos fresh_sorts cc]
fn[A] allsch_context_uparams_preds(
  uparams : @kernel.RelContext,
  strpos : @list.List[Bool],
  fresh_sorts : @list.List[@kernel.Sort],
  cc : (AllschKeyUp) -> AllschT[A],
) -> AllschT[A] {
  allsch_closure_uparams_preds_hold_gen(
    mk_pred_hold=false,
    (fresh, naming, decl, k) => {
      @pretyping.LibBinding::add_decl(fresh, naming, decl, k)
    },
    uparams,
    strpos,
    fresh_sorts,
    x => cc(x.0),
  )
}

// Generate the Type of the [all] predicate --------------------------------------

///|
/// [gen_all_type_param kn pos_ind u mib key_uparams key_nuparams
/// return_sort]: the type of the [all] predicate, provided the parameters
/// have already been quantified.
fn allsch_gen_all_type_param(
  kn : @kernel.MutInd,
  pos_ind : Int32,
  u : @kernel.Instance,
  mib : @kernel.MutualInductiveBody,
  key_uparams : AllschKeys,
  key_nuparams : AllschKeys,
  return_sort : @kernel.Constr,
) -> AllschT[@kernel.Constr] {
  // Closure uparams and predicates, nuparams and indices
  let ind = mib.mind_packets[pos_ind]
  allsch_closure_indices(
    @pretyping.LibBinding::fid,
    BinderProd,
    Fresh,
    @pretyping.LibBinding::naming_hd,
    ind,
    u,
    key_indices => {
      (s, sigma) => {
        // Bind the inductive
        let (sigma, ind_rev) = @pretyping.LibBinding::ind_relevance(ind, u)(
          s, sigma,
        )
        let ind_name = @kernel.BinderAnnot::make(Anonymous, ind_rev)
        let (sigma, ind_term) = @pretyping.LibBinding::make_ind(
          ({ mind: kn, idx: pos_ind, }, u),
          key_uparams,
          key_nuparams,
          key_indices,
        )(s, sigma)
        @pretyping.LibBinding::make_binder(
          @pretyping.LibBinding::fid,
          BinderProd,
          @pretyping.LibBinding::naming_hd_fresh,
          ind_name,
          ind_term,
          _ => allsch_return(return_sort),
        )(s, sigma)
      }
    },
  )
}

///|
/// [gen_all_type kn pos_ind u mib uparams strpos fresh_sorts nuparams
/// return_sort]
fn allsch_gen_all_type(
  kn : @kernel.MutInd,
  pos_ind : Int32,
  u : @kernel.Instance,
  mib : @kernel.MutualInductiveBody,
  uparams : @kernel.RelContext,
  strpos : @list.List[Bool],
  fresh_sorts : @list.List[@kernel.Sort],
  nuparams : @kernel.RelContext,
  return_sort : @kernel.Constr,
) -> AllschT[@kernel.Constr] {
  allsch_closure_uparams_preds(BinderProd, uparams, strpos, fresh_sorts, ku => {
    let (key_uparams, _, _) = ku
    allsch_closure_nuparams(
      @pretyping.LibBinding::fid,
      BinderProd,
      @pretyping.LibBinding::naming_id,
      nuparams,
      key_nuparams => {
        allsch_gen_all_type_param(
          kn, pos_ind, u, mib, key_uparams, key_nuparams, return_sort,
        )
      },
    )
  })
}

///|
/// [add_inductive kn u mib return_sorts uparams strpos fresh_sorts nuparams
/// cc]: adds the [one_inductive_body]s of the [all] predicate in the
/// context.
fn[A] allsch_add_inductive(
  kn : @kernel.MutInd,
  u : @kernel.Instance,
  mib : @kernel.MutualInductiveBody,
  return_sorts : Array[@kernel.Constr],
  uparams : @kernel.RelContext,
  strpos : @list.List[Bool],
  fresh_sorts : @list.List[@kernel.Sort],
  nuparams : @kernel.RelContext,
  cc : (AllschKeys) -> AllschT[A],
) -> AllschT[A] {
  (s, sigma) => {
    let (sigma, cxt) = @pretyping.LibBindingState::array_map2i(
      (pos_ind, ind, return_sort) => {
        (s, sigma) => {
          let (sigma, ind_rev) = @pretyping.LibBinding::ind_relevance(ind, u)(
            s, sigma,
          )
          let (sigma, ind_type) = allsch_gen_all_type(
            kn, pos_ind, u, mib, uparams, strpos, fresh_sorts, nuparams, return_sort,
          )(s, sigma)
          (
            sigma,
            @kernel.RelDecl::LocalAssum(
              @kernel.BinderAnnot::make(Anonymous, ind_rev),
              ind_type,
            ),
          )
        }
      },
      mib.mind_packets,
      return_sorts,
    )(s, sigma)
    @pretyping.LibBinding::add_context(
      Fresh,
      @pretyping.LibBinding::naming_id,
      { decls: @list.List(cxt).rev(), },
      cc,
    )(s, sigma)
  }
}

// Generate the Type of the New Constructors --------------------------------------

///|
/// [compute_pred to_compute f i x]: recursively computes the predicate;
/// [None] if it is not nested.
fn allsch_compute_pred(
  to_compute : Bool,
  f : (@pretyping.AccessKey, @kernel.Constr) -> AllschT[@kernel.Constr?],
  _i : Int32,
  x : @kernel.Constr,
) -> AllschT[@kernel.Constr?] {
  if to_compute {
    (s, sigma) => {
      let (sigma, (locs, head)) = @pretyping.LibBinding::decompose_lambda_decls(
        x,
      )(s, sigma)
      @pretyping.LibBinding::closure_context(
        @pretyping.LibBinding::fopt,
        BinderLambda,
        Fresh,
        @pretyping.LibBinding::naming_id,
        locs,
        _ => {
          (s, sigma) => {
            // create new variable
            let (sigma, head_sort) = @pretyping.LibBinding::retyping_sort_of(
              head,
            )(s, sigma)
            let arg_rev = @engine.ESorts::relevance_of_sort(head_sort)
            let arg_name = @kernel.BinderAnnot::make(Anonymous, arg_rev)
            @pretyping.LibBinding::make_binder(
              @pretyping.LibBinding::fopt,
              BinderLambda,
              @pretyping.LibBinding::naming_id,
              arg_name,
              head,
              key_arg => {
                (s, sigma) => {
                  let (sigma, arg_type) = @pretyping.LibBindingState::get_type(
                    key_arg,
                  )(s, sigma)
                  // compute rec call
                  f(key_arg, arg_type)(s, sigma)
                }
              },
            )(s, sigma)
          }
        },
      )(s, sigma)
    }
  } else {
    allsch_return(None)
  }
}

///|
/// [compute_pred_eta to_compute f i x]
fn allsch_compute_pred_eta(
  to_compute : Bool,
  f : (@pretyping.AccessKey, @kernel.Constr) -> AllschT[@kernel.Constr?],
  i : Int32,
  x : @kernel.Constr,
) -> AllschT[@kernel.Constr?] {
  (s, sigma) => {
    let (sigma, res) = allsch_compute_pred(to_compute, f, i, x)(s, sigma)
    let res = res.map(c => @pretyping.shrink_eta(sigma, c))
    (sigma, res)
  }
}

///|
/// [type ('a, 'b) vars_or_kn]: refers to the inductive blocks either
/// through variables or through their [MutInd.t].
priv enum AllschVarsOrKn {
  IndIsVars(AllschKeys)
  IndIsKn((@kernel.Constant, @kernel.Instance))
}

///|
/// [make_rec_call_hyp cache kn pos_ind mib rep_inds key_up strpos ualg
/// key_arg arg_type]: computes the new argument.
fn allsch_make_rec_call_hyp(
  cache : @pretyping.WarningSchemeAllCache,
  kn : @kernel.MutInd,
  pos_ind : Int32,
  mib : @kernel.MutualInductiveBody,
  rep_inds : AllschVarsOrKn,
  key_up : AllschKeyUp,
  strpos : @list.List[Bool],
  ualg : @kernel.Constr?,
  key_arg : @pretyping.AccessKey,
  arg_type : @kernel.Constr,
) -> AllschT[@kernel.Constr?] {
  let (key_uparams, key_preds, key_uparams_preds) = key_up
  (s, sigma) => {
    // Decompose the argument, rebind local variables and compute the
    // argument
    let (sigma, (locs, head)) = @pretyping.view_argument(
      kn, mib, key_uparams, strpos, arg_type,
    )(s, sigma)
    @pretyping.LibBinding::closure_context(
      @pretyping.LibBinding::fopt,
      BinderProd,
      Fresh,
      @pretyping.LibBinding::naming_id,
      locs,
      key_locals => {
        (s, sigma) => {
          let (sigma, arg_term) = @pretyping.LibBindingState::get_term(key_arg)(
            s, sigma,
          )
          let (sigma, locs_term) = @pretyping.LibBindingState::get_terms(
            key_locals,
          )(s, sigma)
          let inst_arg = @engine.mk_app_e(arg_term, locs_term)
          // Match head
          match head {
            ArgIsSPUparam(pos_uparam, iargs) => {
              let pos_in_keys = allsch_pos_uparams_to_pos_spuparams(
                pos_uparam, strpos,
              )
              let (sigma, pred_tm) = @pretyping.LibBindingState::geti_term(
                key_preds, pos_in_keys,
              )(s, sigma)
              let pred = @engine.mk_app_e(pred_tm, iargs + [inst_arg])
              (sigma, Some(pred))
            }
            ArgIsInd(pos_ind_block, inst_nuparams, inst_indices) => {
              let (sigma, inst_uparams_preds) = @pretyping.LibBindingState::get_terms(
                key_uparams_preds,
              )(s, sigma)
              let ind_args = inst_uparams_preds +
                inst_nuparams +
                inst_indices +
                [inst_arg]
              match rep_inds {
                IndIsVars(key_inds) => {
                  let (sigma, ind) = @pretyping.LibBindingState::geti_term(
                    key_inds, pos_ind_block,
                  )(s, sigma)
                  (sigma, Some(@engine.mk_app_e(ind, ind_args)))
                }
                IndIsKn((kn_all, u_all)) =>
                  (
                    sigma,
                    Some(
                      @engine.mk_app_e(
                        @engine.mk_ind_u({ mind: kn_all, idx: pos_ind, }, u_all),
                        ind_args,
                      ),
                    ),
                  )
              }
            }
            ArgIsNested(
              nested_container,
              nested_strpos,
              uparams_nested,
              inst_uparams,
              inst_nuparams_indices,
            ) => {
              // eta expand arguments
              let (sigma, inst_uparams) = @pretyping.LibBinding::eta_expand_instantiation(
                inst_uparams, uparams_nested,
              )(s, sigma)
              // Compute the recursive predicates
              let compute_pred = (i : Int32, x : @kernel.Constr, b : Bool) => {
                allsch_compute_pred_eta(
                  b,
                  (k, t) => {
                    allsch_make_rec_call_hyp(
                      cache, kn, pos_ind, mib, rep_inds, key_up, strpos, ualg, k,
                      t,
                    )
                  },
                  i,
                  x,
                )
              }
              let (sigma, rec_preds) = @pretyping.LibBindingState::array_map2i(
                compute_pred,
                inst_uparams,
                nested_strpos.to_array(),
              )(s, sigma)
              // If at least one argument is nested, lookup the sparse
              // parametricity
              let args_are_nested = rec_preds.map(o => o is Some(_))
              if args_are_nested.all(b => !b) {
                (sigma, None)
              } else {
                match
                  @pretyping.lookup_all(
                    { mind: kn, idx: pos_ind, },
                    nested_container,
                    @list.List(args_are_nested),
                  ) {
                  Err(warn) => {
                    @pretyping.WarningSchemeAll::warn(warn, cache)
                    (sigma, None)
                  }
                  Ok((partial_nesting, ref_pred)) => {
                    // Create: all A0 PA0 ... An PAn B0 ... Bm i0 ... il
                    // (arg a0 ... an)
                    let (sigma, rec_hyp) = @pretyping.make_all_predicate(
                      partial_nesting~,
                      ref_pred,
                      nested_strpos,
                      inst_uparams,
                      rec_preds,
                      inst_nuparams_indices,
                      inst_arg,
                    )(s, sigma)
                    // Add constraints with return sort
                    match ualg {
                      None => (sigma, Some(rec_hyp))
                      Some(ualg) => {
                        let (sigma, jud) = @pretyping.LibBinding::retyping_judgment_of(
                          rec_hyp,
                        )(s, sigma)
                        let (sigma, _) = @pretyping.LibBinding::typing_check_actual_type(
                          jud, ualg,
                        )(s, sigma)
                        (sigma, Some(rec_hyp))
                      }
                    }
                  }
                }
              }
            }
            _ => (sigma, None)
          }
        }
      },
    )(s, sigma)
  }
}

///|
/// [make_rec_call_cc cache kn pos_ind mib key_inds key_up strpos ualg _
/// key_arg cc]: creates and binds the recursive call.
fn allsch_make_rec_call_cc(
  cache : @pretyping.WarningSchemeAllCache,
  kn : @kernel.MutInd,
  pos_ind : Int32,
  mib : @kernel.MutualInductiveBody,
  key_inds : AllschKeys,
  key_up : AllschKeyUp,
  strpos : @list.List[Bool],
  ualg : @kernel.Constr?,
  key_arg : @pretyping.AccessKey,
  cc : (AllschKeys) -> AllschT[@kernel.Constr],
) -> AllschT[@kernel.Constr] {
  (s, sigma) => {
    let (sigma, arg_type) = @pretyping.LibBindingState::get_type(key_arg)(
      s, sigma,
    )
    let (sigma, rec_call) = allsch_make_rec_call_hyp(
      cache,
      kn,
      pos_ind,
      mib,
      IndIsVars(key_inds),
      key_up,
      strpos,
      ualg,
      key_arg,
      arg_type,
    )(s, sigma)
    match rec_call {
      None => cc(@list.List([key_arg]))(s, sigma)
      Some(rec_hyp) => {
        // Compute the relevance after the instantiation
        let (sigma, rec_hyp_sort) = @pretyping.LibBinding::retyping_sort_of(
          rec_hyp,
        )(s, sigma)
        let rec_hyp_rev = @engine.ESorts::relevance_of_sort(rec_hyp_sort)
        let rec_hyp_name = @kernel.BinderAnnot::make(Anonymous, rec_hyp_rev)
        @pretyping.LibBinding::make_binder(
          @pretyping.LibBinding::fid,
          BinderProd,
          @pretyping.LibBinding::naming_id,
          rec_hyp_name,
          rec_hyp,
          _ => cc(@list.List([key_arg])),
        )(s, sigma)
      }
    }
  }
}

///|
/// [closure_args_and_rec_call cache kn pos_ind mib key_inds key_up strpos
/// ualg args cc]: closure of the arguments, and of the recursive calls, if
/// any.
fn allsch_closure_args_and_rec_call(
  cache : @pretyping.WarningSchemeAllCache,
  kn : @kernel.MutInd,
  pos_ind : Int32,
  mib : @kernel.MutualInductiveBody,
  key_inds : AllschKeys,
  key_up : AllschKeyUp,
  strpos : @list.List[Bool],
  ualg : @kernel.Constr?,
  args : @kernel.RelContext,
  cc : (AllschKeys) -> AllschT[@kernel.Constr],
) -> AllschT[@kernel.Constr] {
  @pretyping.LibBinding::read_by_decl(
    args,
    (decl, k) => {
      @pretyping.LibBinding::build_binder(
        @pretyping.LibBinding::fid,
        BinderProd,
        Old,
        @pretyping.LibBinding::naming_hd,
        decl,
        k,
      )
    },
    (_, _, cc) => cc(@list.List([])),
    (_, key_arg, cc) => {
      allsch_make_rec_call_cc(
        cache, kn, pos_ind, mib, key_inds, key_up, strpos, ualg, key_arg, cc,
      )
    },
    cc,
  )
}

///|
/// [gen_all_type_ctor cache kn pos_ind u mib key_inds key_up strpos
/// key_nuparams ualg pos_ctor ctor]: the type of a constructor of the
/// [all] predicate, supposing the parameters have already been quantified:
/// [forall [args + rec], Ind (UP+PRED) NUP IND (cst up nup args)].
fn allsch_gen_all_type_ctor(
  cache : @pretyping.WarningSchemeAllCache,
  kn : @kernel.MutInd,
  pos_ind : Int32,
  u : @kernel.Instance,
  mib : @kernel.MutualInductiveBody,
  key_inds : AllschKeys,
  key_up : AllschKeyUp,
  strpos : @list.List[Bool],
  key_nuparams : AllschKeys,
  ualg : @kernel.Constr?,
  pos_ctor : Int32,
  ctor : (@kernel.RelContext, @kernel.Constr),
) -> AllschT[@kernel.Constr] {
  let (key_uparams, _, key_uparams_preds) = key_up
  (s, sigma) => {
    let (sigma, (args, indices)) = @pretyping.LibBinding::get_args(mib, u, ctor)(
      s, sigma,
    )
    allsch_closure_args_and_rec_call(
      cache,
      kn,
      pos_ind,
      mib,
      key_inds,
      key_up,
      strpos,
      ualg,
      args,
      key_args => {
        (s, sigma) => {
          // Build the new inductive
          let (sigma, ind) = @pretyping.LibBindingState::geti_term(
            key_inds, pos_ind,
          )(s, sigma)
          let (sigma, inst_uparams_preds) = @pretyping.LibBindingState::get_terms(
            key_uparams_preds,
          )(s, sigma)
          let (sigma, inst_nuparams) = @pretyping.LibBindingState::get_terms(
            key_nuparams,
          )(s, sigma)
          let (sigma, inst_indices) = @pretyping.LibBindingState::array_mapi(
            (_, c) => @pretyping.LibBindingState::weaken(c),
            indices,
          )(s, sigma)
          let ind = @engine.mk_app_e(
            ind,
            inst_uparams_preds + inst_nuparams + inst_indices,
          )
          // Builds the constructor
          let (sigma, cst_args) = @pretyping.LibBindingState::get_terms(
            key_args,
          )(s, sigma)
          let (sigma, cst) = @pretyping.LibBinding::make_cst(
            ({ mind: kn, idx: pos_ind, }, u),
            pos_ctor,
            key_uparams,
            key_nuparams,
            cst_args,
          )(s, sigma)
          // Return
          (sigma, @engine.mk_app_e(ind, [cst]))
        }
      },
    )(s, sigma)
  }
}

// Make Entries -----------------------------------------------------------------------

///|
/// [gen_all_one_ind cache suffix kn pos_ind ind u mib return_sorts key_inds
/// key_up strpos key_nuparams]: the [one_inductive_entry] of the [all]
/// predicate.
fn allsch_gen_all_one_ind(
  cache : @pretyping.WarningSchemeAllCache,
  suffix : String,
  kn : @kernel.MutInd,
  pos_ind : Int32,
  ind : @kernel.OneInductiveBody,
  u : @kernel.Instance,
  mib : @kernel.MutualInductiveBody,
  return_sorts : Array[(@kernel.Constr?, @kernel.Constr)],
  key_inds : AllschKeys,
  key_up : AllschKeyUp,
  strpos : @list.List[Bool],
  key_nuparams : AllschKeys,
) -> AllschT[@kernel.OneInductiveEntry] {
  (s, sigma) => {
    let (ulag, return_sort) = return_sorts[pos_ind]
    let ind_id = @engine.add_suffix(ind.mind_typename, suffix)
    let (sigma, ind_type) = allsch_gen_all_type_param(
      kn,
      pos_ind,
      u,
      mib,
      key_up.0,
      key_nuparams,
      return_sort,
    )(s, sigma)
    let ctors_id = ind.mind_consnames.map(x => @engine.add_suffix(x, suffix))
    let (sigma, ctors_type) = @pretyping.LibBindingState::array_mapi(
      (pos_ctor, ctor) => {
        allsch_gen_all_type_ctor(
          cache, kn, pos_ind, u, mib, key_inds, key_up, strpos, key_nuparams, ulag,
          pos_ctor, ctor,
        )
      },
      ind.mind_nf_lc,
    )(s, sigma)
    (
      sigma,
      {
        mind_entry_typename: ind_id,
        mind_entry_arity: @engine.to_constr(sigma, ind_type),
        mind_entry_consnames: ctors_id,
        mind_entry_lc: ctors_type.map(c => @engine.to_constr(sigma, c)),
      },
    )
  }
}

///|
/// [CVars.subst_univs_level_context]
fn allsch_subst_univs_level_context(
  usubst : @kernel.SortLevelSubst,
  ctx : @kernel.RelContext,
) -> @kernel.RelContext {
  let subst_annot = (na : @kernel.BinderAnnot) => {
    ..na,
    relevance: @kernel.subst_sort_level_relevance(usubst, na.relevance),
  }
  {
    decls: ctx.decls.map(d => {
      // [RelDecl.map_relevance (UVars.subst_sort_level_relevance s)]
      let d : @kernel.RelDecl = match d {
        LocalAssum(na, t) => LocalAssum(subst_annot(na), t)
        LocalDef(na, b, t) => LocalDef(subst_annot(na), b, t)
      }
      d.map(c => @kernel.subst_univs_level_constr(usubst, c))
    }),
  }
}

///|
fn allsch_generate_all_aux(
  cache : @pretyping.WarningSchemeAllCache,
  suffix : String,
  kn : @kernel.MutInd,
  u : @kernel.Instance,
  sub_temp : @kernel.TemplateSubst?,
  mib : @kernel.MutualInductiveBody,
  uparams : @kernel.RelContext,
  strpos : @list.List[Bool],
  nuparams : @kernel.RelContext,
) -> AllschT[(@engine.UState, @kernel.MutualInductiveEntry)] {
  (s, sigma) => {
    // create fresh sorts, and return types
    let (sigma, fresh_sorts_ql) = allsch_create_fresh_sorts_ql(strpos)(s, sigma)
    let (sigma, return_sorts) = allsch_compute_return_sort(
      kn, u, sub_temp, mib, uparams, nuparams, strpos, fresh_sorts_ql,
    )(s, sigma)
    let fresh_sorts = fresh_sorts_ql.map(p => @kernel.Sort::VSort(p.0, p.1))
    // uparams + preds, nuparams and recover the context of parameters
    allsch_add_inductive(
      kn,
      u,
      mib,
      return_sorts.map(p => p.1),
      uparams,
      strpos,
      fresh_sorts,
      nuparams,
      key_inds => {
        allsch_context_uparams_preds(uparams, strpos, fresh_sorts, key_up => {
          allsch_add_context_nuparams(
            @pretyping.LibBinding::naming_id,
            nuparams,
            key_nuparams => {
              (s, sigma) => {
                let (sigma, current_context) = @pretyping.LibBindingState::get_context()(
                  s, sigma,
                )
                let n = current_context.decls.length() -
                  mib.mind_packets.length()
                if n < 0 {
                  abort("Failure: List.chop")
                }
                let ctxt_params : @kernel.RelContext = {
                  decls: current_context.decls.take(n),
                }
                // create the inductive body
                let (sigma, ind_bodies) = @pretyping.LibBindingState::array_mapi(
                  (pos_ind, ind) => {
                    allsch_gen_all_one_ind(
                      cache, suffix, kn, pos_ind, ind, u, mib, return_sorts, key_inds,
                      key_up, strpos, key_nuparams,
                    )
                  },
                  mib.mind_packets,
                )(s, sigma)
                // universes
                let uctx = sigma.ustate()
                allsch_dbg(() => {
                  @lib.str("Before Simpl, Ustate.t = ") +
                  sigma.ustate().pr() +
                  @lib.str("\n")
                })
                let uctx = uctx.collapse_sort_variables(only_above_prop=true)
                let uctx = uctx.normalize_variables()
                let uctx = uctx.minimize()
                allsch_dbg(() => {
                  @lib.str("After Simpl, Ustate.t = ") +
                  sigma.ustate().pr() +
                  @lib.str("\n")
                })
                let (inst, auctx) = @kernel.abstract_universes(uctx.context())
                let usubst = @kernel.make_instance_subst(inst)
                let nf_univs = (c : @kernel.Constr) => {
                  @kernel.subst_univs_level_constr(usubst, uctx.nf_universes(c))
                }
                let ind_bodies = ind_bodies.map(ind => {
                  ..ind,
                  mind_entry_arity: nf_univs(ind.mind_entry_arity),
                  mind_entry_lc: ind.mind_entry_lc.map(nf_univs),
                })
                // build mentry
                let mie : @kernel.MutualInductiveEntry = {
                  let (_qlen, ulen) = uctx.context().size()
                  let mind_entry_params = allsch_subst_univs_level_context(
                    usubst,
                    @engine.to_rel_context(sigma, ctxt_params),
                  )
                  {
                    mind_entry_record: None,
                    mind_entry_finite: mib.mind_finite,
                    mind_entry_params,
                    mind_entry_inds: ind_bodies,
                    mind_entry_universes: Polymorphic_ind_entry(auctx),
                    mind_entry_variance: Some(Array::make(ulen, None)),
                    mind_entry_private: mib.mind_private,
                  }
                }
                // DEBUG FUNCTIONS
                let env = s.env
                let sigma2 = sigma.set_ustate(uctx)
                allsch_dbg(() => {
                  let params = mie.mind_entry_params
                  let ind = mie.mind_entry_inds[0]
                  let ind_ty = ind.mind_entry_arity
                  let ctors_ty = ind.mind_entry_lc
                  let mut pp = @lib.str("Type Sparse Parametricity = ") +
                    @engine.Internal::print_constr_env(
                      env,
                      sigma2,
                      @engine.it_mk_prod_or_letin_e(ind_ty, params),
                    ) +
                    @lib.fnl()
                  for i, ty_cst in ctors_ty {
                    if i > 0 {
                      pp = pp + @lib.fnl()
                    }
                    pp = pp +
                      @lib.str("Type Constructor ") +
                      @lib.str(" = ") +
                      @engine.Internal::print_constr_env(
                        env,
                        sigma2,
                        @engine.it_mk_prod_or_letin_e(ty_cst, params),
                      ) +
                      @lib.fnl()
                  }
                  pp
                })
                // RETURN
                (sigma, (uctx, mie))
              }
            },
          )
        })
      },
    )(s, sigma)
  }
}

///|
fn allsch_pr_strpos(strpos : @list.List[Bool]) -> @lib.Pp {
  @lib.prlist_with_sep(() => @lib.str(", "), b => @lib.bool(b), strpos)
}

///|
/// [generate_all_predicate env sigma kn u mib strpos suffix]: the universe
/// state and the inductive entry of the [all] predicate.
pub fn generate_all_predicate(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  kn : @kernel.MutInd,
  u : @kernel.Instance,
  mib : @kernel.MutualInductiveBody,
  strpos : @list.List[Bool],
  suffix : String,
) -> (@engine.UState, @kernel.MutualInductiveEntry) raise {
  let cache = @pretyping.WarningSchemeAll::empty_cache()
  let (sigma, uparams, nuparams, sub_temp) = allsch_get_params_sep(
    sigma, mib, u,
  )
  allsch_dbg(() => @lib.str("strpos = ") + allsch_pr_strpos(strpos))
  let (_, (uctx, mie)) = @pretyping.LibBindingState::run(
    env,
    sigma,
    allsch_generate_all_aux(
      cache, suffix, kn, u, sub_temp, mib, uparams, strpos, nuparams,
    ),
  )
  (uctx, mie)
}

// Generate the Theorem for the All Predicate ----------------------------------------

///|
/// [make_ind_typing (kn, pos_ind) u key_uparams key_nuparams key_indices]
fn allsch_make_ind_typing(
  ind : @kernel.Inductive,
  u : @kernel.Instance,
  key_uparams : AllschKeys,
  key_nuparams : AllschKeys,
  key_indices : AllschKeys,
) -> AllschT[@kernel.Constr] {
  let t_ind = @engine.mk_ind_u(ind, u)
  (s, sigma) => {
    let (sigma, inst_ind) = @pretyping.LibBindingState::get_terms(
      key_uparams.concat(key_nuparams).concat(key_indices),
    )(s, sigma)
    @pretyping.LibBinding::typing_checked_appvect(t_ind, inst_ind)(s, sigma)
  }
}

///|
/// [make_ccl kn_nested pos_ind u_all key_uparams_preds key_nuparams
/// key_indices key_VarMatch]
fn allsch_make_ccl(
  kn_nested : @kernel.MutInd,
  pos_ind : Int32,
  u_all : @kernel.Instance,
  key_uparams_preds : AllschKeys,
  key_nuparams : AllschKeys,
  key_indices : AllschKeys,
  key_var_match : @pretyping.AccessKey,
) -> AllschT[@kernel.Constr] {
  allsch_make_ind_typing(
    { mind: kn_nested, idx: pos_ind, },
    u_all,
    key_uparams_preds,
    key_nuparams,
    key_indices.concat(@list.List([key_var_match])),
  )
}

///|
/// [return_type kn kn_nested pos_ind u u_all mib key_uparams
/// key_uparams_preds nuparams]
fn allsch_return_type(
  kn : @kernel.MutInd,
  kn_nested : @kernel.MutInd,
  pos_ind : Int32,
  u : @kernel.Instance,
  u_all : @kernel.Instance,
  mib : @kernel.MutualInductiveBody,
  key_uparams : AllschKeys,
  key_uparams_preds : AllschKeys,
  nuparams : @kernel.RelContext,
) -> AllschT[@kernel.Constr] {
  allsch_closure_nuparams(
    @pretyping.LibBinding::fid,
    BinderProd,
    @pretyping.LibBinding::naming_id,
    nuparams,
    key_nuparams => {
      // Closure uparams and predicates, nuparams and indices
      let ind = mib.mind_packets[pos_ind]
      allsch_closure_indices(
        @pretyping.LibBinding::fid,
        BinderProd,
        Fresh,
        @pretyping.LibBinding::naming_hd,
        ind,
        u,
        key_indices => {
          (s, sigma) => {
            // Bind the inductive
            let (sigma, ind_rev) = @pretyping.LibBinding::ind_relevance(ind, u)(
              s, sigma,
            )
            let ind_name = @kernel.BinderAnnot::make(Anonymous, ind_rev)
            let (sigma, ind_term) = @pretyping.LibBinding::make_ind(
              ({ mind: kn, idx: pos_ind, }, u),
              key_uparams,
              key_nuparams,
              key_indices,
            )(s, sigma)
            @pretyping.LibBinding::make_binder(
              @pretyping.LibBinding::fid,
              BinderProd,
              @pretyping.LibBinding::naming_hd_fresh,
              ind_name,
              ind_term,
              key_var_match => {
                // Return the sort of the inductive
                allsch_make_ccl(
                  kn_nested, pos_ind, u_all, key_uparams_preds, key_nuparams, key_indices,
                  key_var_match,
                )
              },
            )(s, sigma)
          }
        },
      )
    },
  )
}

///|
/// [make_rec_call_proof cache kn knu pos_ind mib key_up key_preds_hold
/// key_fixs strpos key_arg arg_type]
fn allsch_make_rec_call_proof(
  cache : @pretyping.WarningSchemeAllCache,
  kn : @kernel.MutInd,
  knu : (@kernel.Constant, @kernel.Instance),
  pos_ind : Int32,
  mib : @kernel.MutualInductiveBody,
  key_up : AllschKeyUp,
  key_preds_hold : AllschKeys,
  key_fixs : AllschKeys,
  strpos : @list.List[Bool],
  key_arg : @pretyping.AccessKey,
  arg_type : @kernel.Constr,
) -> AllschT[@kernel.Constr?] {
  let (key_uparams, _, _) = key_up
  (s, sigma) => {
    // Decompose the argument, rebind local variables and compute the
    // argument
    let (sigma, (locs, head)) = @pretyping.view_argument(
      kn, mib, key_uparams, strpos, arg_type,
    )(s, sigma)
    @pretyping.LibBinding::closure_context(
      @pretyping.LibBinding::fopt,
      BinderLambda,
      Fresh,
      @pretyping.LibBinding::naming_id,
      locs,
      key_locals => {
        (s, sigma) => {
          let (sigma, arg_term) = @pretyping.LibBindingState::get_term(key_arg)(
            s, sigma,
          )
          let (sigma, locs_term) = @pretyping.LibBindingState::get_terms(
            key_locals,
          )(s, sigma)
          let inst_arg = @engine.mk_app_e(arg_term, locs_term)
          // match head
          match head {
            ArgIsSPUparam(pos_uparam, iargs) => {
              let pos_in_keys = allsch_pos_uparams_to_pos_spuparams(
                pos_uparam, strpos,
              )
              let (sigma, pred_hold_tm) = @pretyping.LibBindingState::geti_term(
                key_preds_hold, pos_in_keys,
              )(s, sigma)
              let rec_hyp_proof = @engine.mk_app_e(
                pred_hold_tm,
                iargs + [inst_arg],
              )
              (sigma, Some(rec_hyp_proof))
            }
            ArgIsInd(pos_ind_block, inst_nuparams, inst_indices) => {
              // Fi B0 ... Bm i0 ... il (x a0 ... an)
              let (sigma, fix) = @pretyping.LibBindingState::geti_term(
                key_fixs, pos_ind_block,
              )(s, sigma)
              (
                sigma,
                Some(
                  @engine.mk_app_e(
                    fix,
                    inst_nuparams + inst_indices + [inst_arg],
                  ),
                ),
              )
            }
            ArgIsNested(
              nested_container,
              nested_strpos,
              uparams_nested,
              inst_uparams,
              inst_nuparams_indices,
            ) => {
              // eta expand arguments
              let (sigma, inst_uparams) = @pretyping.LibBinding::eta_expand_instantiation(
                inst_uparams, uparams_nested,
              )(s, sigma)
              // Compute the recursive predicates, and their proofs
              let compute_pred_preds = (i : Int32, x : @kernel.Constr, b : Bool) => {
                allsch_compute_pred_eta(
                  b,
                  (k, t) => {
                    allsch_make_rec_call_hyp(
                      cache,
                      kn,
                      pos_ind,
                      mib,
                      IndIsKn(knu),
                      key_up,
                      strpos,
                      None,
                      k,
                      t,
                    )
                  },
                  i,
                  x,
                )
              }
              let (sigma, rec_preds) = @pretyping.LibBindingState::array_map2i(
                compute_pred_preds,
                inst_uparams,
                nested_strpos.to_array(),
              )(s, sigma)
              let compute_pred_holds = (i : Int32, x : @kernel.Constr, b : Bool) => {
                allsch_compute_pred_eta(
                  b,
                  (k, t) => {
                    allsch_make_rec_call_proof(
                      cache, kn, knu, pos_ind, mib, key_up, key_preds_hold, key_fixs,
                      strpos, k, t,
                    )
                  },
                  i,
                  x,
                )
              }
              let (sigma, rec_preds_hold) = @pretyping.LibBindingState::array_map2i(
                compute_pred_holds,
                inst_uparams,
                nested_strpos.to_array(),
              )(s, sigma)
              // If at least one argument is nested, lookup the local
              // fundamental theorem
              let args_are_nested = rec_preds_hold.map(o => o is Some(_))
              if args_are_nested.all(b => !b) {
                (sigma, None)
              } else {
                match
                  @pretyping.lookup_all_theorem(
                    { mind: kn, idx: pos_ind, },
                    nested_container,
                    @list.List(args_are_nested),
                  ) {
                  Err(warn) => {
                    @pretyping.WarningSchemeAll::warn(warn, cache)
                    (sigma, None)
                  }
                  Ok((partial_nesting, _, ref_thm)) => {
                    let (sigma, rec_hyp_proof) = @pretyping.make_all_theorem(
                      partial_nesting~,
                      ref_thm,
                      nested_strpos,
                      inst_uparams,
                      rec_preds,
                      rec_preds_hold,
                      inst_nuparams_indices,
                      inst_arg,
                    )(s, sigma)
                    (sigma, Some(rec_hyp_proof))
                  }
                }
              }
            }
            _ => (sigma, None)
          }
        }
      },
    )(s, sigma)
  }
}

///|
/// [compute_args_fix cache kn knu pos_ind mib key_up key_preds_hold key_fixs
/// strpos key_args]
fn allsch_compute_args_fix(
  cache : @pretyping.WarningSchemeAllCache,
  kn : @kernel.MutInd,
  knu : (@kernel.Constant, @kernel.Instance),
  pos_ind : Int32,
  mib : @kernel.MutualInductiveBody,
  key_up : AllschKeyUp,
  key_preds_hold : AllschKeys,
  key_fixs : AllschKeys,
  strpos : @list.List[Bool],
  key_args : AllschKeys,
) -> AllschT[@list.List[@kernel.Constr]] {
  (s, sigma) => {
    // [CList.fold_right_i] building the monadic computation: when run, the
    // last argument is processed first.
    let keys = key_args.to_array()
    let mut sigma = sigma
    let mut acc : @list.List[@kernel.Constr] = @list.List([])
    for i = keys.length() - 1; i >= 0; i = i - 1 {
      let key_arg = keys[i]
      let (sigma1, arg_term) = @pretyping.LibBindingState::get_term(key_arg)(
        s, sigma,
      )
      let (sigma1, arg_type) = @pretyping.LibBindingState::get_type(key_arg)(
        s, sigma1,
      )
      let (sigma1, rec_call_proof) = allsch_make_rec_call_proof(
        cache, kn, knu, pos_ind, mib, key_up, key_preds_hold, key_fixs, strpos, key_arg,
        arg_type,
      )(s, sigma1)
      sigma = sigma1
      acc = match rec_call_proof {
        Some(rec_call_proof) => acc.prepend(rec_call_proof).prepend(arg_term)
        None => acc.prepend(arg_term)
      }
    }
    (sigma, acc)
  }
}

///|
/// [make_cst_typing ((kn, pos_ind), u) pos_ctor key_uparams key_nuparams
/// args]
fn allsch_make_cst_typing(
  indu : (@kernel.Inductive, @kernel.Instance),
  pos_ctor : Int32,
  key_uparams : AllschKeys,
  key_nuparams : AllschKeys,
  args : Array[@kernel.Constr],
) -> AllschT[@kernel.Constr] {
  let t_cst = @engine.mk_construct_u(
    { ind: indu.0, idx: 1 + pos_ctor, },
    indu.1,
  )
  (s, sigma) => {
    let (sigma, params) = @pretyping.LibBindingState::get_terms(
      key_uparams.concat(key_nuparams),
    )(s, sigma)
    @pretyping.LibBinding::typing_checked_appvect(t_cst, params + args)(
      s, sigma,
    )
  }
}

///|
fn allsch_generate_all_theorem_aux(
  cache : @pretyping.WarningSchemeAllCache,
  kn : @kernel.MutInd,
  kn_nested : @kernel.MutInd,
  focus : Int32,
  u : @kernel.Instance,
  mib : @kernel.MutualInductiveBody,
  uparams : @kernel.RelContext,
  strpos : @list.List[Bool],
  nuparams : @kernel.RelContext,
) -> AllschT[@kernel.Constr] {
  (s, sigma) => {
    // 1. Create fresh sorts + new uniform parameters
    let (sigma, fresh_sorts) = allsch_create_fresh_sorts(strpos)(s, sigma)
    allsch_closure_uparams_preds_hold_gen(
      mk_pred_hold=true,
      (fresh, naming, decl, k) => {
        @pretyping.LibBinding::build_binder(
          @pretyping.LibBinding::fid,
          BinderLambda,
          fresh,
          naming,
          decl,
          k,
        )
      },
      uparams,
      strpos,
      fresh_sorts,
      kh => {
        (s, sigma) => {
          let (key_up, key_preds_hold) = kh
          let (key_uparams, _, key_uparams_preds) = key_up
          // 2. Fixpoint
          let (sigma, u_all) = @pretyping.LibBindingState::array_mapi(
            (pos_ind, _) => {
              @pretyping.LibBinding::fresh_inductive_instance({
                mind: kn_nested,
                idx: pos_ind,
              })
            },
            mib.mind_packets,
          )(s, sigma)
          let sigma0 = sigma
          let relevance_ind = (ind : @kernel.OneInductiveBody) => {
            @engine.ESorts::relevance_of_sort(
              allsch_get_inductive_sort(
                mib,
                ind,
                @engine.EInstance::kind(sigma0, u),
              ),
            )
          }
          let fix_name = (_ : Int32, ind : @kernel.OneInductiveBody) => {
            @kernel.BinderAnnot::make(Name("F"), relevance_ind(ind))
          }
          let fix_type = (pos_ind : Int32, _ : @kernel.OneInductiveBody) => {
            allsch_return_type(
              kn,
              kn_nested,
              pos_ind,
              u,
              u_all[pos_ind],
              mib,
              key_uparams,
              key_uparams_preds,
              nuparams,
            )
          }
          let fix_rarg = (_ : Int32, ind : @kernel.OneInductiveBody) => {
            mib.mind_nparams - mib.mind_nparams_rec + ind.mind_nrealargs
          }
          let is_rec = mib.mind_packets.length() > 1 ||
            @pretyping.mis_is_recursive(mib.mind_packets[0])
          let body = (fx : (AllschKeys, Int32, @kernel.OneInductiveBody)) => {
            let (key_fixs, pos_ind, _) = fx
            // 3. Closure Nuparams / Indices / Var
            allsch_closure_nuparams(
              @pretyping.LibBinding::fid,
              BinderLambda,
              @pretyping.LibBinding::naming_id,
              nuparams,
              key_nuparams => {
                let ind = mib.mind_packets[pos_ind]
                allsch_closure_indices(
                  @pretyping.LibBinding::fid,
                  BinderLambda,
                  Fresh,
                  @pretyping.LibBinding::naming_hd,
                  ind,
                  u,
                  key_indices => {
                    (s, sigma) => {
                      let (sigma, ind_rev) = @pretyping.LibBinding::ind_relevance(
                        ind, u,
                      )(s, sigma)
                      let ind_name = @kernel.BinderAnnot::make(
                        Anonymous,
                        ind_rev,
                      )
                      let (sigma, ind_term) = @pretyping.LibBinding::make_ind(
                        ({ mind: kn, idx: pos_ind, }, u),
                        key_uparams,
                        key_nuparams,
                        key_indices,
                      )(s, sigma)
                      @pretyping.LibBinding::make_binder(
                        @pretyping.LibBinding::fid,
                        BinderLambda,
                        @pretyping.LibBinding::naming_hd_fresh,
                        ind_name,
                        ind_term,
                        key_var_match => {
                          (s, sigma) => {
                            // 4. Match to prove P ... x
                            let case_pred = (
                              key_indices : AllschKeys,
                              key_var_match : @pretyping.AccessKey,
                            ) => {
                              allsch_make_ccl(
                                kn_nested,
                                pos_ind,
                                u_all[pos_ind],
                                key_uparams_preds,
                                key_nuparams,
                                key_indices,
                                key_var_match,
                              )
                            }
                            let (sigma, inst_params) = @pretyping.LibBindingState::get_terms(
                              key_uparams.concat(key_nuparams),
                            )(s, sigma)
                            let (sigma, var_match) = @pretyping.LibBindingState::get_term(
                              key_var_match,
                            )(s, sigma)
                            let (sigma, inst_indices) = @pretyping.LibBindingState::get_terms(
                              key_indices,
                            )(s, sigma)
                            let case_rev = relevance_ind(ind)
                            @pretyping.LibBinding::make_case_or_projections(
                              @pretyping.LibBinding::naming_hd_fresh,
                              mib,
                              { mind: kn, idx: pos_ind, },
                              ind,
                              u,
                              key_uparams,
                              key_nuparams,
                              inst_params,
                              inst_indices,
                              case_pred,
                              case_rev,
                              var_match,
                              kc => {
                                (s, sigma) => {
                                  let (key_args, _, _, pos_ctor) = kc
                                  // 5. Body of the branch
                                  let (sigma, args) = allsch_compute_args_fix(
                                    cache,
                                    kn,
                                    (kn_nested, u_all[pos_ind]),
                                    pos_ind,
                                    mib,
                                    key_up,
                                    key_preds_hold,
                                    key_fixs,
                                    strpos,
                                    key_args,
                                  )(s, sigma)
                                  allsch_make_cst_typing(
                                    (
                                      { mind: kn_nested, idx: pos_ind, },
                                      u_all[pos_ind],
                                    ),
                                    pos_ctor,
                                    key_uparams_preds,
                                    key_nuparams,
                                    args.to_array(),
                                  )(s, sigma)
                                }
                              },
                            )(s, sigma)
                          }
                        },
                      )(s, sigma)
                    }
                  },
                )
              },
            )
          }
          // Do not create a fix if it is not recursive and only has one
          // inductive body
          if is_rec {
            @pretyping.LibBinding::make_fix(
              @list.List(mib.mind_packets),
              focus,
              fix_rarg,
              fix_name,
              fix_type,
              body,
            )(s, sigma)
          } else {
            body((@list.List([]), 0, mib.mind_packets[0]))(s, sigma)
          }
        }
      },
    )(s, sigma)
  }
}

///|
/// [generate_all_theorem env sigma kn kn_nested focus u mib strpos]: the
/// theorem of the [all] predicate [kn_nested] of [kn].
pub fn generate_all_theorem(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  kn : @kernel.MutInd,
  kn_nested : @kernel.MutInd,
  focus : Int32,
  u : @kernel.Instance,
  mib : @kernel.MutualInductiveBody,
  strpos : @list.List[Bool],
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let cache = @pretyping.WarningSchemeAll::empty_cache()
  let (sigma, uparams, nuparams, _) = allsch_get_params_sep(sigma, mib, u)
  allsch_dbg(() => @lib.str("strpos = ") + allsch_pr_strpos(strpos))
  let (sigma, tm) = @pretyping.LibBindingState::run(
    env,
    sigma,
    allsch_generate_all_theorem_aux(
      cache, kn, kn_nested, focus, u, mib, uparams, strpos, nuparams,
    ),
  )
  allsch_dbg(() => {
    @lib.str("All Theorem = ") +
    @engine.Internal::print_constr_env(env, sigma, tm) +
    @lib.fnl()
  })
  allsch_dbg(() => @lib.str("UState = ") + sigma.ustate().pr() + @lib.fnl())
  (sigma, tm)
}
