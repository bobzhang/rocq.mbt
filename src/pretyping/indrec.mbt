// Port of tactics/indrec.ml: building (co)recursors / case-analysis
// schemes of inductive types.
//
// Upstream, this file lives in tactics/; it is ported into the pretyping
// package because the eliminator builders are needed by layers that come
// before tactics in this port (declaring inductive types, schemes). Its
// dependencies on tactics/allScheme.ml and tactics/declareScheme.ml are in
// indrec_support.mbt.
//
// The code is written in the [LibBinding] state monad of libBinding.ml
// (lib_binding.mbt): OCaml's [let*] (bind) and [let@] (continuation
// passing) are written out as explicit closures over the state
// [(s, sigma)].
//
// Deviations:
// * [exception RecursionSchemeError] is the suberror [RecursionSchemeError].
// * The blocks of [ind_bodies] are tuples [(pos_ind, mip, dep, sort)]
//   ([IndrecBlock]).
// * [assert false], [List.hd []], [List.nth] failures and [anomaly] are
//   [abort]s.
// * [QMutInd.equal env kn kni] is [kn == kni] (the canonical equality).

///|
/// [dep_flag]
pub type DepFlag = Bool

///|
/// [recursion_scheme_error]
#derive(Debug)
pub(all) enum RecursionSchemeErrorKind {
  NotMutualInScheme(@kernel.Inductive, @kernel.Inductive)
  DuplicateInductiveBlock(@kernel.Inductive)
}

///|
/// [exception RecursionSchemeError of env * recursion_scheme_error]
pub(all) suberror RecursionSchemeError {
  RecursionSchemeError(@kernel.Env, RecursionSchemeErrorKind)
}

///|
/// [dbg]
let indrec_dbg : @lib.CDebugT = @lib.CDebug::create(name="generate_eliminators") catch {
  _ => abort("CDebug.create generate_eliminators")
}

///|
/// A block of the mutual inductive being eliminated:
/// [(pos_ind, ind, dep, sort)].
type IndrecBlock = (Int32, @kernel.OneInductiveBody, Bool, @kernel.Sort)

///|
type Keys = @list.List[AccessKey]

// Functions on parameters -------------------------------------------------------

///|
/// [get_params_sep sigma mib u]: generalizes the parameters for template
/// and universe polymorphism, and splits uniform and non-uniform
/// parameters.
fn indrec_get_params_sep(
  sigma : @engine.EvarMap,
  mib : @kernel.MutualInductiveBody,
  u : @kernel.Instance,
) -> (@engine.EvarMap, @kernel.RelContext, @kernel.RelContext) raise {
  let (sigma, params, _) = paramdecls_fresh_template(sigma, mib, u)
  let (uparams, nuparams) = split_uparams_nuparams(mib, params)
  (sigma, uparams, nuparams)
}

///|
/// [closure_uparams binder naming_scheme uparams cc]: closure of the
/// uniform parameters, forgetting let-ins.
fn closure_uparams(
  binder : LibBindingBinder,
  naming_scheme : NamingScheme,
  uparams : @kernel.RelContext,
  cc : (Keys) -> LibBindingT[@kernel.Constr],
) -> LibBindingT[@kernel.Constr] {
  LibBinding::closure_context(
    LibBinding::fid,
    binder,
    Old,
    naming_scheme,
    uparams,
    cc,
  )
}

///|
/// [closure_nuparams_opt ~quantify binder naming_scheme nuparams cc]:
/// closure of the non-uniform parameters if [quantify].
fn closure_nuparams_opt(
  quantify~ : Bool,
  binder : LibBindingBinder,
  naming_scheme : NamingScheme,
  nuparams : @kernel.RelContext,
  cc : (Keys?) -> LibBindingT[@kernel.Constr],
) -> LibBindingT[@kernel.Constr] {
  if quantify {
    LibBinding::closure_context(
      LibBinding::fid,
      binder,
      Old,
      naming_scheme,
      nuparams,
      x => cc(Some(x)),
    )
  } else {
    cc(None)
  }
}

///|
/// [closure_nuparams binder naming_scheme nuparams key_uparams_opt cc]:
/// closure of the non-uniform parameters if [key_uparams_opt = None].
fn closure_nuparams(
  binder : LibBindingBinder,
  naming_scheme : NamingScheme,
  nuparams : @kernel.RelContext,
  key_uparams_opt : Keys?,
  cc : (Keys) -> LibBindingT[@kernel.Constr],
) -> LibBindingT[@kernel.Constr] {
  closure_nuparams_opt(
    quantify=key_uparams_opt is None,
    binder,
    naming_scheme,
    nuparams,
    key_uparams_opt1 => {
      match (key_uparams_opt, key_uparams_opt1) {
        (Some(z), None) | (None, Some(z)) => cc(z)
        _ => abort("Assert_failure: Indrec.closure_nuparams")
      }
    },
  )
}

///|
/// [find_opt_pos p l]: the position and the first element satisfying [p].
fn[A] find_opt_pos(p : (A) -> Bool, l : @list.List[A]) -> (Int32, A)? {
  for i, h in l {
    if p(h) {
      return Some((i, h))
    }
  }
  None
}

///|
/// [closure_indices binder naming_scheme indb u f]: closure of the
/// indices, considered as [Fresh] as they are not in the context of the
/// arguments.
fn closure_indices(
  binder : LibBindingBinder,
  naming_scheme : NamingScheme,
  indb : @kernel.OneInductiveBody,
  u : @kernel.Instance,
  f : (Keys) -> LibBindingT[@kernel.Constr],
) -> LibBindingT[@kernel.Constr] {
  (s, sigma) => {
    let (sigma, i) = LibBinding::get_indices(indb, u)(s, sigma)
    LibBinding::closure_context(
      LibBinding::fid,
      binder,
      Fresh,
      naming_scheme,
      i,
      f,
    )(s, sigma)
  }
}

///|
fn[A] indrec_list_hd(l : @list.List[A]) -> A {
  match l {
    More(x, ..) => x
    Empty => abort("Failure: hd")
  }
}

///|
fn[A] indrec_list_nth(l : @list.List[A], n : Int32) -> A {
  match l.nth(n) {
    Some(x) => x
    None => abort("Failure: nth")
  }
}

// Generate eliminators' type --------------------------------------------------
//
// Convention for comments:
// - A1 ... An : uniform parameters = uparams
// - B0 ... Bm : non-uniform parameters = nuparams
// - i0 ... il : indices

///|
/// [make_type_pred kn u (pos_ind, ind, dep, sort) key_uparams nuparams
/// key_nuparams_opt]: the type of the predicate for the i-th block
/// [forall (B0 ... Bm : nuparams), forall (i1 ... il : indices),
///  (Ind A1 ... An B0 ... Bm i1 ... il) -> U].
fn make_type_pred(
  kn : @kernel.MutInd,
  u : @kernel.Instance,
  block : IndrecBlock,
  key_uparams : Keys,
  nuparams : @kernel.RelContext,
  key_nuparams_opt : Keys?,
) -> LibBindingT[@kernel.Constr] {
  let (pos_ind, ind, dep, sort) = block
  closure_nuparams(
    BinderProd,
    LibBinding::naming_hd_fresh,
    nuparams,
    key_nuparams_opt,
    key_nuparams => {
      closure_indices(
        BinderProd,
        LibBinding::naming_hd_fresh_dep(dep),
        ind,
        u,
        key_indices => {
          (s, sigma) => {
            if !dep {
              // NOT DEP: return the sort
              (sigma, @engine.mk_sort(sort))
            } else {
              // DEP: bind the inductive, and return the sort
              let (sigma, ind_rev) = LibBinding::ind_relevance(ind, u)(s, sigma)
              let ind_name = @kernel.BinderAnnot::make(Anonymous, ind_rev)
              let (sigma, tind) = LibBinding::make_ind(
                ({ mind: kn, idx: pos_ind, }, u),
                key_uparams,
                key_nuparams,
                key_indices,
              )(s, sigma)
              LibBinding::make_binder(
                LibBinding::fid,
                BinderProd,
                LibBinding::naming_hd_fresh,
                ind_name,
                tind,
                _ => (_, sigma) => (sigma, @engine.mk_sort(sort)),
              )(s, sigma)
            }
          }
        },
      )
    },
  )
}

///|
/// [make_pred rec_hyp key_preds focus dep inst_nuparams inst_indices t]:
/// the predicate [P B0 ... Bm i0 ... il t].
fn make_pred(
  rec_hyp : Bool,
  key_preds : Keys,
  focus : Int32,
  dep : Bool,
  inst_nuparams : Array[@kernel.Constr],
  inst_indices : Array[@kernel.Constr],
  t : @kernel.Constr,
) -> LibBindingT[@kernel.Constr] {
  (s, sigma) => {
    let (sigma, pred_var) = LibBindingState::geti_term(key_preds, focus)(
      s, sigma,
    )
    let pred = if rec_hyp {
      @engine.mk_app_e(pred_var, inst_nuparams + inst_indices)
    } else {
      @engine.mk_app_e(pred_var, inst_indices)
    }
    if !dep {
      (sigma, pred)
    } else {
      (sigma, @engine.mk_app_e(pred, [t]))
    }
  }
}

///|
/// [closure_preds kn u ind_bodies binder key_uparams nuparams
/// key_nuparams_opt cc]: closure of the predicates.
fn closure_preds(
  kn : @kernel.MutInd,
  u : @kernel.Instance,
  ind_bodies : @list.List[IndrecBlock],
  binder : LibBindingBinder,
  key_uparams : Keys,
  nuparams : @kernel.RelContext,
  key_nuparams_opt : Keys?,
  cc : (Keys) -> LibBindingT[@kernel.Constr],
) -> LibBindingT[@kernel.Constr] {
  LibBinding::fold_right_state(
    (a : AccessKey, l : Keys) => l.prepend(a),
    ind_bodies,
    (_, ind, cc) => {
      (s, sigma) => {
        let pred_name = @kernel.BinderAnnot::make(Name("P"), Relevant)
        let (sigma, pred_type) = make_type_pred(
          kn, u, ind, key_uparams, nuparams, key_nuparams_opt,
        )(s, sigma)
        LibBinding::make_binder(
          LibBinding::fid,
          binder,
          LibBinding::naming_hd_fresh,
          pred_name,
          pred_type,
          cc,
        )(s, sigma)
      }
    },
    cc,
  )
}

///|
/// [compute_pred to_compute f i x]: recursively computes the predicate;
/// [None] if it is not nested.
fn compute_pred(
  to_compute : Bool,
  f : (AccessKey, @kernel.Constr) -> LibBindingT[@kernel.Constr?],
  _i : Int32,
  x : @kernel.Constr,
) -> LibBindingT[@kernel.Constr?] {
  if to_compute {
    (s, sigma) => {
      let (sigma, (locs, head)) = LibBinding::decompose_lambda_decls(x)(
        s, sigma,
      )
      LibBinding::closure_context(
        LibBinding::fopt,
        BinderLambda,
        Fresh,
        LibBinding::naming_id,
        locs,
        _ => {
          (s, sigma) => {
            // create new variable
            let (sigma, head_sort) = LibBinding::retyping_sort_of(head)(
              s, sigma,
            )
            let arg_rev = relevance_of_sort(head_sort)
            let arg_name = @kernel.BinderAnnot::make(Anonymous, arg_rev)
            LibBinding::make_binder(
              LibBinding::fopt,
              BinderLambda,
              LibBinding::naming_id,
              arg_name,
              head,
              key_arg => {
                (s, sigma) => {
                  let (sigma, arg_type) = LibBindingState::get_type(key_arg)(
                    s, sigma,
                  )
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
    (_, sigma) => (sigma, None)
  }
}

///|
/// [compute_pred_eta to_compute f i x]
fn compute_pred_eta(
  to_compute : Bool,
  f : (AccessKey, @kernel.Constr) -> LibBindingT[@kernel.Constr?],
  i : Int32,
  x : @kernel.Constr,
) -> LibBindingT[@kernel.Constr?] {
  (s, sigma) => {
    let (sigma, res) = compute_pred(to_compute, f, i, x)(s, sigma)
    let res = res.map(c => shrink_eta(sigma, c))
    (sigma, res)
  }
}

///|
/// [make_rec_call_hyp cache kn pos_ind mib ind_bodies key_preds key_arg
/// arg_type]: the type of the recursive call.
fn make_rec_call_hyp(
  cache : WarningSchemeAllCache,
  kn : @kernel.MutInd,
  pos_ind : Int32,
  mib : @kernel.MutualInductiveBody,
  ind_bodies : @list.List[IndrecBlock],
  key_preds : Keys,
  key_arg : AccessKey,
  arg_type : @kernel.Constr,
) -> LibBindingT[@kernel.Constr?] {
  (s, sigma) => {
    // Decompose the argument, rebind local variables and compute the
    // argument
    let (sigma, (locs, head)) = view_argument(
      kn,
      mib,
      @list.List([]),
      @list.List([]),
      arg_type,
    )(s, sigma)
    LibBinding::closure_context(
      LibBinding::fopt,
      BinderProd,
      Fresh,
      LibBinding::naming_id,
      locs,
      key_locals => {
        (s, sigma) => {
          let (sigma, arg_term) = LibBindingState::get_term(key_arg)(s, sigma)
          let (sigma, locs_term) = LibBindingState::get_terms(key_locals)(
            s, sigma,
          )
          let inst_arg = @engine.mk_app_e(arg_term, locs_term)
          // Match head
          match head {
            ArgIsInd(pos_ind_block, inst_nuparams, inst_indices) =>
              // generate recursion hypotheses only for the blocks that are used
              match
                find_opt_pos(
                  (b : IndrecBlock) => b.0 == pos_ind_block,
                  ind_bodies,
                ) {
                None => (sigma, None)
                Some((pred_pos, (_, _, pred_dep, _))) => {
                  let (sigma, rec_hyp) = make_pred(
                    true, key_preds, pred_pos, pred_dep, inst_nuparams, inst_indices,
                    inst_arg,
                  )(s, sigma)
                  (sigma, Some(rec_hyp))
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
              let (sigma, inst_uparams) = LibBinding::eta_expand_instantiation(
                inst_uparams, uparams_nested,
              )(s, sigma)
              // Compute the recursive predicates
              let compute_pred = (i : Int32, x : @kernel.Constr, b : Bool) => {
                compute_pred_eta(
                  b,
                  (k, t) => {
                    make_rec_call_hyp(
                      cache, kn, pos_ind, mib, ind_bodies, key_preds, k, t,
                    )
                  },
                  i,
                  x,
                )
              }
              let (sigma, rec_preds) = LibBindingState::array_map2i(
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
                  lookup_all_theorem(
                    { mind: kn, idx: pos_ind, },
                    nested_container,
                    @list.List(args_are_nested),
                  ) {
                  Err(warn) => {
                    WarningSchemeAll::warn(warn, cache)
                    (sigma, None)
                  }
                  Ok((partial_nesting, ref_pred, _)) => {
                    let (sigma, rec_hyp) = make_all_predicate(
                      partial_nesting~,
                      ref_pred,
                      nested_strpos,
                      inst_uparams,
                      rec_preds,
                      inst_nuparams_indices,
                      inst_arg,
                    )(s, sigma)
                    (sigma, Some(rec_hyp))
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
/// [make_rec_call_cc cache rec_hyp kn pos_ind mib ind_bodies key_preds _
/// key_arg cc]: creates and binds the recursive call, if [rec_hyp] and if
/// any.
fn make_rec_call_cc(
  cache : WarningSchemeAllCache,
  rec_hyp : Bool,
  kn : @kernel.MutInd,
  pos_ind : Int32,
  mib : @kernel.MutualInductiveBody,
  ind_bodies : @list.List[IndrecBlock],
  key_preds : Keys,
  _pos : Int32,
  key_arg : AccessKey,
  cc : (Keys) -> LibBindingT[@kernel.Constr],
) -> LibBindingT[@kernel.Constr] {
  (s, sigma) => {
    let (sigma, arg) = LibBindingState::get_type(key_arg)(s, sigma)
    if rec_hyp {
      let (sigma, rec_call) = make_rec_call_hyp(
        cache, kn, pos_ind, mib, ind_bodies, key_preds, key_arg, arg,
      )(s, sigma)
      match rec_call {
        None => cc(@list.List([key_arg]))(s, sigma)
        Some(rec_hyp_type) => {
          // Compute the relevance after the instantiation
          let (sigma, rec_hyp_sort) = LibBinding::retyping_sort_of(rec_hyp_type)(
            s, sigma,
          )
          let rec_hyp_rev = relevance_of_sort(rec_hyp_sort)
          let rec_hyp_name = @kernel.BinderAnnot::make(Anonymous, rec_hyp_rev)
          LibBinding::make_binder(
            LibBinding::fid,
            BinderProd,
            LibBinding::naming_id,
            rec_hyp_name,
            rec_hyp_type,
            _ => cc(@list.List([key_arg])),
          )(s, sigma)
        }
      }
    } else {
      cc(@list.List([key_arg]))(s, sigma)
    }
  }
}

///|
/// [closure_args_and_rec_call cache rec_hyp kn pos_ind u mib ind_bodies dep
/// key_preds args cc]: closure of the arguments, and of the recursive call
/// if [rec_hyp] and if any.
fn closure_args_and_rec_call(
  cache : WarningSchemeAllCache,
  rec_hyp : Bool,
  kn : @kernel.MutInd,
  pos_ind : Int32,
  _u : @kernel.Instance,
  mib : @kernel.MutualInductiveBody,
  ind_bodies : @list.List[IndrecBlock],
  dep : Bool,
  key_preds : Keys,
  args : @kernel.RelContext,
  cc : (Keys) -> LibBindingT[@kernel.Constr],
) -> LibBindingT[@kernel.Constr] {
  LibBinding::read_by_decl(
    args,
    (decl, k) => {
      LibBinding::build_binder(
        LibBinding::fid,
        BinderProd,
        Old,
        LibBinding::naming_hd_dep(dep),
        decl,
        k,
      )
    },
    (_, _, cc) => cc(@list.List([])),
    (pos, key_arg, cc) => {
      make_rec_call_cc(
        cache, rec_hyp, kn, pos_ind, mib, ind_bodies, key_preds, pos, key_arg, cc,
      )
    },
    cc,
  )
}

///|
/// [make_type_ctor ...]: the type associated to a constructor
/// [forall (B0 ... Bm : nuparams), forall x0 : arg0, [P x0], ...,
///  xn : argn, [P n], P B0 ... Bm f0 ... fl (cst A0 ... An B0 ... Bm x0 ...
///  xl)].
fn make_type_ctor(
  cache : WarningSchemeAllCache,
  kn : @kernel.MutInd,
  u : @kernel.Instance,
  mib : @kernel.MutualInductiveBody,
  ind_bodies : @list.List[IndrecBlock],
  pos_list : Int32,
  block : IndrecBlock,
  pos_ctor : Int32,
  ctor : (@kernel.RelContext, Array[@kernel.Constr]),
  key_uparams : Keys,
  nuparams : @kernel.RelContext,
  key_nuparams_opt : Keys?,
  key_preds : Keys,
) -> LibBindingT[@kernel.Constr] {
  let (pos_ind, _, dep, _) = block
  let (args, indices) = ctor
  let rec_hyp = key_nuparams_opt is None
  closure_nuparams(
    BinderProd,
    LibBinding::naming_id,
    nuparams,
    key_nuparams_opt,
    key_nuparams => {
      closure_args_and_rec_call(
        cache,
        rec_hyp,
        kn,
        pos_ind,
        u,
        mib,
        ind_bodies,
        dep,
        key_preds,
        args,
        key_args => {
          (s, sigma) => {
            // make cst
            let (sigma, cst_args) = LibBindingState::get_terms(key_args)(
              s, sigma,
            )
            let (sigma, cst) = LibBinding::make_cst(
              ({ mind: kn, idx: pos_ind, }, u),
              pos_ctor,
              key_uparams,
              key_nuparams,
              cst_args,
            )(s, sigma)
            // make pred cst
            let (sigma, inst_nuparams) = LibBindingState::get_terms(
              key_nuparams,
            )(s, sigma)
            let (sigma, inst_indices) = LibBindingState::array_mapi(
              (_, c) => LibBindingState::weaken(c),
              indices,
            )(s, sigma)
            make_pred(
              rec_hyp, key_preds, pos_list, dep, inst_nuparams, inst_indices, cst,
            )(s, sigma)
          }
        },
      )
    },
  )
}

///|
/// [closure_ctors cache kn mib u ind_bodies binder key_uparams nuparams
/// key_nuparams_opt key_preds cc]: closure of the assumptions over all the
/// constructors.
fn closure_ctors(
  cache : WarningSchemeAllCache,
  kn : @kernel.MutInd,
  mib : @kernel.MutualInductiveBody,
  u : @kernel.Instance,
  ind_bodies : @list.List[IndrecBlock],
  binder : LibBindingBinder,
  key_uparams : Keys,
  nuparams : @kernel.RelContext,
  key_nuparams_opt : Keys?,
  key_preds : Keys,
  cc : (@list.List[Keys]) -> LibBindingT[@kernel.Constr],
) -> LibBindingT[@kernel.Constr] {
  LibBinding::fold_right_state(
    (a : Keys, l : @list.List[Keys]) => l.prepend(a),
    ind_bodies,
    (pos_list, block, cc) => {
      let (_, ind, _, sort) = block
      LibBinding::iterate_ctors(
        mib,
        ind,
        u,
        (pos_ctor, ctor, cc) => {
          (s, sigma) => {
            let assum_name = @kernel.BinderAnnot::make(
              Name(ind.mind_consnames[pos_ctor]),
              relevance_of_sort(sort),
            )
            let (sigma, assum_type) = make_type_ctor(
              cache, kn, u, mib, ind_bodies, pos_list, block, pos_ctor, ctor, key_uparams,
              nuparams, key_nuparams_opt, key_preds,
            )(s, sigma)
            LibBinding::make_binder(
              LibBinding::fid,
              binder,
              LibBinding::naming_hd_fresh,
              assum_name,
              assum_type,
              cc,
            )(s, sigma)
          }
        },
        cc,
      )
    },
    cc,
  )
}

///|
/// [make_ccl rec_hyp key_preds focus dep key_nuparams key_indices
/// key_VarMatch]: the type of the conclusion [P B0 ... Bm i0 ... il x].
fn make_ccl(
  rec_hyp : Bool,
  key_preds : Keys,
  focus : Int32,
  dep : Bool,
  key_nuparams : Keys,
  key_indices : Keys,
  key_var_match : AccessKey,
) -> LibBindingT[@kernel.Constr] {
  (s, sigma) => {
    let (sigma, inst_nuparams) = LibBindingState::get_terms(key_nuparams)(
      s, sigma,
    )
    let (sigma, inst_indices) = LibBindingState::get_terms(key_indices)(
      s, sigma,
    )
    let (sigma, var_) = LibBindingState::get_term(key_var_match)(s, sigma)
    make_pred(rec_hyp, key_preds, focus, dep, inst_nuparams, inst_indices, var_)(
      s, sigma,
    )
  }
}

///|
/// [make_return_type kn u ind_bodies focus key_uparams nuparams
/// key_nuparams_opt key_preds]: the return type
/// [forall (B0 ... Bm : nuparams), forall (i1 ... il : indices),
///  forall (x : Ind A0 ... An B0 ... Bm i0 ... il),
///  P B0 ... Bm i0 ... il x].
fn make_return_type(
  kn : @kernel.MutInd,
  u : @kernel.Instance,
  ind_bodies : @list.List[IndrecBlock],
  focus : Int32,
  key_uparams : Keys,
  nuparams : @kernel.RelContext,
  key_nuparams_opt : Keys?,
  key_preds : Keys,
) -> LibBindingT[@kernel.Constr] {
  let (pos_ind, ind, dep, _) = indrec_list_nth(ind_bodies, focus)
  closure_nuparams(
    BinderProd,
    LibBinding::naming_hd_fresh,
    nuparams,
    key_nuparams_opt,
    key_nuparams => {
      closure_indices(BinderProd, LibBinding::naming_hd_fresh, ind, u, key_indices => {
        (s, sigma) => {
          let (sigma, ind_rev) = LibBinding::ind_relevance(ind, u)(s, sigma)
          let ind_name = @kernel.BinderAnnot::make(Anonymous, ind_rev)
          let (sigma, ind_tm) = LibBinding::make_ind(
            ({ mind: kn, idx: pos_ind, }, u),
            key_uparams,
            key_nuparams,
            key_indices,
          )(s, sigma)
          LibBinding::make_binder(
            LibBinding::fid,
            BinderProd,
            LibBinding::naming_hd_fresh,
            ind_name,
            ind_tm,
            key_var_match => {
              let rec_hyp = key_nuparams_opt is None
              make_ccl(
                rec_hyp, key_preds, focus, dep, key_nuparams, key_indices, key_var_match,
              )
            },
          )(s, sigma)
        }
      })
    },
  )
}

///|
fn indrec_pp_header(
  what : String,
  kn : @kernel.MutInd,
  focus : Int32,
  rec_hyp : Bool,
) -> @lib.Pp {
  @lib.str(what) +
  @lib.str("(") +
  @lib.str(kn.to_string()) +
  @lib.str(", ") +
  @lib.int(focus) +
  @lib.str(") ") +
  (if rec_hyp {
    @lib.str("with induction hypotheses")
  } else {
    @lib.str("without induction hypotheses")
  })
}

///|
/// [gen_elim_type cache print_constr rec_hyp kn u mib uparams nuparams
/// ind_bodies focus]: the type of the recursor.
fn gen_elim_type(
  cache : WarningSchemeAllCache,
  print_constr : (@kernel.Env, @engine.EvarMap, @kernel.Constr) -> @lib.Pp,
  rec_hyp : Bool,
  kn : @kernel.MutInd,
  u : @kernel.Instance,
  mib : @kernel.MutualInductiveBody,
  uparams : @kernel.RelContext,
  nuparams : @kernel.RelContext,
  ind_bodies : @list.List[IndrecBlock],
  focus : Int32,
) -> LibBindingT[@kernel.Constr] {
  // Non-uniform parameters are quantified in predicates if and only if
  // recursion hypotheses are required and needed.
  let need_rec_hyp = {
    let (_, ind, _, _) = indrec_list_hd(ind_bodies)
    rec_hyp && mis_is_recursive(ind)
  }
  let t = closure_uparams(BinderProd, LibBinding::naming_hd_fresh, uparams, key_uparams => {
    closure_nuparams_opt(
      quantify=!need_rec_hyp,
      BinderProd,
      LibBinding::naming_hd_fresh,
      nuparams,
      key_nuparams_opt => {
        closure_preds(
          kn,
          u,
          ind_bodies,
          BinderProd,
          key_uparams,
          nuparams,
          key_nuparams_opt,
          key_preds => {
            closure_ctors(
              cache,
              kn,
              mib,
              u,
              ind_bodies,
              BinderProd,
              key_uparams,
              nuparams,
              key_nuparams_opt,
              key_preds,
              _key_ctors => {
                make_return_type(
                  kn, u, ind_bodies, focus, key_uparams, nuparams, key_nuparams_opt,
                  key_preds,
                )
              },
            )
          },
        )
      },
    )
  })
  (s, sigma) => {
    let (sigma, t) = t(s, sigma)
    let env = s.env
    indrec_dbg(() => {
      indrec_pp_header("Eliminator's Type for ", kn, focus, rec_hyp) +
      @lib.fnl() +
      print_constr(env, sigma, t) +
      @lib.fnl()
    })
    (sigma, t)
  }
}

// Generate eliminators' body ----------------------------------------------------

///|
/// [make_rec_call_proof cache kn pos_ind mib ind_bodies key_preds key_fixs
/// key_arg arg_type]: the recursive call.
fn make_rec_call_proof(
  cache : WarningSchemeAllCache,
  kn : @kernel.MutInd,
  pos_ind : Int32,
  mib : @kernel.MutualInductiveBody,
  ind_bodies : @list.List[IndrecBlock],
  key_preds : Keys,
  key_fixs : Keys,
  key_arg : AccessKey,
  arg_type : @kernel.Constr,
) -> LibBindingT[@kernel.Constr?] {
  (s, sigma) => {
    // Decompose the argument, rebind local variables and compute the
    // argument
    let (sigma, (locs, head)) = view_argument(
      kn,
      mib,
      @list.List([]),
      @list.List([]),
      arg_type,
    )(s, sigma)
    LibBinding::closure_context(
      LibBinding::fopt,
      BinderLambda,
      Fresh,
      LibBinding::naming_id,
      locs,
      key_locals => {
        (s, sigma) => {
          let (sigma, arg_term) = LibBindingState::get_term(key_arg)(s, sigma)
          let (sigma, locs_term) = LibBindingState::get_terms(key_locals)(
            s, sigma,
          )
          let inst_arg = @engine.mk_app_e(arg_term, locs_term)
          // Match head
          match head {
            ArgIsInd(pos_ind_block, inst_nuparams, inst_indices) =>
              // generate recursion hypotheses only for the blocks that are used
              match
                find_opt_pos(
                  (b : IndrecBlock) => b.0 == pos_ind_block,
                  ind_bodies,
                ) {
                None => (sigma, None)
                Some((pred_pos, _)) => {
                  // Fi B0 ... Bm i0 ... il (x a0 ... an)
                  let (sigma, fix) = LibBindingState::geti_term(
                    key_fixs, pred_pos,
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
              }
            ArgIsNested(
              nested_container,
              nested_strpos,
              uparams_nested,
              inst_uparams,
              inst_nuparams_indices,
            ) => {
              // eta expand arguments
              let (sigma, inst_uparams) = LibBinding::eta_expand_instantiation(
                inst_uparams, uparams_nested,
              )(s, sigma)
              // Compute the recursive predicates, and their proofs
              let compute_pred_preds = (i : Int32, x : @kernel.Constr, b : Bool) => {
                compute_pred_eta(
                  b,
                  (k, t) => {
                    make_rec_call_hyp(
                      cache, kn, pos_ind, mib, ind_bodies, key_preds, k, t,
                    )
                  },
                  i,
                  x,
                )
              }
              let strpos_arr = nested_strpos.to_array()
              let (sigma, rec_preds) = LibBindingState::array_map2i(
                compute_pred_preds, inst_uparams, strpos_arr,
              )(s, sigma)
              let compute_pred_holds = (i : Int32, x : @kernel.Constr, b : Bool) => {
                compute_pred_eta(
                  b,
                  (k, t) => {
                    make_rec_call_proof(
                      cache, kn, pos_ind, mib, ind_bodies, key_preds, key_fixs, k,
                      t,
                    )
                  },
                  i,
                  x,
                )
              }
              let (sigma, rec_preds_hold) = LibBindingState::array_map2i(
                compute_pred_holds, inst_uparams, strpos_arr,
              )(s, sigma)
              // If at least one argument is nested, lookup the local
              // fundamental theorem
              let args_are_nested = rec_preds_hold.map(o => o is Some(_))
              if args_are_nested.all(b => !b) {
                (sigma, None)
              } else {
                match
                  lookup_all_theorem(
                    { mind: kn, idx: pos_ind, },
                    nested_container,
                    @list.List(args_are_nested),
                  ) {
                  Err(warn) => {
                    WarningSchemeAll::warn(warn, cache)
                    (sigma, None)
                  }
                  Ok((partial_nesting, _, ref_thm)) => {
                    let (sigma, rec_hyp) = make_all_theorem(
                      partial_nesting~,
                      ref_thm,
                      nested_strpos,
                      inst_uparams,
                      rec_preds,
                      rec_preds_hold,
                      inst_nuparams_indices,
                      inst_arg,
                    )(s, sigma)
                    (sigma, Some(rec_hyp))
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
/// [compute_args_fix cache rec_hyp kn pos_ind mib ind_bodies pos_list
/// key_preds key_fixs key_args]: the arguments of the recursive call.
fn compute_args_fix(
  cache : WarningSchemeAllCache,
  rec_hyp : Bool,
  kn : @kernel.MutInd,
  pos_ind : Int32,
  mib : @kernel.MutualInductiveBody,
  ind_bodies : @list.List[IndrecBlock],
  _pos_list : Int32,
  key_preds : Keys,
  key_fixs : Keys,
  key_args : Keys,
) -> LibBindingT[@list.List[@kernel.Constr]] {
  (s, sigma) => {
    // [CList.fold_right_i] building the monadic computation: when run, the
    // last argument is processed first.
    let keys = key_args.to_array()
    let mut sigma = sigma
    let mut acc : @list.List[@kernel.Constr] = @list.List([])
    for i = keys.length() - 1; i >= 0; i = i - 1 {
      let key_arg = keys[i]
      let (sigma1, arg_term) = LibBindingState::get_term(key_arg)(s, sigma)
      sigma = sigma1
      if rec_hyp {
        let (sigma1, arg_type) = LibBindingState::get_type(key_arg)(s, sigma)
        let (sigma1, rec_call) = make_rec_call_proof(
          cache, kn, pos_ind, mib, ind_bodies, key_preds, key_fixs, key_arg, arg_type,
        )(s, sigma1)
        sigma = sigma1
        acc = match rec_call {
          Some(rc_tm) => acc.prepend(rc_tm).prepend(arg_term)
          None => acc.prepend(arg_term)
        }
      } else {
        acc = acc.prepend(arg_term)
      }
    }
    (sigma, acc)
  }
}

///|
/// [gen_elim_term cache print_constr rec_hyp kn u mib uparams nuparams
/// ind_bodies focus]: the term of the recursor.
fn gen_elim_term(
  cache : WarningSchemeAllCache,
  print_constr : (@kernel.Env, @engine.EvarMap, @kernel.Constr) -> @lib.Pp,
  rec_hyp : Bool,
  kn : @kernel.MutInd,
  u : @kernel.Instance,
  mib : @kernel.MutualInductiveBody,
  uparams : @kernel.RelContext,
  nuparams : @kernel.RelContext,
  ind_bodies : @list.List[IndrecBlock],
  focus : Int32,
) -> LibBindingT[@kernel.Constr] {
  // Non-uniform parameters are quantified in predicates if and only if
  // recursion hypotheses are required and needed.
  let need_rec_hyp = {
    let (_, ind, _, _) = indrec_list_hd(ind_bodies)
    rec_hyp && mis_is_recursive(ind)
  }
  // A fixpoint is needed if recursion hypotheses are needed, or there is
  // more than one inductive body
  let need_fix = ind_bodies.length() > 1 || need_rec_hyp
  let t : LibBindingT[@kernel.Constr] = (s, sigma) => {
    indrec_dbg(() => @lib.str("need_rec_hyp is ") + @lib.bool(need_rec_hyp))
    indrec_dbg(() => @lib.str("need_fix is ") + @lib.bool(need_fix))
    // 1. Closure Uparams / preds / ctors
    closure_uparams(BinderLambda, LibBinding::naming_hd_fresh, uparams, key_uparams => {
      closure_nuparams_opt(
        quantify=!need_rec_hyp,
        BinderLambda,
        LibBinding::naming_hd_fresh,
        nuparams,
        key_nuparams_opt => {
          closure_preds(
            kn,
            u,
            ind_bodies,
            BinderLambda,
            key_uparams,
            nuparams,
            key_nuparams_opt,
            key_preds => {
              closure_ctors(
                cache,
                kn,
                mib,
                u,
                ind_bodies,
                BinderLambda,
                key_uparams,
                nuparams,
                key_nuparams_opt,
                key_preds,
                key_ctors => {
                  // 2. Fixpoint
                  let fix_name = (_ : Int32, b : IndrecBlock) => {
                    @kernel.BinderAnnot::make(Name("F"), relevance_of_sort(b.3))
                  }
                  let fix_type = (pos_list : Int32, _ : IndrecBlock) => {
                    make_return_type(
                      kn, u, ind_bodies, pos_list, key_uparams, nuparams, key_nuparams_opt,
                      key_preds,
                    )
                  }
                  let fix_rarg = (_ : Int32, b : IndrecBlock) => {
                    mib.mind_nparams - mib.mind_nparams_rec + b.1.mind_nrealargs
                  }
                  let body = (fx : (Keys, Int32, IndrecBlock)) => {
                    gen_elim_term_body(
                      cache, rec_hyp, need_rec_hyp, need_fix, kn, u, mib, ind_bodies,
                      key_uparams, nuparams, key_nuparams_opt, key_preds, key_ctors,
                      fx,
                    )
                  }
                  // Do not create a fix if it is not recursive and only has one
                  // inductive body
                  if need_fix {
                    LibBinding::make_fix(
                      ind_bodies, focus, fix_rarg, fix_name, fix_type, body,
                    )
                  } else {
                    body((@list.List([]), 0, indrec_list_hd(ind_bodies)))
                  }
                },
              )
            },
          )
        },
      )
    })(s, sigma)
  }
  (s, sigma) => {
    let (sigma, t) = t(s, sigma)
    let env = s.env
    indrec_dbg(() => {
      indrec_pp_header("Eliminator's for ", kn, focus, rec_hyp) +
      @lib.fnl() +
      print_constr(env, sigma, t) +
      @lib.fnl()
    })
    (sigma, t)
  }
}

///|
/// Steps 3 to 6 of [gen_elim_term], under the fixpoint (if any).
fn gen_elim_term_body(
  cache : WarningSchemeAllCache,
  rec_hyp : Bool,
  need_rec_hyp : Bool,
  need_fix : Bool,
  kn : @kernel.MutInd,
  u : @kernel.Instance,
  mib : @kernel.MutualInductiveBody,
  ind_bodies : @list.List[IndrecBlock],
  key_uparams : Keys,
  nuparams : @kernel.RelContext,
  key_nuparams_opt : Keys?,
  key_preds : Keys,
  key_ctors : @list.List[Keys],
  fx : (Keys, Int32, IndrecBlock),
) -> LibBindingT[@kernel.Constr] {
  let (key_fixs, pos_list, (pos_ind, ind, dep, sort)) = fx
  // 3. Closure Nuparams / Indices / Var
  closure_nuparams(
    BinderLambda,
    LibBinding::naming_hd_fresh,
    nuparams,
    key_nuparams_opt,
    key_nuparams => {
      closure_indices(BinderLambda, LibBinding::naming_hd_fresh, ind, u, key_indices => {
        (s, sigma) => {
          let (sigma, ind_rev) = LibBinding::ind_relevance(ind, u)(s, sigma)
          let ind_name = @kernel.BinderAnnot::make(Anonymous, ind_rev)
          let (sigma, tind) = LibBinding::make_ind(
            ({ mind: kn, idx: pos_ind, }, u),
            key_uparams,
            key_nuparams,
            key_indices,
          )(s, sigma)
          LibBinding::make_binder(
            LibBinding::fid,
            BinderLambda,
            LibBinding::naming_hd_fresh,
            ind_name,
            tind,
            key_var_match => {
              let ccl : LibBindingT[@kernel.Constr] = (s, sigma) => {
                // 4. Match to prove P ... x
                let (sigma, inst_params) = LibBindingState::get_terms(
                  key_uparams.concat(key_nuparams),
                )(s, sigma)
                let case_pred = (key_indices : Keys, key_var_match : AccessKey) => {
                  make_ccl(
                    need_rec_hyp, key_preds, pos_list, dep, key_nuparams, key_indices,
                    key_var_match,
                  )
                }
                let (sigma, var_match) = LibBindingState::get_term(
                  key_var_match,
                )(s, sigma)
                let (sigma, inst_indices) = LibBindingState::get_terms(
                  key_indices,
                )(s, sigma)
                LibBinding::make_case_or_projections(
                  LibBinding::naming_hd_fresh,
                  mib,
                  { mind: kn, idx: pos_ind, },
                  ind,
                  u,
                  key_uparams,
                  key_nuparams,
                  inst_params,
                  inst_indices,
                  case_pred,
                  relevance_of_sort(sort),
                  var_match,
                  kc => {
                    (s, sigma) => {
                      let (key_args, _, _, pos_ctor) = kc
                      // 5. Body of the branch
                      let (sigma, hyp) = LibBindingState::getij_term(
                        key_ctors, pos_list, pos_ctor,
                      )(s, sigma)
                      let (sigma, inst_nuparams) = LibBindingState::get_terms(
                        key_nuparams,
                      )(s, sigma)
                      let (sigma, cfix) = compute_args_fix(
                        cache, rec_hyp, kn, pos_ind, mib, ind_bodies, pos_list, key_preds,
                        key_fixs, key_args,
                      )(s, sigma)
                      if need_fix {
                        LibBinding::typing_checked_appvect(
                          hyp,
                          inst_nuparams + cfix.to_array(),
                        )(s, sigma)
                      } else {
                        LibBinding::typing_checked_appvect(hyp, cfix.to_array())(
                          s, sigma,
                        )
                      }
                    }
                  },
                )(s, sigma)
              }
              // 6. If it is not recursive, has primitive projections and is
              // dependent => add a cast
              (s, sigma) => {
                let projs = s.env.get_projections({ mind: kn, idx: pos_ind, })
                if need_fix || projs is None || !dep {
                  ccl(s, sigma)
                } else {
                  let (sigma, arg_type) = make_ccl(
                    need_rec_hyp, key_preds, pos_list, dep, key_nuparams, key_indices,
                    key_var_match,
                  )(s, sigma)
                  let (sigma, ccl) = ccl(s, sigma)
                  (sigma, @engine.mk_cast(ccl, DEFAULTcast, arg_type))
                }
              }
            },
          )(s, sigma)
        }
      })
    },
  )
}

// Build the eliminators, mutual and individual -----------------------------------

///|
/// [check_valid_elimination env sigma (kn, n) mib u lrecspec rec_hyp]:
/// checks that all the dependent eliminations are allowed.
fn check_valid_elimination(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ind : @kernel.Inductive,
  mib : @kernel.MutualInductiveBody,
  u : @kernel.Instance,
  lrecspec : @list.List[(@kernel.Inductive, Bool, @kernel.Sort)],
  rec_hyp : Bool,
) -> Unit raise {
  let kn = ind.mind
  // Check the mutual can be eliminated.
  if mib.mind_private == Some(true) {
    @lib.user_err(
      @lib.str("case analysis on a private inductive type is not allowed"),
    )
  }
  // Check all the blocks can be eliminated
  for spec in lrecspec {
    let (indi, dep, s) = spec
    let ni = indi.idx
    // Check that all the blocks can be eliminated to s
    if !is_allowed_elimination(sigma, (mib, mib.mind_packets[ni]), u, s) {
      error_not_allowed_elimination(
        env,
        sigma,
        rec_hyp,
        s,
        ({ mind: kn, idx: ni, }, u),
      )
    }
    // Check if dep elim is allowed: rec (co)ind records with prim proj can
    // not be eliminated dependently
    if dep && !has_dependent_elim(sigma, (mib, mib.mind_packets[ni]), u) {
      error_not_allowed_dependent_elimination(env, sigma, rec_hyp, {
        mind: indi.mind,
        idx: ni,
      })
    }
  }
}

///|
/// [check_valid_mutual env sigma (kn, n) mib u lrecspec]: checks that all
/// the blocks are mutual, and not given twice.
fn check_valid_mutual(
  env : @kernel.Env,
  ind : @kernel.Inductive,
  lrecspec : @list.List[(@kernel.Inductive, Bool, @kernel.Sort)],
) -> Unit raise {
  let kn = ind.mind
  let n = ind.idx
  let mut ln = @list.List([n])
  for spec in lrecspec {
    let (indi, _, _) = spec
    let kni = indi.mind
    let ni = indi.idx
    // Check all the blocks are mutual
    if kn != kni {
      raise RecursionSchemeError(env, NotMutualInScheme(ind, indi))
    }
    // Check none is given twice
    if ln.contains(ni) {
      raise RecursionSchemeError(
        env,
        DuplicateInductiveBlock({ mind: kn, idx: ni, }),
      )
    }
    ln = ln.prepend(ni)
  }
}

///|
/// [build_mutual_induction_scheme_gen cache rec_hyp env sigma lrecspec u]
fn build_mutual_induction_scheme_gen(
  cache : WarningSchemeAllCache,
  rec_hyp : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  lrecspec : @list.List[(@kernel.Inductive, Bool, @kernel.Sort)],
  u : @kernel.Instance,
) -> (@engine.EvarMap, (@list.List[@kernel.Constr], @list.List[@kernel.Constr])) raise {
  match lrecspec {
    More((mind, dep, s), tail~) => {
      let (mib, mip) = @kernel.lookup_mind_specif(env, mind)
      // Check the blocks are all mutual, different, and can be eliminated
      // dependently
      check_valid_mutual(env, mind, tail)
      check_valid_elimination(env, sigma, mind, mib, u, lrecspec, rec_hyp)
      let sigma = if lrecspec.length() == 1 &&
        !(rec_hyp && mis_is_recursive(mip)) {
        sigma
      } else {
        let mut sigma = sigma
        for spec in lrecspec {
          let (indi, _, s) = spec
          let ni = indi.idx
          let inst = match mib.mind_template {
            None => @engine.EInstance::kind(sigma, u)
            Some(templ) => templ.template_defaults
          }
          let ind_sort = @kernel.subst_instance_sort(
            inst,
            mib.mind_packets[ni].mind_sort,
          )
          let out_sort : @kernel.Sort = match
            @engine.ERelevance::kind(
              sigma,
              @engine.ESorts::relevance_of_sort(s),
            ) {
            Irrelevant => SProp
            Relevant => Prop
            RelevanceVar(q) => VSort(q, @kernel.type0)
          }
          let g = sigma.elim_graph()
          let elim_to = (q1 : @kernel.Quality, q2 : @kernel.Quality) => {
            g.eliminates_to(q1, q2)
          }
          if !@kernel.is_allowed_fixpoint(elim_to, ind_sort, out_sort) {
            sigma = sigma.set_elim_to(ind_sort.quality(), out_sort.quality()) catch {
              @kernel.EliminationErrorExn(_) => sigma
              e => raise e
            }
          }
        }
        sigma
      }
      // Compute values for gen_elim
      let listdepkind : @list.List[IndrecBlock] = tail
        .map(spec => {
          let (indi, dep, s) = spec
          (indi.idx, mib.mind_packets[indi.idx], dep, s)
        })
        .prepend((mind.idx, mip, dep, s))
      // Get parameters, and generalize them for UnivPoly + TemplatePoly
      let (sigma, uparams, nuparams) = indrec_get_params_sep(sigma, mib, u)
      // Compute eliminators' types and terms
      let print_constr = (
        env : @kernel.Env,
        sigma : @engine.EvarMap,
        c : @kernel.Constr,
      ) => @engine.Internal::print_constr_env(env, sigma, c)
      let twos = @list.List(Array::make(listdepkind.length(), 2))
      let f : LibBindingT[
        (@list.List[@kernel.Constr], @list.List[@kernel.Constr]),
      ] = (s, sigma) => {
        let (sigma, recs_ty) = LibBindingState::list_mapi(
          (i, _) => {
            gen_elim_type(
              cache,
              print_constr,
              rec_hyp,
              mind.mind,
              u,
              mib,
              uparams,
              nuparams,
              listdepkind,
              i,
            )
          },
          twos,
        )(s, sigma)
        let (sigma, recs_tm) = LibBindingState::list_mapi(
          (i, _) => {
            gen_elim_term(
              cache,
              print_constr,
              rec_hyp,
              mind.mind,
              u,
              mib,
              uparams,
              nuparams,
              listdepkind,
              i,
            )
          },
          twos,
        )(s, sigma)
        (sigma, (recs_ty, recs_tm))
      }
      LibBindingState::run(env, sigma, f)
    }
    Empty =>
      abort(
        "Anomaly: build_mutual_induction_scheme expects a non empty list of inductive types.",
      )
  }
}

///|
/// [build_mutual_induction_scheme env sigma ?force_mutual lrecspec u]:
/// builds mutual (recursive) induction schemes.
pub fn build_mutual_induction_scheme(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  force_mutual~ : Bool = false,
  lrecspec : @list.List[(@kernel.Inductive, DepFlag, @kernel.Sort)],
  u : @kernel.Instance,
) -> (@engine.EvarMap, @list.List[@kernel.Constr]) raise {
  ignore(force_mutual)
  let cache = WarningSchemeAll::empty_cache()
  let (sigma, (_, recs_tm)) = build_mutual_induction_scheme_gen(
    cache, true, env, sigma, lrecspec, u,
  )
  (sigma, recs_tm)
}

///|
/// [build_induction_scheme env sigma (ind, u) dep kind]: builds a recursive
/// induction scheme (Peano-induction style) in the given sort.
pub fn build_induction_scheme(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  indu : (@kernel.Inductive, @kernel.Instance),
  dep : DepFlag,
  kind : @kernel.Sort,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let (ind, u) = indu
  let cache = WarningSchemeAll::empty_cache()
  let (sigma, (_, recs_tm)) = build_mutual_induction_scheme_gen(
    cache,
    true,
    env,
    sigma,
    @list.List([(ind, dep, kind)]),
    u,
  )
  (sigma, indrec_list_hd(recs_tm))
}

///|
/// [build_case_analysis_scheme env sigma (ind, u) dep kind]: the case
/// analysis scheme and its type.
pub fn build_case_analysis_scheme(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  indu : (@kernel.Inductive, @kernel.Instance),
  dep : DepFlag,
  kind : @kernel.Sort,
) -> (@engine.EvarMap, @kernel.Constr, @kernel.Constr) raise {
  let (ind, u) = indu
  let cache = WarningSchemeAll::empty_cache()
  let (sigma, (recs_ty, recs_tm)) = build_mutual_induction_scheme_gen(
    cache,
    false,
    env,
    sigma,
    @list.List([(ind, dep, kind)]),
    u,
  )
  (sigma, indrec_list_hd(recs_tm), indrec_list_hd(recs_ty))
}
