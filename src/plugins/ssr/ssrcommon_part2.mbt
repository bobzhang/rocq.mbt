// Port of plugins/ssr/ssrcommon.ml (+ ssrcommon.mli), part 2: the
// abstraction of open terms over their evars ([abs_evars],
// [abs_evars_pirrel], [abs_cterm]), the ssreflect library references,
// [discharge_hyp], [rewritetac], [abs_ssrterm], [ssr_n_tac], the
// constr_expr builders, [pf_interp_ty], [saturate] and [refine_with].
//
// Deviations: see the list in ssrcommon.mbt.

// Open term to lambda-term coercion
//
// This operation takes a goal gl and an open term (sigma, t), and
// returns a term t' where all the new evars in sigma are abstracted
// with the mkAbs argument, i.e., for mkAbs = mkLambda then there is
// some duplicate-free array args of evars of sigma such that the
// term mkApp (t', args) is convertible to t.
// This makes a useful shorthand for local definitions in proofs,
// i.e., pose succ := _ + 1 means pose succ := fun n : nat => n + 1,
// and, in context of the 4CT library, pose mid := maps id means
//    pose mid := fun d : detaSet => @maps d d (@id (datum d))
// Note that this facility does not extend to set, which tries
// instead to fill holes by matching a goal subterm.
// The argument to "have" et al. uses product abstraction, e.g.
//    have Hmid: forall s, (maps id s) = s.
// stands for
//    have Hmid: forall (d : dataSet) (s : seq d), (maps id s) = s.
// We also use this feature for rewrite rules, so that, e.g.,
//   rewrite: (plus_assoc _ 3).
// will execute as
//   rewrite (fun n => plus_assoc n 3)
// i.e., it will rewrite some subterm .. + (3 + ..) to .. + 3 + ...
// The convention is also used for the argument of the congr tactic,
// e.g., congr (x + _ * 1).
//
// Replace new evars with lambda variables, retaining local dependencies
// but stripping global ones. We use the variable names to encode the
// the number of dependencies, so that the transformation is reversible.

///|
/// [max 0 n]
fn ssrc_max0(n : Int32) -> Int32 {
  if n > 0 {
    n
  } else {
    0
  }
}

///|
/// [env_size env]
fn ssrc_env_size(env : @kernel.Env) -> Int32 {
  env.named_context().length()
}

///|
/// [resolve_typeclasses env sigma ~where ~fail]: resolves the typeclass
/// evars occurring in [where].
pub fn resolve_typeclasses(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  where_~ : @kernel.Constr,
  fail~ : Bool,
) -> @engine.EvarMap raise {
  let evset = @engine.undefined_evars_of_term(sigma, where_)
  let filter = (k : Int32, _ : () -> @engine.EvarKind) => evset.contains(k)
  @pretyping.resolve_typeclasses(filter~, fail~, env, sigma)
}

///|
/// [abs_evar n k] (shared by [abs_evars] and [abs_evars_pirrel]): the type
/// of the evar [k] abstracted over the first [n] declarations of its
/// context.
fn ssrc_abs_evar(
  sigma : @engine.EvarMap,
  n : Int32,
  k : Int32,
) -> @kernel.Constr raise {
  let evi = sigma.find_undefined(k)
  let concl = @engine.evar_concl(evi)
  let dc = ssrc_firstn(n, @engine.evar_filtered_context(evi))
  let abs_dc = (c : @kernel.Constr, d : @kernel.NamedDecl) => {
    match d {
      NLocalDef(x, r, b, t) =>
        @engine.mk_named_letin(sigma, x, r, b, t, @engine.mk_arrow(t, r, c))
      NLocalAssum(x, r, t) => @engine.mk_named_prod(sigma, x, r, t, c)
    }
  }
  let t = dc.fold(init=concl, abs_dc)
  @engine.nf_evar(sigma, t)
}

///|
/// [List.firstn n (Array.to_list a)]
fn[A] ssrc_firstn_array(n : Int32, a : Array[A]) -> @list.List[A] raise {
  ssrc_firstn(n, @list.List(a[:]))
}

///|
/// [abs_evars env sigma0 ?(rigid = []) (sigma, c0)]: abstracts the evars of
/// [c0] that are new in [sigma] w.r.t. [sigma0] (and not [rigid]) with
/// lambdas; returns the term, the abstracted evars and the universe state
/// of [sigma].
pub fn abs_evars(
  env : @kernel.Env,
  sigma0 : @engine.EvarMap,
  sc : (@engine.EvarMap, @kernel.Constr),
  rigid~ : @list.List[Int32] = @list.List([]),
) -> (@kernel.Constr, @list.List[Int32], @engine.UState) raise {
  let (sigma, c0) = sc
  let c0 = @engine.nf_evar(sigma, c0)
  let ucst = sigma.ustate()
  let nenv = ssrc_env_size(env)
  fn put(
    evlist : @list.List[(Int32, (Int32, @kernel.Constr))],
    c : @kernel.Constr,
  ) -> @list.List[(Int32, (Int32, @kernel.Constr))] raise {
    match @engine.kind(sigma, c) {
      Evar(k, a) => {
        if sigma0.mem(k) || rigid.contains(k) {
          return evlist
        }
        let n = match evlist.lookup(k) {
          Some((n, _)) => n
          None => ssrc_max0(a.length() - nenv)
        }
        let args = ssrc_firstn_array(
          n,
          @engine.expand_existential(sigma, (k, a)),
        )
        let evlist = args.fold(init=evlist, (acc, a) => put(acc, a))
        if evlist.lookup(k) is Some(_) {
          evlist
        } else {
          let t = ssrc_abs_evar(sigma, n, k)
          put(evlist, t).prepend((k, (n, t)))
        }
      }
      _ => @engine.fold_e(sigma, (acc, c) => put(acc, c), evlist, c)
    }
  }

  let evlist = put(@list.List([]), c0)
  if evlist.is_empty() {
    (c0, @list.List([]), ucst)
  } else {
    fn lookup(
      k : Int32,
      i : Int32,
      evl : @list.List[(Int32, (Int32, @kernel.Constr))],
    ) -> (Int32, Int32) {
      match evl {
        Empty => (0, 0)
        More((k_, (n, _)), tail=evl) =>
          if k == k_ {
            (i, n)
          } else {
            lookup(k, i + 1, evl)
          }
      }
    }

    fn get(i : Int32, c : @kernel.Constr) -> @kernel.Constr {
      match @engine.kind(sigma, c) {
        Evar(ev, a) => {
          let (j, n) = lookup(ev, i, evlist)
          if j == 0 {
            @engine.map_e(sigma, c => get(i, c), c)
          } else if n == 0 {
            @engine.mk_rel(j)
          } else {
            let a = @engine.expand_existential(sigma, (ev, a))
            @engine.mk_app_e(
              @engine.mk_rel(j),
              Array::makei(n, k => get(i, a[n - 1 - k])),
            )
          }
        }
        _ =>
          @engine.map_with_binders_e(
            sigma,
            i => i + 1,
            (i, c) => get(i, c),
            i,
            c,
          )
      }
    }

    fn loop_(
      c : @kernel.Constr,
      i : Int32,
      evl : @list.List[(Int32, (Int32, @kernel.Constr))],
    ) -> @kernel.Constr {
      match evl {
        More((_, (n, t)), tail=evl) =>
          loop_(
            @engine.mk_lambda(
              @kernel.BinderAnnot::make(mk_evar_name(n), Relevant),
              get(i - 1, t),
              c,
            ),
            i - 1,
            evl,
          )
        Empty => c
      }
    }

    (loop_(get(1, c0), 1, evlist), evlist.map(p => p.0), ucst)
  }
}

// As before but if (?i : T(?j)) and (?j : P : Prop), then the lambda for i
// looks like (fun evar_i : (forall pi : P. T(pi))) thanks to "loopP" and all
// occurrences of evar_i are replaced by (evar_i evar_j) thanks to "app".
//
// If P can be solved by ssrautoprop (that defaults to trivial), then
// the corresponding lambda looks like (fun evar_i : T(c)) where c is
// the solution found by ssrautoprop.

///|
/// [ssrautoprop_tac]: the tactic solving propositional evars in
/// [refine_with] (set by ssrtacs.mlg).
pub let ssrautoprop_tac : Ref[@engine.Tactic[Unit]] = Ref(
  @engine.Goal::enter(_ => abort("Ssrcommon.ssrautoprop_tac: assert false")),
)

///|
/// [call_on_evar env sigma tac e]: runs [tac] on the evar [e] (thanks to
/// Arnaud Spiwack for this snippet).
fn ssrc_call_on_evar(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  tac : @engine.Tactic[Unit],
  e : Int32,
) -> @engine.EvarMap raise {
  try {
    let tac = @engine.tcl_then(
      @engine.PvUnsafe::tcl_setgoals(
        @list.List::singleton(@engine.with_empty_state(e)),
      ),
      tac,
    )
    let (_, init) = @engine.proofview_init(sigma, @list.List([]))
    let name = "legacy_pe"
    let (_, final_, _, _, _) = @engine.apply(
      name~,
      poly=@engine.PolyFlags::default(),
      env,
      tac,
      init,
    )
    let (gs, final_) = @engine.proofview(final_)
    if !gs.is_empty() {
      errorstrm(@lib.str("Should we tell the user?"))
    }
    final_
  } catch {
    src =>
      match @lib.Loc::strip(src) {
        @engine.TacticFailure(e) =>
          @lib.Loc::raise_with_loc(e, loc?=@lib.Loc::get_loc(src))
        _ => raise src
      }
  }
}

///|
/// An entry of [abs_evars_pirrel]'s evar list: evar, (number of context
/// dependencies, abstracted type, is a proposition, relevance).
type PirrelEntry = (Int32, (Int32, @kernel.Constr, Bool, @kernel.Relevance))

///|
/// [lookup k i] of [abs_evars_pirrel]
fn ssrc_pirrel_lookup(
  k : Int32,
  i : Int32,
  evl : @list.List[PirrelEntry],
) -> (Int32, Int32) {
  match evl {
    Empty => (0, 0)
    More((k_, (n, _, _, _)), tail=evl) =>
      if k == k_ {
        (i, n)
      } else {
        ssrc_pirrel_lookup(k, i + 1, evl)
      }
  }
}

///|
/// [get evlist i c] of [abs_evars_pirrel]
fn ssrc_pirrel_get(
  sigma : @engine.EvarMap,
  evlist : @list.List[PirrelEntry],
  i : Int32,
  c : @kernel.Constr,
) -> @kernel.Constr {
  match @engine.kind(sigma, c) {
    Evar(ev, a) => {
      let (j, n) = ssrc_pirrel_lookup(ev, i, evlist)
      if j == 0 {
        @engine.map_e(sigma, c => ssrc_pirrel_get(sigma, evlist, i, c), c)
      } else if n == 0 {
        @engine.mk_rel(j)
      } else {
        let a = @engine.expand_existential(sigma, (ev, a))
        @engine.mk_app_e(
          @engine.mk_rel(j),
          Array::makei(n, k => ssrc_pirrel_get(sigma, evlist, i, a[n - 1 - k])),
        )
      }
    }
    _ =>
      @engine.map_with_binders_e(
        sigma,
        i => i + 1,
        (i, c) => ssrc_pirrel_get(sigma, evlist, i, c),
        i,
        c,
      )
  }
}

///|
/// [app extra_args i c] of [abs_evars_pirrel]
fn ssrc_pirrel_app(
  sigma : @engine.EvarMap,
  extra_args : @list.List[@kernel.Constr],
  i : Int32,
  c : @kernel.Constr,
) -> @kernel.Constr {
  let (hd, args) = @engine.decompose_app_list(sigma, c)
  if @engine.kind(sigma, hd) is Rel(j) && j == i {
    @engine.mk_app_e(
      @engine.mk_rel(j),
      extra_args.map(a => @engine.Vars::lift(i - 1, a)).concat(args).to_array(),
    )
  } else {
    @engine.map_with_binders_e(
      sigma,
      i => i + 1,
      (i, c) => ssrc_pirrel_app(sigma, extra_args, i, c),
      i,
      c,
    )
  }
}

///|
/// [abs_evars_pirrel env sigma0 (sigma, c0)]: as [abs_evars], but the
/// propositional evars the other evars depend on are solved by
/// [ssrautoprop_tac] or abstracted in the types of their dependents.
fn ssrc_abs_evars_pirrel(
  env : @kernel.Env,
  sigma0 : @engine.EvarMap,
  sc : (@engine.EvarMap, @kernel.Constr),
) -> (Int32, @kernel.Constr) raise {
  let (sigma, c0) = sc
  let c0 = @engine.nf_evar(sigma, c0)
  let nenv = ssrc_env_size(env)
  fn put(
    evlist : @list.List[PirrelEntry],
    c : @kernel.Constr,
  ) -> @list.List[PirrelEntry] raise {
    match @engine.kind(sigma, c) {
      Evar(k, a) => {
        if evlist.lookup(k) is Some(_) || sigma0.mem(k) {
          return evlist
        }
        let n = ssrc_max0(a.length() - nenv)
        let evi = sigma.find_undefined(k)
        // FIXME? this is not the right environment in general
        let k_ty = @pretyping.get_sort_quality_of(
          env,
          sigma,
          @engine.evar_concl(evi),
        )
        let is_prop = k_ty is QConstant(QProp)
        let t = ssrc_abs_evar(sigma, n, k)
        put(evlist, t).prepend(
          (k, (n, t, is_prop, @engine.evar_relevance(evi))),
        )
      }
      _ => @engine.fold_e(sigma, (acc, c) => put(acc, c), evlist, c)
    }
  }

  let evlist = put(@list.List([]), c0)
  if evlist.is_empty() {
    return (0, c0)
  }
  let evplist = {
    let depev = evlist.fold(init=@sorted_set.SortedSet::empty(), (evs, e) => {
      let (_, (_, t, _, _)) = e
      evs.union(@engine.undefined_evars_of_term(sigma, t))
    })
    evlist.filter(e => {
      let (i, (_, _, b, _)) = e
      b && depev.contains(i)
    })
  }
  let (evlist, evplist, sigma) = if evplist.is_empty() {
    (evlist, @list.List([]), sigma)
  } else {
    evplist
    .rev()
    .fold(init=(evlist, @list.List([]), sigma), (acc, p) => {
      let (ev, evp, sigma) = acc
      let (i, _) = p
      try {
        let sigma = ssrc_call_on_evar(env, sigma, ssrautoprop_tac.val, i)
        (ev.filter(e => e.0 != i), evp, sigma)
      } catch {
        e if @lib.CErrors::noncritical(e) => (ev, evp.prepend(p), sigma)
        e => raise e
      }
    })
  }
  let c0 = @engine.nf_evar(sigma, c0)
  let nf = (e : PirrelEntry) => {
    let (k, (n, t, p, r)) = e
    (k, (n, @engine.nf_evar(sigma, t), p, r))
  }
  let evlist = evlist.map(nf)
  let evplist = evplist.map(nf)
  fn loop_p(
    evlist : @list.List[PirrelEntry],
    accu : @list.List[@kernel.RelDecl],
    i : Int32,
    l : @list.List[PirrelEntry],
  ) -> @list.List[@kernel.RelDecl] {
    match l {
      Empty => accu.rev()
      More((_, (n, t, _, r)), tail=evl) => {
        let t = ssrc_pirrel_get(sigma, evlist, i - 1, t)
        let n : @kernel.Name = Name(ssr_anon_hyp + n.to_string())
        loop_p(
          evlist,
          accu.prepend(LocalAssum(@kernel.BinderAnnot::make(n, r), t)),
          i - 1,
          evl,
        )
      }
    }
  }

  fn loop_(
    c : @kernel.Constr,
    i : Int32,
    l : @list.List[PirrelEntry],
  ) -> @kernel.Constr {
    match l {
      More((_, (n, t, _, r)), tail=evl) => {
        let evs = @engine.undefined_evars_of_term(sigma, t)
        let t_evplist = evplist.filter(e => evs.contains(e.0))
        let ctx_t = loop_p(t_evplist, @list.List([]), 1, t_evplist)
        let t = @engine.it_mk_prod_or_letin_e(
          ssrc_pirrel_get(sigma, t_evplist, 1, t),
          { decls: ctx_t, },
        )
        let t = ssrc_pirrel_get(sigma, evlist, i - 1, t)
        let extra_args = t_evplist.rev_map(e => {
          @engine.mk_rel(ssrc_pirrel_lookup(e.0, i, evlist).0)
        })
        let c = if extra_args.is_empty() {
          c
        } else {
          ssrc_pirrel_app(sigma, extra_args, 1, c)
        }
        loop_(
          @engine.mk_lambda(@kernel.BinderAnnot::make(mk_evar_name(n), r), t, c),
          i - 1,
          evl,
        )
      }
      Empty => c
    }
  }

  let res = loop_(ssrc_pirrel_get(sigma, evlist, 1, c0), 1, evlist)
  (evlist.length(), res)
}

// Strip all non-essential dependencies from an abstracted term, generating
// standard names for the abstracted holes.

///|
/// [int_of_string] on a (non-empty) string of decimal digits, [None] on
/// overflow.
fn ssrc_int_of_digits(s : ArrayView[Byte]) -> Int32? {
  if s.length() == 0 {
    return None
  }
  let mut v = 0L
  for c in s {
    if !ssrc_is_digit(c) {
      return None
    }
    v = v * 10L + (c.to_int() - '0'.to_int()).to_int64()
    if v > 2147483647L {
      return None
    }
  }
  Some(v.to_int())
}

///|
/// [nb_evar_deps]: the number of dependencies encoded in the name of an
/// abstracted evar.
fn ssrc_nb_evar_deps(na : @kernel.Name) -> Int32 {
  match na {
    Name(id) => {
      let s = ssrc_bytes_of_string(id)
      let tag = ssrc_bytes_of_string(ssrc_evar_tag)
      if !ssrc_is_tagged(tag, s) {
        return 0
      }
      let m = tag.length()
      match ssrc_int_of_digits(s[m:s.length() - 3]) {
        Some(n) => n
        None => 0
      }
    }
    _ => 0
  }
}

///|
/// [type_id env sigma t] (= [Id.of_string (Namegen.hdchar env sigma t)])
pub fn type_id(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> String raise {
  @engine.hdchar(env, sigma, t)
}

///|
/// [pfe_type_relevance_of env sigma t]
fn ssrc_pfe_type_relevance_of(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr, @kernel.Relevance) raise {
  let (sigma, ty) = @pretyping.type_of(env, sigma, t)
  (sigma, ty, @pretyping.relevance_of_term(env, sigma, t))
}

///|
/// [abs_cterm env sigma n c0]: strips the non-essential dependencies of the
/// [n] abstracted evars of [c0] (the output of [abs_evars]), naming the
/// abstractions after their types.
pub fn abs_cterm(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  n : Int32,
  c0 : @kernel.Constr,
) -> @kernel.Constr raise {
  if n <= 0 {
    return c0
  }
  let noargs = [0]
  let eva : Array[Array[Int32]] = Array::make(n, noargs)
  fn strip(i : Int32, c : @kernel.Constr) -> @kernel.Constr raise {
    match @engine.kind(sigma, c) {
      App(f, a) if @engine.is_rel(sigma, f) => {
        let j = i - @engine.dest_rel(sigma, f)
        if j >= n {
          return @engine.mk_app_e(f, a.map(x => strip(i, x)))
        }
        if j < 0 {
          raise @clib.InvalidArgument("index out of bounds")
        }
        if eva[j] == noargs {
          return @engine.mk_app_e(f, a.map(x => strip(i, x)))
        }
        let dp = eva[j]
        let nd = dp.length() - 1
        let mkarg = (k : Int32) => {
          strip(i, a[if k < nd { dp[k + 1] - j } else { k + dp[0] }])
        }
        let args = []
        for k = 0; k < a.length() - dp[0]; k = k + 1 {
          args.push(mkarg(k))
        }
        @engine.mk_app_e(f, args)
      }
      _ => {
        let g : (Int32) -> Int32 raise = i => i + 1
        @engine.map_with_binders_e(sigma, g, (i, c) => strip(i, c), i, c)
      }
    }
  }

  fn strip_ndeps(
    j : Int32,
    i : Int32,
    c : @kernel.Constr,
  ) -> (@list.List[Int32], @kernel.Constr) raise {
    match @engine.kind(sigma, c) {
      Prod(x, t, c1) if i < j => {
        let (dl, c2) = strip_ndeps(j, i + 1, c1)
        if @engine.Vars::noccurn(sigma, 1, c2) {
          (dl, @engine.Vars::lift(-1, c2))
        } else {
          (dl.prepend(i), @engine.mk_prod(x, strip(i, t), c2))
        }
      }
      LetIn(x, b, t, c1) if i < j => {
        let (_, _, c1_) = @engine.dest_prod(sigma, c1)
        let (dl, c2) = strip_ndeps(j, i + 1, @engine.Vars::lift(-1, c1_))
        if @engine.Vars::noccurn(sigma, 1, c2) {
          (dl, @engine.Vars::lift(-1, c2))
        } else {
          // OCaml evaluates the tuple from the right.
          let st = strip(i, t)
          (dl, @engine.mk_letin(x, strip(i, b), st, c2))
        }
      }
      _ => (@list.List([]), strip(i, c))
    }
  }

  fn strip_evars(i : Int32, c : @kernel.Constr) -> @kernel.Constr raise {
    match @engine.kind(sigma, c) {
      Lambda(x, t1, c1) if i < n => {
        let na = ssrc_nb_evar_deps(x.name)
        let (dl, t2) = strip_ndeps(i + na, i, t1)
        let na_ = dl.length()
        eva[i] = dl.prepend(na - na_).to_array()
        let x_ : @kernel.Name = if na_ == 0 {
          Name(type_id(env, sigma, t2))
        } else {
          mk_evar_name(na_)
        }
        @engine.mk_lambda({ ..x, name: x_, }, t2, strip_evars(i + 1, c1))
      }
      _ => strip(i, c)
    }
  }

  strip_evars(0, c0)
}

///|
/// [constr_name sigma c]: the name of the head variable or constant of [c].
pub fn constr_name(sigma : @engine.EvarMap, c : @kernel.Constr) -> @kernel.Name {
  match @engine.kind(sigma, c) {
    Var(id) => Name(id)
    Cast(c_, _, _) => constr_name(sigma, c_)
    Const(cn, _) => Name(cn.get_label())
    App(c_, _) => constr_name(sigma, c_)
    _ => Anonymous
  }
}

///|
/// [pf_mkprod env sigma c ?(name=constr_name sigma c) cl]
fn ssrc_pf_mkprod(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
  cl : @kernel.Constr,
  name? : @kernel.Name,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let name = match name {
    Some(name) => name
    None => constr_name(sigma, c)
  }
  let (sigma, t, r) = ssrc_pfe_type_relevance_of(env, sigma, c)
  if !(name is Anonymous) || @engine.Vars::noccurn(sigma, 1, cl) {
    (sigma, @engine.mk_prod(@kernel.BinderAnnot::make(name, r), t, cl))
  } else {
    (
      sigma,
      @engine.mk_prod(
        @kernel.BinderAnnot::make(Name(type_id(env, sigma, t)), r),
        t,
        cl,
      ),
    )
  }
}

// Look up a name in the ssreflect internals module

///|
/// [ssrdirpath]
let ssrc_ssrdirpath : @kernel.DirPath = @kernel.DirPath::make(["ssreflect"])

///|
/// [ssrqid name]: [name] qualified by the ssreflect internals module.
pub fn ssrqid(name : String) -> @lib.CAst[@library.FullPath] {
  @library.make_qualid(ssrc_ssrdirpath, name)
}

///|
/// [mkSsrRef name]: the reference registered as
/// ["plugins.ssreflect." ^ name].
pub fn mk_ssr_ref(name : String) -> @kernel.GlobRef raise {
  let qn = "plugins.ssreflect.\{name}"
  if @library.has_ref(qn) {
    @library.lib_ref(qn)
  } else {
    @lib.user_err(
      @lib.str("Small scale reflection library not loaded (") +
      @lib.str(name) +
      @lib.str(")"),
    )
  }
}

///|
/// [mkSsrRRef name]
pub fn[A] mk_ssr_r_ref(
  name : String,
) -> (@lib.DAst[@pretyping.GlobConstrR], A?) raise {
  (@lib.DAst::make(GRef(mk_ssr_ref(name), None)), None)
}

///|
/// [mkSsrConst env sigma name]
pub fn mk_ssr_const(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  name : String,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  @engine.fresh_global_e(env, sigma, mk_ssr_ref(name))
}

///|
/// [mkProt env sigma t c]: [protect_term t c].
pub fn mk_prot(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
  c : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let (sigma, prot) = mk_ssr_const(env, sigma, "protect_term")
  let protty = @pretyping.get_type_of(env, sigma, prot)
  let (_, dom, _) = @engine.dest_prod(sigma, protty)
  // OCaml evaluates the arguments of [set_leq_sort] from the right.
  let s2 = @engine.dest_sort(sigma, dom)
  let s1 = @pretyping.get_sort_of(env, sigma, t)
  let sigma = sigma.set_leq_sort(s1, s2)
  (sigma, @engine.mk_app_e(prot, [t, c]))
}

///|
/// [mkEtaApp c n imin]: [c] applied to [|n|] de Bruijn indices from [imin]
/// (decreasing if [n > 0], increasing if [n < 0]).
pub fn mk_eta_app(
  c : @kernel.Constr,
  n : Int32,
  imin : Int32,
) -> @kernel.Constr {
  if n == 0 {
    return c
  }
  let (nargs, mkarg) = if n < 0 {
    (-n, (i : Int32) => @engine.mk_rel(imin + i))
  } else {
    let imax = imin + n - 1
    (n, (i : Int32) => @engine.mk_rel(imax - i))
  }
  @engine.mk_app_e(c, Array::makei(nargs, mkarg))
}

///|
/// [mkRefl env sigma t c]: [eq_refl t c].
pub fn mk_refl(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
  c : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let (sigma, refl) = @engine.fresh_global_e(
    env,
    sigma,
    @library.lib_ref("core.eq.refl"),
  )
  (sigma, @engine.mk_app_e(refl, [t, c]))
}

///|
/// [discharge_hyp (id', (id, mode))]: moves the hypothesis [id] back to the
/// goal under the name [id'] (as a let-in if it is a definition, unless the
/// mode is ["("]).
pub fn discharge_hyp(arg : (String, (String, String))) -> @engine.Tactic[Unit] {
  let (id_, (id, mode)) = arg
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let concl = gl.concl()
    let cl_ = @engine.Vars::subst_var(sigma, id, concl)
    let decl = @proofs.pf_get_hyp(id, gl)
    match (decl, mode) {
      (NLocalAssum(_, r, ty), _) | (NLocalDef(_, r, _, ty), "(") => {
        let id_ = @kernel.BinderAnnot::make(Name(id_), r)
        @tactics.apply_type(
          typecheck=true,
          @engine.mk_prod(id_, ty, cl_),
          @list.List::singleton(@engine.mk_var(id)),
        )
      }
      (NLocalDef(_, r, v, t), _) => {
        let id_ = @kernel.BinderAnnot::make(Name(id_), r)
        convert_concl(check=true, @engine.mk_letin(id_, v, t, cl_))
      }
    }
  })
}

///|
/// [view_error s gv]
pub fn[A] view_error(s : String, gv : SsrTerm) -> @engine.Tactic[A] raise {
  @tactics.tcl_zeromsg(@lib.str("Cannot \{s} view ") + pr_term(gv))
}

// Tactics

///|
/// [rewritetac ?(under=false) dir c]
pub fn rewritetac(
  dir : SsrDir,
  c : @kernel.Constr,
  under~ : Bool = false,
) -> @engine.Tactic[Unit] {
  // Due to the new optional arg ?tac, application shouldn't be too partial
  @engine.Goal::enter(_ => {
    @engine.tcl_then(
      @tactics.general_rewrite(
        where_=None,
        l2r=dir == L2R,
        AllOccurrences,
        freeze=true,
        dep=false,
        with_evars=false,
        (c, NoBindings),
      ),
      if under {
        @engine.cycle(1)
      } else {
        @engine.tcl_unit(())
      },
    )
  })
}

// Hooks

///|
/// [name_hint]
pub type NameHint = Ref[(Int32, Array[@kernel.Constr])?]

///|
/// [abs_ssrterm ?(resolve_typeclasses=false) ist env sigma t]: interprets
/// [t] and abstracts its new evars; returns the evar map, the term and the
/// number of abstractions.
pub fn abs_ssrterm(
  ist : Ist,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : SsrTerm,
  resolve_typeclasses~ : Bool = false,
) -> (@engine.EvarMap, @kernel.Constr, Int32) raise {
  let sigma0 = sigma
  let (sigma, ct) = interp_term(env, sigma, ist, t)
  let t = if !resolve_typeclasses {
    (sigma, ct)
  } else {
    let sigma = @pretyping.resolve_typeclasses(fail=false, env, sigma)
    (sigma, @engine.nf_evar(sigma, ct))
  }
  let (c, abstracted_away, ucst) = abs_evars(env, sigma0, t)
  let n = abstracted_away.length()
  // [t] was interpreted in [sigma0], so [ucst] extends its universe state
  let sigma = sigma0.set_ustate(ucst)
  let t = abs_cterm(env, sigma, n, c)
  (sigma, t, n)
}

///|
/// [top_id] (= [mk_internal_id "top assumption"]): registers the internal
/// name (see init_order.mbt).
pub let top_id : String = mk_internal_id("top assumption")

///|
/// [ssr_n_tac seed n]: runs the Ltac tactic [seed] (if [n = -1]) or
/// [ssr<seed><n>], looked up unqualified then in the ssreflect module.
pub fn ssr_n_tac(seed : String, n : Int32) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(_ => {
    let name = if n == -1 { seed } else { "ssr\{seed}\{n}" }
    let fail = (msg : String) => @lib.user_err(@lib.str(msg))
    let tacname = @ltac.locate_tactic(@library.qualid_of_ident(name)) catch {
      e =>
        match @lib.Loc::strip(e) {
          @clib.NotFound =>
            @ltac.locate_tactic(ssrqid(name)) catch {
              e =>
                match @lib.Loc::strip(e) {
                  @clib.NotFound =>
                    if n == -1 {
                      fail("The ssreflect library was not loaded")
                    } else {
                      fail("The tactic \{name} was not found")
                    }
                  _ => raise e
                }
            }
          _ => raise e
        }
    }
    let tacexpr : @ltac.GlobTacticArg = Reference(ArgArg((None, tacname)))
    @ltac.eval_tactic(@lib.CAst::make(TacArg(tacexpr)))
  })
}

///|
/// [donetac n] (= [ssr_n_tac "done" n])
pub fn donetac(n : Int32) -> @engine.Tactic[Unit] {
  ssr_n_tac("done", n)
}

// Constructors for constr_expr

///|
/// [mkCProp loc]
pub fn mk_c_prop(loc : @lib.Loc?) -> @interp.ConstrExpr {
  @lib.CAst::make(CSort(@interp.expr_prop_sort), loc?)
}

///|
/// [mkCType loc]
pub fn mk_c_type(loc : @lib.Loc?) -> @interp.ConstrExpr {
  @lib.CAst::make(CSort(@interp.expr_type_sort), loc?)
}

///|
/// [mkCVar ?loc id]
pub fn mk_c_var(loc? : @lib.Loc, id : String) -> @interp.ConstrExpr {
  @lib.CAst::make(CRef(@library.qualid_of_ident(loc?, id), None), loc?)
}

///|
/// [mkCHoles ?loc n]
pub fn mk_c_holes(loc? : @lib.Loc, n : Int32) -> @list.List[@interp.ConstrExpr] {
  if n <= 0 {
    @list.List([])
  } else {
    mk_c_holes(loc?, n - 1).prepend(@lib.CAst::make(CHole(None), loc?))
  }
}

///|
/// [mkCHole loc]
pub fn mk_c_hole(loc : @lib.Loc?) -> @interp.ConstrExpr {
  @lib.CAst::make(CHole(None), loc?)
}

///|
/// [mkCLambda ?loc name ty t]
pub fn mk_c_lambda(
  loc? : @lib.Loc,
  name : @kernel.Name,
  ty : @interp.ConstrExpr,
  t : @interp.ConstrExpr,
) -> @interp.ConstrExpr {
  @lib.CAst::make(
    CLambdaN(
      @list.List::singleton(
        CLocalAssum(
          @list.List::singleton(@lib.CAst::make(name, loc?)),
          None,
          Default(Explicit),
          ty,
        ),
      ),
      t,
    ),
    loc?,
  )
}

///|
/// [mkCArrow ?loc ty t]
pub fn mk_c_arrow(
  loc? : @lib.Loc,
  ty : @interp.ConstrExpr,
  t : @interp.ConstrExpr,
) -> @interp.ConstrExpr {
  @lib.CAst::make(
    CProdN(
      @list.List::singleton(
        CLocalAssum(
          @list.List::singleton(@lib.CAst::make(@kernel.Name::Anonymous)),
          None,
          Default(Explicit),
          ty,
        ),
      ),
      t,
    ),
    loc?,
  )
}

///|
/// [mkCCast ?loc t ty]
pub fn mk_c_cast(
  loc? : @lib.Loc,
  t : @interp.ConstrExpr,
  ty : @interp.ConstrExpr,
) -> @interp.ConstrExpr {
  @lib.CAst::make(CCast(t, Some(DEFAULTcast), ty), loc?)
}

///|
/// [isCHoles cl]
pub fn is_c_holes(cl : @list.List[@interp.ConstrExpr]) -> Bool {
  match cl {
    More({ v: CHole(_), .. }, tail=cl) => is_c_holes(cl)
    cl => cl.is_empty()
  }
}

///|
/// [isCxHoles ch] ([false] on the empty list, as upstream)
pub fn[A] is_cx_holes(ch : @list.List[(@interp.ConstrExpr, A?)]) -> Bool {
  match ch {
    More(({ v: CHole(_), .. }, None), tail=ch) => is_cx_holes(ch)
    _ => false
  }
}

///|
/// [pf_interp_ty ?(resolve_typeclasses=false) env sigma0 ist ty]:
/// interprets the type [ty] (forcing it to be a type with a cast), and
/// abstracts its new evars as products; returns the evar map, the number of
/// abstractions, the product and the abstraction (as lambdas).
pub fn pf_interp_ty(
  env : @kernel.Env,
  sigma0 : @engine.EvarMap,
  ist : @ltac.InterpSign,
  ty : SsrTerm,
  resolve_typeclasses~ : Bool = false,
) -> (@engine.EvarMap, Int32, @kernel.Constr, @kernel.Constr) raise {
  let n_binders = Ref(0)
  let ty : SsrTerm = match ty {
    (a, (t, None)) => {
      fn force_type(
        ty : @lib.DAst[@pretyping.GlobConstrR],
      ) -> @lib.DAst[@pretyping.GlobConstrR] {
        ty.map(g => {
          match g {
            GProd(x, r, k, s, t) => {
              n_binders.val += 1
              GProd(x, r, k, s, force_type(t))
            }
            GLetIn(x, r, v, oty, t) => {
              n_binders.val += 1
              GLetIn(x, r, v, oty, force_type(t))
            }
            _ => mk_r_cast(ty, mk_r_type).get()
          }
        })
      }

      (a, (force_type(t), None))
    }
    (_, (_, Some(ty))) => {
      fn force_type(ty : @interp.ConstrExpr) -> @interp.ConstrExpr {
        ty.map(c => {
          match c {
            CProdN(abs, t) => {
              n_binders.val += abs
                .map(b => {
                  match b {
                    CLocalAssum(nal, _, _, _) => nal
                    CLocalDef(na, _, _, _) => @list.List::singleton(na)
                    // We count a 'pat for 1; TO BE CHECKED
                    CLocalPattern(_) =>
                      @list.List::singleton(
                        @lib.CAst::make(@kernel.Name::Anonymous),
                      )
                  }
                })
                .flatten()
                .length()
              CProdN(abs, force_type(t))
            }
            CLetIn(n, v, oty, t) => {
              n_binders.val += 1
              CLetIn(n, v, oty, force_type(t))
            }
            _ => mk_c_cast(ty, mk_c_type(None)).v
          }
        })
      }

      mk_term(NoFlag, force_type(ty))
    }
  }
  let strip_cast = (st : (@engine.EvarMap, @kernel.Constr)) => {
    let (sigma, t) = st
    fn aux(t : @kernel.Constr) -> @kernel.Constr raise {
      match @engine.kind_of_type(sigma, t) {
        CastType(t, ty) if n_binders.val == 0 && @engine.is_sort_e(sigma, ty) =>
          t
        ProdType(n, s, t) => {
          n_binders.val -= 1
          @engine.mk_prod(n, s, aux(t))
        }
        LetInType(n, v, ty, t) => {
          n_binders.val -= 1
          @engine.mk_letin(n, v, ty, aux(t))
        }
        _ => anomaly("pf_interp_ty: ssr Type cast deleted by typecheck")
      }
    }

    (sigma, aux(t))
  }
  let ty = strip_cast(interp_term(env, sigma0, ist, ty))
  let (sigma, cty) = ty
  let ty = if !resolve_typeclasses {
    ty
  } else {
    let sigma = @pretyping.resolve_typeclasses(fail=false, env, sigma)
    (sigma, @engine.nf_evar(sigma, cty))
  }
  let (c, evs, ucst) = abs_evars(env, sigma0, ty)
  let n = evs.length()
  // [ty] was interpreted in [sigma0], so [ucst] extends its universe state
  let sigma0 = sigma0.set_ustate(ucst)
  let lam_c = abs_cterm(env, sigma0, n, c)
  let (ctx, c) = @engine.decompose_lambda_n_assum(sigma, n, lam_c)
  (sigma0, n, @engine.it_mk_prod_or_letin_e(c, ctx), lam_c)
}

///|
/// [exception NotEnoughProducts]
pub(all) suberror NotEnoughProducts

///|
/// [saturate ?(beta=false) ?(bi_types=false) env sigma c ?ty m]: given
/// [(c : ty)], generates [(c ??? : ty[???/...])] with [m] evars; returns
/// the application, its type, the evars (index, evar, type) and the evar
/// map.
pub fn saturate(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
  m : Int32,
  beta~ : Bool = false,
  bi_types~ : Bool = false,
  ty? : @kernel.Constr,
) -> (
  @kernel.Constr,
  @kernel.Constr,
  @list.List[(Int32, @kernel.Constr, @kernel.Constr)],
  @engine.EvarMap,
) raise {
  let (sigma, ty) = match ty {
    Some(ty) => (sigma, ty)
    None =>
      if @engine.is_template_polymorphic_ref(env, sigma, c) {
        match @engine.kind(sigma, c) {
          Ind(ind, _) => {
            let (sigma, univs) = @pretyping.get_template_parameters(
              env,
              sigma,
              ind,
              refresh_all=true,
              [],
            )
            let specif = @kernel.lookup_mind_specif(env, ind)
            let (typ, csts) = @kernel.type_of_inductive_knowing_parameters(
              specif, @kernel.empty_instance, univs,
            )
            let sigma = sigma.add_poly_constraints(src=Internal, csts)
            (sigma, @engine.of_constr(typ))
          }
          Construct(ctor, _) => {
            let ind = ctor.ind
            let (sigma, univs) = @pretyping.get_template_parameters(
              env,
              sigma,
              ind,
              refresh_all=true,
              [],
            )
            let specif = @kernel.lookup_mind_specif(env, ind)
            let (typ, csts) = @kernel.type_of_constructor_knowing_parameters(
              ctor, @kernel.empty_instance, specif, univs,
            )
            let sigma = sigma.add_poly_constraints(src=Internal, csts)
            (sigma, @engine.of_constr(typ))
          }
          _ => abort("Ssrcommon.saturate: assert false")
        }
      } else {
        (sigma, @pretyping.get_type_of(env, sigma, c))
      }
  }
  fn loop_(
    ty : @kernel.Constr,
    args : @list.List[(Int32, @kernel.Constr, @kernel.Constr)],
    sigma : @engine.EvarMap,
    n : Int32,
  ) -> (
    @kernel.Constr,
    @kernel.Constr,
    @list.List[(Int32, @kernel.Constr, @kernel.Constr)],
    @engine.EvarMap,
  ) raise {
    if n == 0 {
      let args = args.rev()
      let app = @engine.mk_app_e(c, args.map(a => a.1).to_array())
      let app = if beta { @pretyping.whd_beta(env, sigma, app) } else { app }
      (app, ty, args, sigma)
    } else {
      match @engine.kind_of_type(sigma, ty) {
        ProdType(_, src, tgt) => {
          let sigma = sigma.create_evar_defs()
          let argty = if bi_types {
            @pretyping.nf_betaiota(env, sigma, src)
          } else {
            src
          }
          let typeclass_candidate = @pretyping.is_maybe_class_type(
            env, sigma, argty,
          )
          let (sigma, x) = @engine.new_evar(
            typeclass_candidate~,
            env,
            sigma,
            argty,
          )
          loop_(
            @engine.Vars::subst1(x, tgt),
            args.prepend((m - n, x, argty)),
            sigma,
            n - 1,
          )
        }
        CastType(t, _) => loop_(t, args, sigma, n)
        LetInType(_, v, _, t) =>
          loop_(@engine.Vars::subst1(v, t), args, sigma, n)
        SortType(_) => raise NotEnoughProducts
        AtomicType(_, _) => {
          let ty = @pretyping.whd_all(env, sigma, ty) // FIXME
          match @engine.kind_of_type(sigma, ty) {
            ProdType(_, _, _) => loop_(ty, args, sigma, n)
            _ => raise NotEnoughProducts
          }
        }
      }
    }
  }

  loop_(ty, @list.List([]), sigma, m)
}

///|
/// [dependent_apply_error]
fn ssrc_dependent_apply_error() -> Error {
  @lib.UserError(None, @lib.str("Could not fill dependent hole in \"apply\""))
}

// TASSI: Sometimes Rocq's apply fails. According to my experience it may be
// related to goals that are products and with beta redexes. In that case it
// guesses the wrong number of implicit arguments for your lemma. What follows
// is just like apply, but with a user-provided number n of implicits.
//
// Refine.refine function that handles type classes and evars but fails to
// handle "dependently typed higher order evars".
//
// Assumes that the type of [t] is a telescope with [n] leading product types.
// This is always the case as the only caller of applyn uses it with the output
// of abs_evars_pirrel which starts with n lambdas generated by abstraction.
// It also assumes [t] starts with [n] Lambda nodes.
//
// Refiner.refiner that does not handle metas with a non ground type but works
// with dependently typed higher order metas.

///|
/// [applyn ?(beta=false) ~with_evars ?(first_goes_last=false) n t]
fn ssrc_applyn(
  with_evars~ : Bool,
  n : Int32,
  t : @kernel.Constr,
  beta~ : Bool = false,
  first_goes_last~ : Bool = false,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let env = gl.env()
    let concl = gl.concl()
    if with_evars {
      let refine = @proofs.refine(typecheck=false, sigma => {
        fn saturate_(
          c : @kernel.Constr,
          args : @list.List[@kernel.Constr],
          sigma : @engine.EvarMap,
          n : Int32,
        ) -> (@list.List[@kernel.Constr], @engine.EvarMap) raise {
          if n == 0 {
            (args, sigma)
          } else {
            match @engine.kind(sigma, c) {
              Lambda(_, argty, c) => {
                let argty = @pretyping.nf_betaiota(
                  env,
                  sigma,
                  @engine.Vars::substl(args.to_array(), argty),
                )
                let typeclass_candidate = @pretyping.is_maybe_class_type(
                  env, sigma, argty,
                )
                let (sigma, x) = @engine.new_evar(
                  typeclass_candidate~,
                  env,
                  sigma,
                  argty,
                )
                saturate_(c, args.prepend(x), sigma, n - 1)
              }
              _ => abort("Ssrcommon.applyn: assert false")
            }
          }
        }

        let (_, ty) = @engine.decompose_prod_n_decls_e(
          sigma,
          n,
          @pretyping.get_type_of(env, sigma, t),
        )
        let (args, sigma) = saturate_(t, @list.List([]), sigma, n)
        let ty = @engine.Vars::substl(args.to_array(), ty)
        let args = args.rev().to_array()
        let t = @engine.mk_app_e(t, args)
        let t = if beta { @pretyping.whd_beta(env, sigma, t) } else { t }
        let sigma = @ssrmatching.unify_HO(env, sigma, ty, concl)
        // Set our own set of goals. In theory saturate generates them in the
        // right order, so we could just return sigma directly, but explicit is
        // better than implicit.
        let sigma = sigma.pop_future_goals().1.push_future_goals()
        let sigma = args.fold(init=sigma, (sigma, e) => {
          match @engine.kind(sigma, e) {
            Evar(evk, _) => sigma.declare_future_goal(evk)
            _ => sigma
          }
        })
        (sigma, t)
      })
      @tactics.tcl_thenlist(
        @list.List([
          refine,
          @engine.shelve_unifiable(),
          if first_goes_last {
            @engine.cycle(1)
          } else {
            @engine.tcl_unit(())
          },
        ]),
      )
    } else {
      let sigma = sigma.push_future_goals()
      let hyps = env.named_context_val()
      let inst = @engine.identity_subst_val(hyps)
      let (t, args, sigma) = {
        // saturate with metas
        fn loop_(
          sigma : @engine.EvarMap,
          bo : @kernel.Constr,
          args : @list.List[Int32],
          n : Int32,
        ) -> (@kernel.Constr, @list.List[Int32], @engine.EvarMap) raise {
          if n == 0 {
            return (t, args, sigma)
          }
          match @engine.kind(sigma, bo) {
            Lambda(na, ty, bo) => {
              if !@engine.Vars::closed0(sigma, ty) {
                raise ssrc_dependent_apply_error()
              }
              let ty = @pretyping.nf_betaiota(env, sigma, ty)
              let relevance = na.relevance
              let (sigma, evk) = @engine.new_pure_evar(
                typeclass_candidate=false,
                hyps,
                sigma,
                relevance~,
                ty,
              )
              loop_(sigma, bo, args.prepend(evk), n - 1)
            }
            _ => abort("Ssrcommon.applyn: assert false")
          }
        }

        loop_(sigma, t, @list.List([]), n)
      }
      let (_, sigma) = sigma.pop_future_goals()
      let map = (evk : Int32) => @engine.goal_with_state(evk, gl.state())
      let sgl = args.rev_map(map)
      let ans = @engine.applist(
        t,
        args.rev_map(evk => @engine.mk_evar((evk, inst))),
      )
      let evk = gl.goal()
      if @engine.occur_evar_upto(sigma, evk, ans) {
        @pretyping.error_occur_check(env, sigma, evk, ans)
      }
      let sigma = sigma.define_(evk, ans)
      @tactics.tcl_thenlist(
        @list.List([
          @engine.PvUnsafe::tcl_evars(sigma),
          @engine.PvUnsafe::tcl_setgoals(sgl),
          if first_goes_last {
            @engine.cycle(1)
          } else {
            @engine.tcl_unit(())
          },
        ]),
      )
    }
  })
}

///|
/// [refine_with ?(first_goes_last=false) ?beta ?(with_evars=true) oc]:
/// refines the goal with the open term [oc], its new evars becoming
/// subgoals.
pub fn refine_with(
  oc : (@engine.EvarMap, @kernel.Constr),
  first_goes_last~ : Bool = false,
  beta? : Bool,
  with_evars~ : Bool = true,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let uct = oc.0.ustate()
    let (n, oc) = ssrc_abs_evars_pirrel(env, sigma, oc)
    @engine.tcl_then(
      @engine.PvUnsafe::tcl_evars(sigma.set_ustate(uct)),
      @engine.tcl_orelse(
        ssrc_applyn(with_evars~, first_goes_last~, beta?, n, oc),
        _ => @engine.tcl_zero(ssrc_dependent_apply_error()),
      ),
    )
  })
}
