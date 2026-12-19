// Port of plugins/ltac2/tac2intern.ml (part 4): entry points, subtyping,
// globalization, typed notations and the registration of the generic
// internalizers. See tac2intern.mbt for the deviations.

///|
/// [context]
pub type Context = @list.List[(String, (Int32, GlbTypexpr[Int32]))]

///|
/// [intern ~strict univs ctx e]
pub fn intern(
  strict~ : Bool,
  univs : @engine.UniverseBinders,
  ctx : @list.List[(String, (Int32, GlbTypexpr[Int32]))],
  e : RawTacexpr,
) -> (GlbTacexpr, (Int32, GlbTypexpr[Int32])) raise {
  let env = empty_env(strict~, univs)
  // XXX not doing check_unused_variables
  let env = ctx.fold(init=env, (accu, it) => {
    let (id, t) = it
    push_name(Name(id), polymorphic(t), accu)
  })
  let (e, t) = t2intern_intern_rec(env, None, e)
  let count = Ref(0)
  let vars = Ref(@sorted_map.SortedMap::empty())
  let t = normalize(env, (count, vars), t)
  (e, (count.val, t))
}

///|
/// [intern_accumulate_errors ~strict ctx e]
pub fn intern_accumulate_errors(
  strict~ : Bool,
  ctx : @list.List[(String, (Int32, GlbTypexpr[Int32]))],
  e : RawTacexpr,
) -> (GlbTacexpr, (Int32, GlbTypexpr[Int32]), @list.List[(@lib.Loc?, @lib.Pp)]) raise {
  let env = empty_env(strict~, accumulate_errors=true, @engine.empty_binders)
  // XXX not doing check_unused_variables
  let env = ctx.fold(init=env, (accu, it) => {
    let (id, t) = it
    push_name(Name(id), polymorphic(t), accu)
  })
  let (e, t) = t2intern_intern_rec(env, None, e)
  let count = Ref(0)
  let vars = Ref(@sorted_map.SortedMap::empty())
  let t = normalize(env, (count, vars), t)
  (e, (count.val, t), get_errors(env))
}

///|
/// [intern_typedef self (ids, t)]
pub fn intern_typedef(
  self_ : @sorted_map.SortedMap[String, (@kernel.KerName, Int32)],
  def : (@list.List[@vernac.Lident], RawTypedef),
) -> (Int32, GlbTypedef) raise {
  let (ids, t) = def
  // univs should not matter for Ltac2 types
  let env = set_rec(self_, empty_env(@engine.empty_binders))
  // Initialize type parameters
  let ids = ids.map(id => get_alias(id, env))
  let count = Ref(ids.length())
  let vars : Ref[@sorted_map.SortedMap[Int32, GlbTypexpr[Int32]]] = Ref(
    @sorted_map.SortedMap::empty(),
  )
  ids.eachi((n, id) => vars.val = vars.val.insert(id, GTypVar(n)))
  // Do not accept unbound type variables
  let env = reject_unbound_tvar(env)
  let intern = (t : RawTypexpr) => {
    let t = t2intern_intern_type(env, t)
    normalize(env, (count, vars), t)
  }
  let count = count.val
  match t {
    CTydDef(None) => (count, GTydDef(None))
    CTydDef(Some(t)) => (count, GTydDef(Some(intern(t))))
    CTydAlg(constrs) => {
      let map = (
        x : (@vernac.VernacFlags, @vernac.Lident, @list.List[RawTypexpr]),
      ) => {
        let (atts, c, t) = x
        let warn = @vernac.Attributes::parse(@vernac.attr_user_warns, atts)
        let t = t.map(intern)
        (warn, c.v, t)
      }
      let constrs = constrs.map(map)
      let getn = (
        acc : (Int32, Int32),
        c : (@lib.UserWarn?, String, @list.List[GlbTypexpr[Int32]]),
      ) => {
        let (const_, nonconst) = acc
        match c.2 {
          Empty => (const_ + 1, nonconst)
          More(_) => (const_, nonconst + 1)
        }
      }
      let (nconst, nnonconst) = constrs.fold(init=(0, 0), getn)
      let galg = {
        galg_constructors: constrs,
        galg_nconst: nconst,
        galg_nnonconst: nnonconst,
      }
      (count, GTydAlg(galg))
    }
    CTydRec(fields) => {
      let fields = fields.map(f => {
        let (c, mut_, t) = f
        (c, mut_, intern(t))
      })
      (count, GTydRec(fields))
    }
    CTydOpn => (count, GTydOpn)
  }
}

///|
/// [intern_open_type t]
pub fn intern_open_type(t : RawTypexpr) -> (Int32, GlbTypexpr[Int32]) raise {
  let env = empty_env(@engine.empty_binders)
  let t = t2intern_intern_type(env, t)
  let count = Ref(0)
  let vars = Ref(@sorted_map.SortedMap::empty())
  let t = normalize(env, (count, vars), t)
  (count.val, t)
}

// Subtyping -----------------------------------------------------------------

///|
/// [check_subtype t1 t2]: returns [true] iff all values of instances of
/// type [t1] also have type [t2].
pub fn check_subtype(
  t1 : (Int32, GlbTypexpr[Int32]),
  t2 : (Int32, GlbTypexpr[Int32]),
) -> Bool raise {
  let env = empty_env(@engine.empty_binders)
  let t1 = t2intern_fresh_type_scheme(env, t1)
  // We build a substitution mimicking rigid variable by using dummy tuples
  let rigid = (i : Int32) => GTypRef(Tuple(i + 1), @list.List([]))
  let (n, t2) = t2
  let subst = Array::makei(n, rigid)
  let substf = (i : Int32) => subst[i]
  let t2 = typing_env_subst_type(substf, t2)
  try {
    unify0(env, t1, t2)
    true
  } catch {
    CannotUnify(_) => false
    e => raise e
  }
}

// Globalization -------------------------------------------------------------

///|
/// [get_projection0 var]
fn t2intern_get_projection0(
  var_ : OrRelid[@kernel.KerName],
) -> @kernel.KerName raise {
  match var_ {
    RelId(qid) => {
      let kn = locate_projection(qid) catch {
        e if @lib.Loc::strip(e) is @library.NotFound =>
          @lib.user_err(
            @library.pr_qualid(qid) + @lib.str(" is not a projection"),
            loc?=qid.loc,
          )
        e => raise e
      }
      kn
    }
    AbsKn(kn) => kn
  }
}

///|
/// [globalize_gen ~tacext ids tac]
fn t2intern_globalize_gen(
  tacext~ : (@lib.Loc?, RawExt) -> RawTacexpr raise,
  ids : @sorted_set.SortedSet[String],
  tac : RawTacexpr,
) -> RawTacexpr raise {
  fn globalize(
    env : (@list.List[@kernel.KerName], @sorted_set.SortedSet[String]),
    e : RawTacexpr,
  ) -> RawTacexpr raise {
    let (scopes, ids) = env
    let loc = e.loc
    match e.v {
      CTacAtm(_) => e
      CTacRef(ref_) => {
        let mem = (id : String) => ids.contains(id)
        match get_variable0(mem, ref_) {
          ArgVar(_) => e
          ArgArg(kn) => {
            t2intern_check_deprecated_ltac2(loc?, ref_, kn)
            @lib.CAst::make(CTacRef(AbsKn(kn)), loc?)
          }
        }
      }
      CTacCst(qid) => {
        let knc = t2intern_get_constructor((), qid)
        @lib.CAst::make(CTacCst(AbsKn(knc)), loc?)
      }
      CTacFun(bnd, e) => {
        let mut pats = @list.List([])
        let mut accu = ids
        for pat in bnd {
          accu = ids_of_pattern(accu, pat)
          let pat = t2intern_globalize_pattern(ids, pat)
          pats = @list.List::cons(pat, pats)
        }
        let bnd = pats.rev()
        let ids = accu
        let e = globalize((scopes, ids), e)
        @lib.CAst::make(CTacFun(bnd, e), loc?)
      }
      CTacApp(e, el) => {
        let e = globalize(env, e)
        let el = el.map(e => globalize(env, e))
        @lib.CAst::make(CTacApp(e, el), loc?)
      }
      CTacLet(isrec, bnd, e) => {
        let ext = bnd.fold(init=@sorted_set.SortedSet::empty(), (accu, pe) => {
          ids_of_pattern(accu, pe.0)
        })
        let eids = ext.union(ids)
        let e = globalize((scopes, eids), e)
        let map = (pe : (RawPatexpr, RawTacexpr)) => {
          let (qid, e) = pe
          let ids = if isrec { eids } else { ids }
          let qid = t2intern_globalize_pattern(ids, qid)
          (qid, globalize((scopes, ids), e))
        }
        let bnd = bnd.map(map)
        @lib.CAst::make(CTacLet(isrec, bnd, e), loc?)
      }
      CTacSyn(syn) => {
        let v = t2intern_expand_notation(loc?, scopes, syn)
        globalize(env, v)
      }
      CTacCnv(e, t) => {
        let e = globalize(env, e)
        @lib.CAst::make(CTacCnv(e, t), loc?)
      }
      CTacSeq(e1, e2) => {
        let e1 = globalize(env, e1)
        let e2 = globalize(env, e2)
        @lib.CAst::make(CTacSeq(e1, e2), loc?)
      }
      CTacIft(e, e1, e2) => {
        let e = globalize(env, e)
        let e1 = globalize(env, e1)
        let e2 = globalize(env, e2)
        @lib.CAst::make(CTacIft(e, e1, e2), loc?)
      }
      CTacCse(e, bl) => {
        let e = globalize(env, e)
        let bl = bl.map(b => {
          // [globalize_case]: OCaml evaluates the pair right to left
          let (p, e) = b
          let e = globalize(env, e)
          let p = t2intern_globalize_pattern(ids, p)
          (p, e)
        })
        @lib.CAst::make(CTacCse(e, bl), loc?)
      }
      CTacRec(def, r) => {
        let def = match def {
          None => None
          Some(def) => Some(globalize(env, def))
        }
        let map = (pe : (OrRelid[@kernel.KerName], RawTacexpr)) => {
          let (p, e) = pe
          let p = t2intern_get_projection0(p)
          let e = globalize(env, e)
          (AbsKn(p), e)
        }
        @lib.CAst::make(CTacRec(def, r.map(map)), loc?)
      }
      CTacPrj(e, p) => {
        let e = globalize(env, e)
        let p = t2intern_get_projection0(p)
        @lib.CAst::make(CTacPrj(e, AbsKn(p)), loc?)
      }
      CTacSet(e, p, e_) => {
        let e = globalize(env, e)
        let p = t2intern_get_projection0(p)
        let e_ = globalize(env, e_)
        @lib.CAst::make(CTacSet(e, AbsKn(p), e_), loc?)
      }
      CTacExt(arg) => tacext(loc, arg)
      CTacGlb(prms, args, body, ty) => {
        let args = args.map(x => {
          let (na, arg, ty) = x
          (na, globalize(env, arg), ty)
        })
        @lib.CAst::make(CTacGlb(prms, args, body, ty), loc?)
      }
    }
  }

  globalize((current_scopes(), ids), tac)
}

///|
/// [globalize_pattern ids p] (local to [globalize_gen])
fn t2intern_globalize_pattern(
  ids : @sorted_set.SortedSet[String],
  p : RawPatexpr,
) -> RawPatexpr raise {
  let loc = p.loc
  match p.v {
    CPatVar(_) | CPatAtm(_) => p
    CPatRef(cst, pl) => {
      let knc = t2intern_get_constructor((), cst)
      let cst = AbsKn(knc)
      let pl = pl.map(p => t2intern_globalize_pattern(ids, p))
      @lib.CAst::make(CPatRef(cst, pl), loc?)
    }
    CPatCnv(pat, ty) => {
      let pat = t2intern_globalize_pattern(ids, pat)
      @lib.CAst::make(CPatCnv(pat, ty), loc?)
    }
    CPatOr(pl) => {
      let pl = pl.map(p => t2intern_globalize_pattern(ids, p))
      @lib.CAst::make(CPatOr(pl), loc?)
    }
    CPatAs(p, x) =>
      @lib.CAst::make(CPatAs(t2intern_globalize_pattern(ids, p), x), loc?)
    CPatRecord(pats) => {
      let map = (pe : (OrRelid[@kernel.KerName], RawPatexpr)) => {
        let (p, e) = pe
        let p = t2intern_get_projection0(p)
        let e = t2intern_globalize_pattern(ids, e)
        (AbsKn(p), e)
      }
      @lib.CAst::make(CPatRecord(pats.map(map)), loc?)
    }
  }
}

///|
/// [globalize ids tac]
fn t2intern_globalize(
  ids : @sorted_set.SortedSet[String],
  tac : RawTacexpr,
) -> RawTacexpr raise {
  let tacext : (@lib.Loc?, RawExt) -> RawTacexpr raise = (loc, ext) => {
    let arg = @lib.str(ext.tag_repr())
    @lib.user_err(
      @lib.str("Cannot globalize generic arguments of type") + @lib.spc() + arg,
      loc?,
    )
  }
  t2intern_globalize_gen(tacext~, ids, tac)
}

///|
/// [intern_abbrev depr body]
pub fn intern_abbrev(
  depr : @lib.Deprecation?,
  body : RawTacexpr,
) -> AbbrevData raise {
  let env = empty_env(strict=true, @engine.empty_binders)
  let (body, ty) = t2intern_intern_rec(env, None, body)
  let count = Ref(0)
  let vars = Ref(@sorted_map.SortedMap::empty())
  let ty = normalize(env, (count, vars), ty)
  let prms = count.val
  { abbrev_body: body, abbrev_ty: ty, abbrev_prms: prms, abbrev_depr: depr, }
}

///|
/// [typed_notations] (the option "Ltac2 Typed Notations")
let t2intern_typed_notations : @library.Getter[Bool] = @library.declare_bool_option_and_ref(
  key=["Ltac2", "Typed", "Notations"],
  value=true,
) catch {
  e =>
    abort(
      "Tac2intern: cannot declare option: " +
      @lib.string_of_ppcmds(@lib.CErrors::print(e)),
    )
}

///|
/// [intern_notation_data ids body]
pub fn intern_notation_data(
  ids : @sorted_set.SortedSet[String],
  body : RawTacexpr,
) -> NotationData raise {
  if (t2intern_typed_notations.get)() {
    let env = empty_env(strict=true, @engine.empty_binders)
    let mut env = env
    let mut argtys = @sorted_map.SortedMap::empty()
    for id in @kernel.id_set_elements(ids) {
      let ty = GTypVar(fresh_id(env))
      env = push_name(Name(id), monomorphic(ty), env)
      argtys = argtys.insert(id, ty)
    }
    let env = env
    let (body, ty) = t2intern_intern_rec(env, None, body)
    t2intern_check_unused_variables(
      env,
      @list.List(
        @kernel.id_map_bindings(argtys).map(b => @kernel.Name::Name(b.0)),
      ),
    )
    let count = Ref(0)
    let vars = Ref(@sorted_map.SortedMap::empty())
    // [Id.Map.map] applies the function in increasing order of the keys
    let mut argtys_ = @sorted_map.SortedMap::empty()
    for b in @kernel.id_map_bindings(argtys) {
      argtys_ = argtys_.insert(b.0, normalize(env, (count, vars), b.1))
    }
    let ty = normalize(env, (count, vars), ty)
    let prms = count.val
    TypedNota(nota_prms=prms, nota_argtys=argtys_, nota_ty=ty, nota_body=body)
  } else {
    let body = t2intern_globalize(ids, body)
    UntypedNota(body)
  }
}

// Registering ---------------------------------------------------------------

///|
/// [genintern_core ?check_unused ist locals expected v]
fn t2intern_genintern_core(
  check_unused~ : Bool = true,
  ist : @interp.GlobSign,
  locals : @list.List[(@kernel.Name, MixTypeScheme)],
  expected : GlbTypexpr[Int32]?,
  v : RawTacexpr,
) -> (TypingEnv, GlbTacexpr, GlbTypexpr[Int32]) raise {
  let env = match ist.extra.get(t2intern_ltac2_env) {
    None =>
      // Only happens when Ltac2 is called from a toplevel ltac1 quotation
      empty_env(strict=ist.strict_check, ist.intern_sign.intern_univs)
    Some(env) => env
  }
  let env = locals.fold(init=env, (env, nt) => push_name(nt.0, nt.1, env))
  let loc = v.loc
  let (v, t) = t2intern_intern_rec(env, expected, v)
  if check_unused {
    t2intern_check_unused_variables(loc?, env, locals.map(x => x.0))
  }
  (env, v, t)
}

///|
/// [genintern_warn_not_unit ?check_unused ist locals v]
pub fn genintern_warn_not_unit(
  check_unused~ : Bool = true,
  ist : @interp.GlobSign,
  locals : @list.List[(@kernel.Name, MixTypeScheme)],
  v : RawTacexpr,
) -> GlbTacexpr raise {
  let loc = v.loc
  let (env, v, t) = t2intern_genintern_core(check_unused~, ist, locals, None, v)
  t2intern_check_elt_unit(loc, env, t)
  v
}

///|
/// [genintern ?check_unused ist locals expected v]
pub fn genintern(
  check_unused~ : Bool = true,
  ist : @interp.GlobSign,
  locals : @list.List[(@kernel.Name, MixTypeScheme)],
  expected : GlbTypexpr[Int32],
  v : RawTacexpr,
) -> GlbTacexpr raise {
  let (_, v, _) = t2intern_genintern_core(
    check_unused~,
    ist,
    locals,
    Some(expected),
    v,
  )
  v
}

///|
/// The internalization of [wit_ltac2_constr] (first [let () = ...]).
fn t2intern_intern_ltac2_constr(
  _loc : @lib.Loc?,
  ist : @interp.GlobSign,
  tac : RawTacexpr,
) -> (@sorted_set.SortedSet[String], GlbTacexpr) raise {
  let t_preterm = monomorphic(
    GTypRef(Other(t2intern_t_preterm), @list.List([])),
  )
  let ntn_vars = ist.intern_sign.notation_variable_status
  let mut locals = @list.List([])
  for b in @kernel.id_map_bindings(ntn_vars) {
    locals = @list.List::cons((@kernel.Name::Name(b.0), t_preterm), locals)
  }
  // don't check unused variables: we may be in the case of eg "Notation foo
  // x := (ltac2:(tac) + x)" which shouldn't call x unused
  let (env, v, t) = t2intern_genintern_core(
    check_unused=false,
    ist,
    locals,
    None,
    tac,
  )
  t2intern_check_elt_unit(tac.loc, env, t)
  let unused = t2intern_list_unused_variables(env, locals.map(x => x.0))
  let ids = @sorted_set.SortedSet::from_iter(ntn_vars.keys())
  let ids = unused.fold(init=ids, (ids, id) => ids.remove(id))
  for id in @kernel.id_set_elements(ids) {
    let status = match ist.intern_sign.notation_variable_status.get(id) {
      Some(s) => s
      None => abort("Tac2intern: CMap.get")
    }
    match status.ntnvar_typ {
      NtnInternTypeAny(_) => ()
      NtnInternTypeOnlyBinder =>
        @lib.user_err(
          @lib.str("Cannot use binder notation variable ") +
          @lib.str(id) +
          @lib.str(" as a preterm."),
          loc?=tac.loc,
        )
    }
  }
  (ids, v)
}

///|
/// [intern_var_quotation_gen ?loc ~ispat ist (kind, { CAst.v = id; loc })]
fn t2intern_intern_var_quotation_gen(
  _loc : @lib.Loc?,
  ispat~ : Bool,
  ist : @interp.GlobSign,
  v : (@vernac.Lident?, @vernac.Lident),
) -> (VarQuotationKind, String) raise {
  let (kind, { v: id, loc, }) = v
  let kind = match kind {
    None => ConstrVar
    Some(kind) =>
      match kind.v {
        "constr" => ConstrVar
        "preterm" => PretermVar
        "pattern" => PatternVar
        "hyp" => HypVar
        _ =>
          @lib.user_err(
            @lib.str("Unknown Ltac2 variable quotation kind") +
            @lib.spc() +
            @lib.str(kind.v),
            loc?=kind.loc,
          )
      }
  }
  let typ = match kind {
    ConstrVar =>
      if ispat {
        @lib.user_err(
          @lib.str("constr quotations not supported in tactic patterns."),
          loc?,
        )
      } else {
        t2intern_t_constr
      }
    PretermVar =>
      if ispat {
        @lib.user_err(
          @lib.str("preterm quotations not supported in tactic patterns."),
          loc?,
        )
      } else {
        t2intern_t_preterm
      }
    PatternVar =>
      if !ispat {
        @lib.user_err(
          @lib.str("pattern quotations not supported outside tactic patterns."),
          loc?,
        )
      } else {
        t2intern_t_pattern
      }
    HypVar =>
      // XXX allow this?
      if ispat {
        @lib.user_err(
          @lib.str("hyp quotations not supported in tactic patterns."),
          loc?,
        )
      } else {
        t2intern_t_ident
      }
  }
  let env = match ist.extra.get(t2intern_ltac2_env) {
    None =>
      // Only happens when Ltac2 is called from a constr or ltac1 quotation
      empty_env(strict=ist.strict_check, ist.intern_sign.intern_univs)
    Some(env) => env
  }
  // Special handling of notation variables
  if ist.intern_sign.notation_variable_status.contains(id) {
    // Always fail for constr, never for preterm
    typing_env_unify(
      loc?,
      env,
      GTypRef(Other(t2intern_t_preterm), @list.List([])),
      GTypRef(Other(typ), @list.List([])),
    )
  }
  let t = find_var(id, env) catch {
    @library.NotFound =>
      @lib.user_err(@lib.str("Unbound value ") + @lib.str(id), loc?)
  }
  let t = t2intern_fresh_mix_type_scheme(env, t)
  typing_env_unify(loc?, env, t, GTypRef(Other(typ), @list.List([])))
  (kind, id)
}

///|
/// [intern_var_quotation ?loc]
fn t2intern_intern_var_quotation(
  loc : @lib.Loc?,
  ist : @interp.GlobSign,
  v : (@vernac.Lident?, @vernac.Lident),
) -> (VarQuotationKind, String) raise {
  t2intern_intern_var_quotation_gen(loc, ispat=false, ist, v)
}

///|
/// [intern_var_quotation_pat ?loc ist v]
fn t2intern_intern_var_quotation_pat(
  _loc : @lib.Loc?,
  ist : @interp.GlobSign,
  v : (@vernac.Lident?, @vernac.Lident),
) -> (VarQuotationKind, String) raise {
  t2intern_intern_var_quotation_gen(None, ispat=true, ist, v)
}

///|
/// The [let () = ...] blocks of the module (in source order; only function
/// definitions separate them).
fn init_tac2intern_1() -> Unit {
  @interp.register_intern_constr(wit_ltac2_constr, t2intern_intern_ltac2_constr)
  @tactics.Gentactic::register_intern(wit_ltac2_tac, (ist, tac) => {
    // XXX should we try to get an env from the ist?
    let env = empty_env(strict=ist.strict_check, ist.intern_sign.intern_univs)
    let (tac, _) = t2intern_intern_rec(
      env,
      Some(GTypRef(Tuple(0), @list.List([]))),
      tac,
    )
    (ist, tac)
  })
  @interp.register_intern_constr(
    wit_ltac2_var_quotation, t2intern_intern_var_quotation,
  )
  @interp.register_intern_pat(
    wit_ltac2_var_quotation, t2intern_intern_var_quotation_pat,
  )
  @pretyping.Gensubst::register_constr_subst(wit_ltac2_var_quotation, (_, v) =>
    v)
}
