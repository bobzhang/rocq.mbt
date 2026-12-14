// Port of plugins/ring/ring.ml, second part: the field table ([Add Field],
// [Print Fields], [field_lookup]) and the protection maps "field" and
// "field_cond" (from [new_field_path] on). See ring.mbt for the
// deviations.

///|
/// [new_field_path]: Stdlib.setoid_ring.Field_tac
let new_field_path : @kernel.DirPath = @kernel.DirPath::make([
  "Stdlib", plugin_dir, "Field_tac",
])

///|
/// [field_ltac s]
fn field_ltac(s : String) -> @kernel.KerName {
  @kernel.KerName::make(MPfile(new_field_path), s)
}

///|
/// [let _ = add_map "field" ...]
fn init_ring_2() -> Unit {
  add_map(
    "field",
    map_with_eq(
      base_red()
      .concat(ring_red())
      .concat(
        @list.List([
          // display_linear: evaluate polynomials and coef operations, protect
          //   field operations and make recursive call on the var map
          (
            gen_reference("plugins.field.display_linear"),
            Arg(i => {
              match i {
                9 | 10 | 11 | 13 | 15 | 16 => Eval
                12 | 14 => Rec
                _ => Prot
              }
            }),
          ),
          (
            gen_reference("plugins.field.display_pow_linear"),
            Arg(i => {
              match i {
                9 | 10 | 11 | 14 | 16 | 18 | 19 => Eval
                12 | 17 => Rec
                _ => Prot
              }
            }),
          ),
          // FEeval: evaluate polynomial, protect field
          //   operations and make recursive call on the var map
          (
            gen_reference("plugins.field.FEeval"),
            Arg(i => {
              match i {
                12 | 15 => Eval
                10 | 14 => Rec
                _ => Prot
              }
            }),
          ),
        ]),
      ),
    ),
  )
}

///|
/// [let _ = add_map "field_cond" ...]
fn init_ring_3() -> Unit {
  add_map(
    "field_cond",
    map_without_eq(
      base_red().concat(
        @list.List([
          // PCond: evaluate denum list, protect ring
          //   operations and make recursive call on the var map
          (
            gen_reference("plugins.field.PCond"),
            Arg(i => {
              match i {
                11 | 14 => Eval
                9 | 13 => Rec
                _ => Prot
              }
            }),
          ),
        ]),
      ),
    ),
  )
}

///|
/// [let _ = Redexpr.declare_reduction "simpl_field_expr" (protect_red
/// "field")]
fn init_ring_4() -> Unit {
  @tactics.declare_reduction("simpl_field_expr", (env, sigma, c) => {
    protect_red("field", env, sigma, c)
  }) catch {
    e => abort("Ring: " + @lib.string_of_ppcmds(@lib.CErrors::print(e)))
  }
}

///|
fn afield_theory() -> @kernel.GlobRef raise {
  @library.lib_ref("plugins.field.almost_field_theory")
}

///|
fn field_theory() -> @kernel.GlobRef raise {
  @library.lib_ref("plugins.field.field_theory")
}

///|
fn sfield_theory() -> @kernel.GlobRef raise {
  @library.lib_ref("plugins.field.semi_field_theory")
}

///|
fn af_ar() -> @kernel.GlobRef raise {
  @library.lib_ref("plugins.field.AF_AR")
}

///|
fn f_r() -> @kernel.GlobRef raise {
  @library.lib_ref("plugins.field.F_R")
}

///|
fn sf_sr() -> @kernel.GlobRef raise {
  @library.lib_ref("plugins.field.SF_SR")
}

///|
/// The result of [dest_field]: [(kind, r, zero, one, add, mul, sub, opp,
/// div, inv, req, rth)]
#warnings("-unused_field")
priv struct DestField {
  kind : Bool?
  r : @kernel.Constr
  zero : @kernel.Constr
  one : @kernel.Constr
  add : @kernel.Constr
  mul : @kernel.Constr
  sub : @kernel.Constr?
  opp : @kernel.Constr?
  div : @kernel.Constr
  inv : @kernel.Constr
  req : @kernel.Constr
  rth : @kernel.Constr
}

///|
/// [dest_field env sigma th_spec]
fn dest_field(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  th_spec : @kernel.Constr,
) -> DestField raise {
  let th_typ = @pretyping.get_type_of(env, sigma, th_spec)
  match @engine.kind(sigma, th_typ) {
    App(f, [r, zero, one, add, mul, sub, opp, div, inv, req]) if @engine.is_ref_x(
        env,
        sigma,
        afield_theory(),
        f,
      ) => {
      let (_, rth) = plapp(sigma, () => af_ar(), [
        r, zero, one, add, mul, sub, opp, div, inv, req, th_spec,
      ])
      {
        kind: None,
        r,
        zero,
        one,
        add,
        mul,
        sub: Some(sub),
        opp: Some(opp),
        div,
        inv,
        req,
        rth,
      }
    }
    App(f, [r, zero, one, add, mul, sub, opp, div, inv, req]) if @engine.is_ref_x(
        env,
        sigma,
        field_theory(),
        f,
      ) => {
      let (_, rth) = plapp(sigma, () => f_r(), [
        r, zero, one, add, mul, sub, opp, div, inv, req, th_spec,
      ])
      {
        kind: Some(false),
        r,
        zero,
        one,
        add,
        mul,
        sub: Some(sub),
        opp: Some(opp),
        div,
        inv,
        req,
        rth,
      }
    }
    App(f, [r, zero, one, add, mul, div, inv, req]) if @engine.is_ref_x(
        env,
        sigma,
        sfield_theory(),
        f,
      ) => {
      let (_, rth) = plapp(sigma, () => sf_sr(), [
        r, zero, one, add, mul, div, inv, req, th_spec,
      ])
      {
        kind: Some(true),
        r,
        zero,
        one,
        add,
        mul,
        sub: None,
        opp: None,
        div,
        inv,
        req,
        rth,
      }
    }
    _ => ring_error("bad field structure")
  }
}

///|
/// [field_from_carrier]
let field_from_carrier : Ref[@sorted_map.SortedMap[RingCarrierKey, FieldInfo]] = @library.Summary::ref_(
  name="field-tac-carrier-table",
  @sorted_map.SortedMap::empty(),
)

///|
/// [print_fields ()]
pub fn print_fields() -> Unit raise {
  @lib.Feedback::msg_notice(
    @lib.strbrk("The following field structures have been declared:"),
  )
  field_from_carrier.val.each((_carrier, fi) => {
    let env = @library.Global::env()
    let sigma = @engine.EvarMap::from_env(env)
    // the operands of [++] are evaluated right to left
    let req = @printing.pr_constr_env(env, sigma, fi.field_req)
    let carrier = @printing.pr_constr_env(env, sigma, fi.field_carrier)
    @lib.Feedback::msg_notice(
      @lib.hov(
        2,
        @lib.str(fi.field_name) +
        @lib.spc() +
        @lib.str("with carrier ") +
        carrier +
        @lib.spc() +
        @lib.str("and equivalence relation ") +
        req,
      ),
    )
  })
}

///|
/// [field_for_carrier r]
fn field_for_carrier(r : @kernel.Constr) -> FieldInfo raise @clib.NotFound {
  match field_from_carrier.val.get(RingCarrierKey(r)) {
    Some(e) => e
    None => raise @clib.NotFound
  }
}

///|
/// [find_field_structure env sigma l]
fn find_field_structure(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  l : @list.List[@kernel.Constr],
) -> FieldInfo raise {
  @library.check_required_library([..cdir, "Field_tac"])
  match l {
    More(t, tail=cl2) => {
      let ty = @pretyping.get_type_of(env, sigma, t)
      let check = (c : @kernel.Constr) => {
        let ty2 = @pretyping.get_type_of(env, sigma, c)
        if !@pretyping.is_conv(env, sigma, ty, ty2) {
          @lib.user_err(
            @lib.str(
              "Arguments of field_simplify do not have all the same type.",
            ),
          )
        }
      }
      cl2.each(check)
      field_for_carrier(@engine.to_constr(sigma, ty)) catch {
        @clib.NotFound =>
          @lib.user_err(
            @lib.str("Cannot find a declared field structure over") +
            @lib.spc() +
            @lib.str("\"") +
            @printing.pr_econstr_env(env, sigma, ty) +
            @lib.str("\"."),
          )
      }
    }
    Empty => abort("Ring.find_field_structure: assert false")
  }
}

///|
/// [add_field_entry e]
fn add_field_entry(e : FieldInfo) -> Unit {
  field_from_carrier.val = field_from_carrier.val.insert(
    RingCarrierKey(e.field_carrier),
    e,
  )
}

///|
/// [subst_th (subst, th)] (fields)
fn subst_field_th(subst : @kernel.Substitution, th : FieldInfo) -> FieldInfo {
  let c2 = @kernel.subst_mps(subst, th.field_carrier)
  let eq2 = @kernel.subst_mps(subst, th.field_req)
  let thm1 = @kernel.subst_mps(subst, th.field_ok)
  let thm2 = @kernel.subst_mps(subst, th.field_simpl_eq_ok)
  let thm3 = @kernel.subst_mps(subst, th.field_simpl_ok)
  let thm4 = @kernel.subst_mps(subst, th.field_simpl_eq_in_ok)
  let thm5 = @kernel.subst_mps(subst, th.field_cond)
  let tac2 = @ltac.subst_tactic(subst, th.field_cst_tac)
  let pow_tac2 = @ltac.subst_tactic(subst, th.field_pow_tac)
  let pretac2 = @ltac.subst_tactic(subst, th.field_pre_tac)
  let posttac2 = @ltac.subst_tactic(subst, th.field_post_tac)
  if physical_equal(c2, th.field_carrier) &&
    physical_equal(eq2, th.field_req) &&
    physical_equal(thm1, th.field_ok) &&
    physical_equal(thm2, th.field_simpl_eq_ok) &&
    physical_equal(thm3, th.field_simpl_ok) &&
    physical_equal(thm4, th.field_simpl_eq_in_ok) &&
    physical_equal(thm5, th.field_cond) &&
    physical_equal(tac2, th.field_cst_tac) &&
    physical_equal(pow_tac2, th.field_pow_tac) &&
    physical_equal(pretac2, th.field_pre_tac) &&
    physical_equal(posttac2, th.field_post_tac) {
    th
  } else {
    {
      field_name: th.field_name,
      field_carrier: c2,
      field_req: eq2,
      field_cst_tac: tac2,
      field_pow_tac: pow_tac2,
      field_ok: thm1,
      field_simpl_eq_ok: thm2,
      field_simpl_ok: thm3,
      field_simpl_eq_in_ok: thm4,
      field_cond: thm5,
      field_pre_tac: pretac2,
      field_post_tac: posttac2,
    }
  }
}

///|
/// [ftheory_to_obj]
let ftheory_to_obj : (FieldInfo) -> @library.Obj = @library.declare_object(
  @library.global_object_nodischarge(
    "tactic-new-field-theory",
    cache=e => add_field_entry(e),
    subst=Some((s, th) => subst_field_th(s, th)),
  ),
)

///|
/// [field_equality env sigma r inv req]
fn field_equality(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  r : @kernel.Constr,
  inv : @kernel.Constr,
  req : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  match @engine.kind(sigma, req) {
    App(f, [_]) if @engine.is_ref_x(env, sigma, rocq_eq(), f) => {
      let c = @engine.constr_of_monomorphic_global(
        @library.Global::env(),
        @library.lib_ref("core.eq.congr"),
      )
      let c = @engine.of_constr(c)
      (sigma, @engine.mk_app_e(c, [r, r, inv]))
    }
    _ => {
      let _setoid = setoid_of_relation(env, sigma, r, req)
      let signature = (@list.List([Some((r, Some(req)))]), Some((r, Some(req))))
      let (sigma, _inv_m, inv_m_lem) = @tactics.RewriteInternal::default_morphism(
        env, sigma, signature, inv,
      ) catch {
        e if @lib.Loc::strip(e) is @clib.NotFound =>
          ring_error("field inverse should be declared as a morphism")
        e => raise e
      }
      (sigma, inv_m_lem)
    }
  }
}

///|
/// [add_field_theory0 env sigma name fth eqth morphth cst_tac inj
/// (pre,post) power sign odiv]
fn add_field_theory0(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  name : String,
  fth : @interp.ConstrExpr,
  eqth : (@kernel.Constr, @kernel.Constr)?,
  morphth : CoeffSpec[@kernel.Constr],
  cst_tac : CstTacSpec?,
  inj : @kernel.Constr?,
  pre : @ltac.RawTacticExpr?,
  post : @ltac.RawTacticExpr?,
  power : (CstTacSpec, @interp.ConstrExpr)?,
  sign : @interp.ConstrExpr?,
  odiv : @interp.ConstrExpr?,
) -> Unit raise {
  @library.check_required_library([..cdir, "Field_tac"])
  let (sigma, fth) = ic(env, sigma, fth)
  let { r, add, mul, opp, inv, req, rth, .. } = dest_field(env, sigma, fth)
  let (sigma, sth, ext) = build_setoid_params(
    env, sigma, r, add, mul, opp, req, eqth,
  )
  let eqth = Some((sth, ext))
  add_theory0(
    env, sigma, name, rth, eqth, morphth, cst_tac, pre, post, power, sign, odiv,
  )
  let (sigma, (pow_tac, pspec)) = interp_power(env, sigma, power)
  let (sigma, sspec) = interp_sign(env, sigma, sign)
  let (sigma, dspec) = interp_div(env, sigma, odiv)
  let (sigma, inv_m) = field_equality(env, sigma, r, inv, req)
  let (sigma, rk) = reflect_coeff(sigma, morphth)
  let (params, ctx) = exec_tactic(
    env,
    sigma,
    9,
    field_ltac("field_lemmas"),
    @list.List([sth, ext, inv_m, fth, pspec, sspec, dspec, rk]),
  )
  let lemma1 = ring_param(params, 3)
  let lemma2 = ring_param(params, 4)
  let lemma3 = ring_param(params, 5)
  let lemma4 = ring_param(params, 6)
  let cond_lemma = match inj {
    Some(thm) => {
      // [mkApp (params.(8), [|EConstr.to_constr sigma thm|])]: the
      // argument array first
      let thm = @engine.to_constr(sigma, thm)
      @kernel.mk_app(ring_param(params, 8), [thm])
    }
    None => ring_param(params, 7)
  }
  let lemma1 = decl_constant_suffix(name, "_field_lemma1", ctx, lemma1)
  let lemma2 = decl_constant_suffix(name, "_field_lemma2", ctx, lemma2)
  let lemma3 = decl_constant_suffix(name, "_field_lemma3", ctx, lemma3)
  let lemma4 = decl_constant_suffix(name, "_field_lemma4", ctx, lemma4)
  let cond_lemma = decl_constant_suffix(name, "_lemma5", ctx, cond_lemma)
  let cst_tac = interp_cst_tac(cst_tac)
  let pretac = match pre {
    Some(t) => @ltac.glob_tactic(t)
    _ => @lib.CAst::make(TacId(@list.List([])))
  }
  let posttac = match post {
    Some(t) => @ltac.glob_tactic(t)
    _ => @lib.CAst::make(TacId(@list.List([])))
  }
  let r = @engine.to_constr(sigma, r)
  let req = @engine.to_constr(sigma, req)
  @library.Lib::add_leaf(
    ftheory_to_obj({
      field_name: name,
      field_carrier: r,
      field_req: req,
      field_cst_tac: cst_tac,
      field_pow_tac: pow_tac,
      field_ok: lemma1,
      field_simpl_eq_ok: lemma2,
      field_simpl_ok: lemma3,
      field_simpl_eq_in_ok: lemma4,
      field_cond: cond_lemma,
      field_pre_tac: pretac,
      field_post_tac: posttac,
    }),
  )
}

///|
/// The modifiers of [Add Field] once processed ([process_field_mods]'s
/// result, [(env, sigma, k, set, inj, cst_tac, pre, post, power, sign,
/// div)] without [env] and [sigma]).
priv struct FieldMods {
  kind : CoeffSpec[@kernel.Constr]
  set : (@kernel.Constr, @kernel.Constr)?
  inj : @kernel.Constr?
  cst_tac : CstTacSpec?
  pre : @ltac.RawTacticExpr?
  post : @ltac.RawTacticExpr?
  power : (CstTacSpec, @interp.ConstrExpr)?
  sign : @interp.ConstrExpr?
  div : @interp.ConstrExpr?
}

///|
/// [process_field_mods env sigma l]
fn process_field_mods(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  l : @list.List[FieldMod[@interp.ConstrExpr]],
) -> (@kernel.Env, @engine.EvarMap, FieldMods) raise {
  let kind = Ref(None)
  let set = Ref(None)
  let cst_tac = Ref(None)
  let pre = Ref(None)
  let post = Ref(None)
  let inj = Ref(None)
  let sign = Ref(None)
  let power = Ref(None)
  let div = Ref(None)
  let evd = Ref(sigma)
  for m in l {
    match m {
      Ring_mod(Ring_kind(k)) => {
        let (sigma, cs) = ic_coeff_spec(env, evd.val, k)
        evd.val = sigma
        set_once("field kind", kind, cs)
      }
      Ring_mod(Const_tac(t)) =>
        set_once("tactic recognizing constants", cst_tac, t)
      Ring_mod(Pre_tac(t)) => set_once("preprocess tactic", pre, t)
      Ring_mod(Post_tac(t)) => set_once("postprocess tactic", post, t)
      Ring_mod(Setoid(sth, ext)) => {
        let (sigma, sth) = ic(env, evd.val, sth)
        let (sigma, ext) = ic(env, sigma, ext)
        evd.val = sigma
        set_once("setoid", set, (sth, ext))
      }
      Ring_mod(Pow_spec(t, spec)) => set_once("power", power, (t, spec))
      Ring_mod(Sign_spec(t)) => set_once("sign", sign, t)
      Ring_mod(Div_spec(t)) => set_once("div", div, t)
      Inject(i) => {
        let (sigma, i) = ic(env, evd.val, i)
        evd.val = sigma
        set_once("infinite property", inj, i)
      }
    }
  }
  let k = match kind.val {
    Some(k) => k
    None => Abstract
  }
  (
    env,
    evd.val,
    {
      kind: k,
      set: set.val,
      inj: inj.val,
      cst_tac: cst_tac.val,
      pre: pre.val,
      post: post.val,
      power: power.val,
      sign: sign.val,
      div: div.val,
    },
  )
}

///|
/// [add_field_theory id t mods]
pub fn add_field_theory(
  id : String,
  t : @interp.ConstrExpr,
  mods : @list.List[FieldMod[@interp.ConstrExpr]],
) -> Unit raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let (env, sigma, m) = process_field_mods(env, sigma, mods)
  add_field_theory0(
    env,
    sigma,
    id,
    t,
    m.set,
    m.kind,
    m.cst_tac,
    m.inj,
    m.pre,
    m.post,
    m.power,
    m.sign,
    m.div,
  )
}

///|
/// [ltac_field_structure e]
fn ltac_field_structure(e : FieldInfo) -> @list.List[@pretyping.Val] {
  let req = carg(e.field_req)
  let cst_tac = tacarg(e.field_cst_tac)
  let pow_tac = tacarg(e.field_pow_tac)
  let field_ok = carg(e.field_ok)
  let field_simpl_ok = carg(e.field_simpl_ok)
  let field_simpl_eq_ok = carg(e.field_simpl_eq_ok)
  let field_simpl_eq_in_ok = carg(e.field_simpl_eq_in_ok)
  let cond_ok = carg(e.field_cond)
  let pretac = tacarg(
    @lib.CAst::make(TacFun((@list.List([Anonymous]), e.field_pre_tac))),
  )
  let posttac = tacarg(
    @lib.CAst::make(TacFun((@list.List([Anonymous]), e.field_post_tac))),
  )
  @list.List([
    req, cst_tac, pow_tac, field_ok, field_simpl_ok, field_simpl_eq_ok, field_simpl_eq_in_ok,
    cond_ok, pretac, posttac,
  ])
}

///|
/// [field_lookup f lH rl t]
pub fn field_lookup(
  f : @ltac.TacValue,
  lH : @list.List[@kernel.Constr],
  rl : @list.List[@kernel.Constr],
  t : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let env = gl.env()
    let rl = make_args_list(sigma, rl, t)
    let e = find_field_structure(env, sigma, rl)
    let (sigma, c) = make_term_list(
      env,
      sigma,
      @engine.of_constr(e.field_carrier),
      rl,
    )
    let rl = @ltac.Value::of_constr(c)
    let (sigma, l) = make_hyp_list(env, sigma, lH)
    let lH = @ltac.Value::of_constr(l)
    let field = ltac_field_structure(e)
    @engine.tcl_then(
      @engine.PvUnsafe::tcl_evars(sigma),
      @ltac.Value::apply(f, field.concat(@list.List([lH, rl]))),
    )
  })
}
