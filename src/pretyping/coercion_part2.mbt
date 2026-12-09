// Port of pretyping/coercion.ml (second part): coercion traces, delayed
// application bodies, hooks and the [inh_*] entry points.
//
// Deviations (see also coercion.mbt):
// * [coercion_trace] is the abstract enum [CoercionTrace] (inline records
//   become labelled constructor arguments); [delayed_app_body] is the
//   abstract struct [DelayedAppBody].
// * [type expected = Type of types | Sort | Product] is [CoercionExpected]
//   with constructors [ExpectedType] / [ExpectedSort] / [ExpectedProduct]
//   ([Type] and [Sort] are kernel constructors).
// * [type hook] is [CoercionHook]; MoonBit function types have no labels,
//   so the labelled arguments [~flags ~inferred ~expected] are positional
//   (in that order). [register_hook] / [activate_hook] / [deactivate_hook]
//   are [coercion_register_hook] / [coercion_activate_hook] /
//   [coercion_deactivate_hook]; the private [all_hooks] / [active_hooks] /
//   [apply_hooks] are [coe_all_hooks] / [coe_active_hooks] /
//   [coe_apply_hooks] (names also used by evarconv.ml).
// * [activate_hook] on an unregistered hook ([assert]) and [apply_hooks]
//   finding an active hook that is not registered ([Not_found] from
//   [CString.Map.get], impossible) are [abort]s.
// * The local [default_flags_of env] (which ignores [env]) is
//   [coe_default_flags ()]; the local [type_judgment] is
//   [coe_type_judgment] (a public [type_judgment] exists in typing.mbt).
// * [unify_product] returns the private enum [CoeUnifyProduct] instead of
//   [Inl]/[Inr].
// * [lookup_reversible_path_to_common_point] returns [None] instead of
//   raising [Not_found]. Its [List.sort] with a non-total order is an exact
//   port of OCaml's [List.stable_sort] ([coe_ocaml_stable_sort]) so that the
//   resulting order is the same.
// * The shadowed inner [inh_conv_coerce_to_gen] is
//   [inh_conv_coerce_to_gen_aux]. The outer one attaches [loc] to an
//   escaping error that has no location ([@lib.Loc::add_loc]).

///|
/// [coercion_trace]
enum CoercionTrace {
  IdCoe
  PrimProjCoe(
    proj~ : @kernel.ProjRepr,
    relevance~ : @kernel.Relevance,
    args~ : @list.List[@kernel.Constr],
    previous~ : CoercionTrace
  )
  Coe(
    head~ : @kernel.Constr,
    args~ : @list.List[@kernel.Constr],
    previous~ : CoercionTrace
  )
  ProdCoe(
    na~ : @kernel.BinderAnnot,
    ty~ : @kernel.Constr,
    dom~ : CoercionTrace,
    body~ : CoercionTrace
  )
  ReplaceCoe(@kernel.Constr)
}

///|
/// [empty_coercion_trace]
pub let empty_coercion_trace : CoercionTrace = IdCoe

///|
/// [reapply_coercions sigma trace c]: similar to iterated
/// [apply_coercion_args].
pub fn reapply_coercions(
  sigma : @engine.EvarMap,
  trace : CoercionTrace,
  c : @kernel.Constr,
) -> @kernel.Constr {
  match trace {
    IdCoe => c
    ReplaceCoe(c) => c
    PrimProjCoe(proj~, relevance~, args~, previous~) => {
      let c = reapply_coercions(sigma, previous, c)
      let args = args.concat(@list.List([c]))
      let (head, args) = match args {
        Empty => abort("Coercion.reapply_coercions: assert false")
        More(hd, tail=tl) => (hd, tl)
      }
      @engine.applist(
        @engine.mk_proj({ repr: proj, unfolded: false }, relevance, head),
        args,
      )
    }
    Coe(head~, args~, previous~) => {
      let c = reapply_coercions(sigma, previous, c)
      let args = args.concat(@list.List([c]))
      @engine.applist(head, args)
    }
    ProdCoe(na~, ty~, dom~, body~) => {
      let x = reapply_coercions(sigma, dom, @engine.mk_rel(1))
      let c = beta_applist(sigma, (@engine.Vars::lift(1, c), @list.List([x])))
      let c = reapply_coercions(sigma, body, c)
      @engine.mk_lambda(na, ty, c)
    }
  }
}

///|
/// [instance_of_global_constr sigma c]
fn instance_of_global_constr(
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Instance {
  match @engine.kind(sigma, c) {
    Const(_, u) | Ind(_, u) | Construct(_, u) => u
    _ => @kernel.empty_instance
  }
}

///|
/// [apply_coercion env sigma p h hty]: apply the coercion path [p] to [h]
/// of type [hty]; raises [NoCoercion] if not applicable.
fn apply_coercion(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  p : InheritancePath,
  h : @kernel.Constr,
  hty : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr, @kernel.Constr, CoercionTrace) raise {
  let mut j = h
  let mut jty = hty
  let mut trace = IdCoe
  let mut sigma = sigma
  for i in p {
    let isid = i.coe_is_identity
    let isproj = i.coe_is_projection
    let (sigma1, c) = sigma.fresh_global(env, i.coe_value)
    let u = instance_of_global_constr(sigma1, c)
    let isproj = isproj.map(p => (p, relevance_of_projection_repr(env, p, u)))
    let typ = coercion_type(env, sigma1, (i, u))
    let (sigma2, j2, args, jty2) = apply_coercion_args(
      env,
      sigma1,
      isproj,
      c,
      typ,
      j,
      jty,
      i.coe_param,
    )
    trace = if isid {
      trace
    } else {
      match isproj {
        None => Coe(head=c, args~, previous=trace)
        Some((proj, relevance)) => {
          let args = coe_skipn(proj.npars, args)
          PrimProjCoe(proj~, args~, relevance~, previous=trace)
        }
      }
    }
    j = if isid { j } else { j2 }
    jty = jty2
    sigma = sigma2
  }
  (sigma, j, jty, trace)
}

///|
/// [remove_subset env sigma t] applies program mode transformations to
/// [t], recursively transforming [{x : A | P}] into [A].
pub fn remove_subset(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @kernel.Constr raise {
  let mut v = t
  while true {
    let v2 = hnf(env, sigma, v)
    match disc_subset(env, sigma, v2) {
      Some((u, _)) => v = u
      None => return v
    }
  }
  v
}

///|
/// [mu env sigma t]
fn mu(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> (@engine.EvarMap, (CoeFun?, @kernel.Constr, CoercionTrace)) raise {
  let v2 = hnf(env, sigma, t)
  match disc_subset(env, sigma, v2) {
    Some((u, p)) => {
      let (sigma, (f, ct, trace)) = mu(env, sigma, u)
      let p = hnf_nodelta(env, sigma, p)
      let p1 = sig_proj1()
      let (sigma, p1) = sigma.fresh_global(env, p1)
      (
        sigma,
        (
          Some((sigma, x) => app_opt(
            env,
            sigma,
            f,
            @engine.mk_app_e(p1, [u, p, x]),
          )),
          ct,
          Coe(head=p1, args=@list.List([u, p]), previous=trace),
        ),
      )
    }
    None => (sigma, (None, t, IdCoe))
  }
}

///|
/// Result of [unify_product] ([Inl] / [Inr]).
priv enum CoeUnifyProduct {
  ProductUnified(@engine.EvarMap)
  NotAProduct(@kernel.Constr)
}

///|
/// [unify_product env sigma typ]
fn unify_product(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  typ : @kernel.Constr,
) -> CoeUnifyProduct raise {
  let t = whd_all(env, sigma, typ)
  match @engine.kind(sigma, t) {
    Prod(_) => ProductUnified(sigma)
    Evar(ev, args) => {
      let (sigma, _) = define_evar_as_product(env, sigma, (ev, args))
      ProductUnified(sigma)
    }
    _ => {
      let (sigma, (domain_hole, s)) = @engine.new_type_evar(
        env,
        sigma,
        @engine.univ_flexible,
      )
      let r = @engine.ESorts::relevance_of_sort(s)
      let na : @kernel.BinderAnnot = { name: Anonymous, relevance: r }
      let env2 = env.push_rel(LocalAssum(na, domain_hole))
      let (sigma, (codomain_hole, _)) = @engine.new_type_evar(
        env2,
        sigma,
        @engine.univ_flexible,
      )
      let prod = @engine.mk_prod(na, domain_hole, codomain_hole)
      // NB: unification needs the un-reduced type to do heuristics like
      // canonical structures
      try unify(env, sigma, CUMUL, typ, prod) catch {
        e =>
          match @lib.Loc::strip(e) {
            // return the reduced type to avoid double reducing
            PretypeError(_) => NotAProduct(t)
            _ => raise e
          }
      } noraise {
        sigma => ProductUnified(sigma)
      }
    }
  }
}

///|
/// [delayed_app_body]. Invariant: if [proj] is [Some] then
/// [args_len < npars] (and always
/// [args_len = length rev_args + length args in head]).
struct DelayedAppBody {
  mut head : @kernel.Constr
  mut rev_args : @list.List[@kernel.Constr]
  args_len : Int
  proj : (@kernel.ProjRepr, @kernel.Relevance)?
}

///|
/// [force_app_body body]
pub fn force_app_body(body : DelayedAppBody) -> @kernel.Constr {
  let head = @engine.mk_app_e(body.head, body.rev_args.rev().to_array())
  body.head = head
  body.rev_args = @list.List([])
  head
}

///|
/// [push_arg body arg]
pub fn push_arg(body : DelayedAppBody, arg : @kernel.Constr) -> DelayedAppBody {
  let { head, rev_args, args_len, proj } = body
  match proj {
    None =>
      {
        head,
        rev_args: rev_args.prepend(arg),
        args_len: args_len + 1,
        proj: None,
      }
    Some((p, r)) => {
      let npars = p.npars
      if args_len == npars {
        {
          head: @engine.mk_proj({ repr: p, unfolded: false }, r, arg),
          rev_args: @list.List([]),
          args_len: 0,
          proj: None,
        }
      } else {
        {
          head,
          rev_args: rev_args.prepend(arg),
          args_len: args_len + 1,
          proj,
        }
      }
    }
  }
}

///|
/// [start_app_body sigma head]
pub fn start_app_body(
  sigma : @engine.EvarMap,
  head : @kernel.Constr,
) -> DelayedAppBody {
  let proj = match @engine.kind(sigma, head) {
    Const(p, u) => PrimitiveProjections::find_opt_with_relevance((p, u))
    _ => None
  }
  { head, rev_args: @list.List([]), args_len: 0, proj }
}

///|
/// [reapply_coercions_body sigma trace body]
pub fn reapply_coercions_body(
  sigma : @engine.EvarMap,
  trace : CoercionTrace,
  body : DelayedAppBody,
) -> DelayedAppBody {
  match trace {
    IdCoe => body
    _ => {
      let body = force_app_body(body)
      let body = reapply_coercions(sigma, trace, body)
      start_app_body(sigma, body)
    }
  }
}

///|
/// [expected]
pub(all) enum CoercionExpected {
  ExpectedType(@kernel.Constr)
  ExpectedSort
  ExpectedProduct
}

///|
/// [hook]: [env sigma flags body inferred expected] (the OCaml labelled
/// arguments [~flags ~inferred ~expected] are positional).
pub type CoercionHook = (
  @kernel.Env,
  @engine.EvarMap,
  UnifyFlags,
  @kernel.Constr,
  @kernel.Constr,
  CoercionExpected,
) -> (@engine.EvarMap, @kernel.Constr, @kernel.Constr)? raise

///|
/// [all_hooks]
let coe_all_hooks : Ref[@sorted_map.SortedMap[String, CoercionHook]] = Ref(
  @sorted_map.SortedMap::empty(),
)

///|
/// [register_hook ~name ?override h]: a plugin can override the coercion
/// mechanism by registering a hook here. Hooks are only triggered when no
/// direct or reversible coercion applies. Newly registered hooks are not
/// active by default. The same hook cannot be registered twice, except if
/// [override] is [true]. This addition is not persistent.
pub fn coercion_register_hook(
  name~ : String,
  override_? : Bool = false,
  h : CoercionHook,
) -> Unit raise @lib.Anomaly {
  if !override_ && coe_all_hooks.val.contains(name) {
    @lib.anomaly(
      label="Coercion.register_hook",
      @lib.str("Hook already registered: \"") +
      @lib.str(name) +
      @lib.str("\"."),
    )
  }
  coe_all_hooks.val = coe_all_hooks.val.insert(name, h)
}

///|
/// [active_hooks]
let coe_active_hooks : Ref[@list.List[String]] = @library.Summary::ref_(
  name="coercion_hooks",
  @list.List([]),
)

///|
/// [deactivate_hook ~name]: does nothing if the hook wasn't
/// registered/active.
pub fn coercion_deactivate_hook(name~ : String) -> Unit {
  coe_active_hooks.val = coe_active_hooks.val.filter(s => s != name)
}

///|
/// [activate_hook ~name]: activate a previously registered hook. Most
/// recently activated hooks are tried first.
pub fn coercion_activate_hook(name~ : String) -> Unit {
  if !coe_all_hooks.val.contains(name) {
    abort("Coercion.activate_hook: assertion failed")
  }
  coercion_deactivate_hook(name~)
  coe_active_hooks.val = coe_active_hooks.val.prepend(name)
}

///|
/// [apply_hooks env sigma ~flags body ~inferred ~expected]
fn coe_apply_hooks(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  flags : UnifyFlags,
  body : @kernel.Constr,
  inferred : @kernel.Constr,
  expected : CoercionExpected,
) -> (@engine.EvarMap, @kernel.Constr, @kernel.Constr)? raise {
  for name in coe_active_hooks.val {
    let h = match coe_all_hooks.val.get(name) {
      Some(h) => h
      None => abort("Coercion.apply_hooks: Not_found")
    }
    match h(env, sigma, flags, body, inferred, expected) {
      Some(r) => return Some(r)
      None => ()
    }
  }
  None
}

///|
/// [default_flags_of env] (local to coercion.ml; [env] is ignored).
fn coe_default_flags() -> UnifyFlags {
  default_flags_of(@kernel.transparent_state_full)
}

///|
/// [inh_app_fun_core ~program_mode ?use_coercions env sigma body typ]: try
/// to coerce to a funclass; raises [NoCoercion] if not possible.
fn inh_app_fun_core(
  program_mode~ : Bool,
  use_coercions? : Bool = true,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  body : DelayedAppBody,
  typ : @kernel.Constr,
) -> (@engine.EvarMap, DelayedAppBody, @kernel.Constr, CoercionTrace) raise {
  match unify_product(env, sigma, typ) {
    ProductUnified(sigma) => (sigma, body, typ, IdCoe)
    NotAProduct(t) =>
      try {
        if !use_coercions {
          raise NoCoercion
        }
        guard lookup_path_to_fun_from(env, sigma, typ) is Some(p) else {
          raise CoercionNotFound
        }
        let body = force_app_body(body)
        let (sigma, body, typ, trace) = apply_coercion(env, sigma, p, body, typ)
        (sigma, start_app_body(sigma, body), typ, trace)
      } catch {
        CoercionNotFound | NoCoercion =>
          if program_mode {
            try {
              let (sigma, (coercef, t, trace)) = mu(env, sigma, t)
              let j = @kernel.make_judge(force_app_body(body), typ)
              let (sigma, uj_val) = app_opt(env, sigma, coercef, j.uj_val)
              (sigma, start_app_body(sigma, uj_val), t, trace)
            } catch {
              NoSubtacCoercion | NoCoercion => (sigma, body, typ, IdCoe)
              e => raise e
            }
          } else {
            raise NoCoercion
          }
        e => raise e
      }
  }
}

///|
/// [inh_app_fun ~program_mode ~resolve_tc ?use_coercions env sigma ?flags
/// body typ] coerces [body] to a function; i.e. it inserts a coercion into
/// [body], if needed, in such a way it gets as type a product; it returns
/// [body] if no coercion is applicable. [resolve_tc=false] disables
/// resolving type classes (as the last resort before failing).
pub fn inh_app_fun(
  program_mode~ : Bool,
  resolve_tc~ : Bool,
  use_coercions? : Bool = true,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  flags? : UnifyFlags = coe_default_flags(),
  body : DelayedAppBody,
  typ : @kernel.Constr,
) -> (@engine.EvarMap, DelayedAppBody, @kernel.Constr, CoercionTrace) raise {
  try {
    inh_app_fun_core(program_mode~, use_coercions~, env, sigma, body, typ) catch {
      NoCoercion if resolve_tc && get_use_typeclasses_for_conversion() =>
        inh_app_fun_core(
          program_mode~,
          use_coercions~,
          env,
          saturate_evd(env, sigma),
          body,
          typ,
        )
      e => raise e
    }
  } catch {
    NoCoercion =>
      match
        coe_apply_hooks(
          env,
          sigma,
          flags,
          force_app_body(body),
          typ,
          ExpectedProduct,
        ) {
        Some((sigma, r, typ)) =>
          (sigma, start_app_body(sigma, r), typ, ReplaceCoe(r))
        None => (sigma, body, typ, IdCoe)
      }
    e => raise e
  }
}

///|
/// [type_judgment env sigma j] (local to coercion.ml)
fn coe_type_judgment(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  j : @kernel.Judgment,
) -> @kernel.TypeJudgment raise {
  match @engine.kind(sigma, whd_all(env, sigma, j.uj_type)) {
    Sort(s) => { utj_val: j.uj_val, utj_type: s }
    _ => error_not_a_type(env, sigma, j)
  }
}

///|
/// [inh_tosort_force ?loc env sigma ?flags j]
fn inh_tosort_force(
  loc? : @lib.Loc,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  flags? : UnifyFlags = coe_default_flags(),
  j : @kernel.Judgment,
) -> (@engine.EvarMap, @kernel.TypeJudgment) raise {
  let { uj_val, uj_type } = j
  try {
    guard lookup_path_to_sort_from(env, sigma, uj_type) is Some(p) else {
      raise CoercionNotFound
    }
    let (sigma, uj_val, uj_type, _trace) = apply_coercion(
      env, sigma, p, uj_val, uj_type,
    )
    let j2 = @kernel.make_judge(uj_val, @engine.whd_evar(sigma, uj_type))
    (sigma, coe_type_judgment(env, sigma, j2))
  } catch {
    CoercionNotFound | NoCoercion =>
      match
        coe_apply_hooks(env, sigma, flags, uj_val, uj_type, ExpectedSort) {
        Some((sigma, r, typ)) => {
          let j2 = @kernel.make_judge(r, @engine.whd_evar(sigma, typ))
          (sigma, coe_type_judgment(env, sigma, j2))
        }
        None => error_not_a_type(loc?, env, sigma, j)
      }
    e => raise e
  }
}

///|
/// [inh_coerce_to_sort ?loc ?use_coercions env sigma j] coerces [j] to a
/// type; i.e. it inserts a coercion into [j], if needed, in such a way it
/// gets as type a sort; it fails if no coercion is applicable.
pub fn inh_coerce_to_sort(
  loc? : @lib.Loc,
  use_coercions? : Bool = true,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  j : @kernel.Judgment,
) -> (@engine.EvarMap, @kernel.TypeJudgment) raise {
  let typ = whd_all(env, sigma, j.uj_type)
  match @engine.kind(sigma, typ) {
    Sort(s) => (sigma, { utj_val: j.uj_val, utj_type: s })
    Evar(ev, args) => {
      let (sigma, s) = define_evar_as_sort(env, sigma, (ev, args))
      (sigma, { utj_val: j.uj_val, utj_type: s })
    }
    _ =>
      if use_coercions {
        inh_tosort_force(loc?, env, sigma, j)
      } else {
        error_not_a_type(loc?, env, sigma, j)
      }
  }
}

///|
/// [inh_coerce_to_base ?loc ~program_mode env sigma j] coerces [j] to its
/// base type; i.e. it inserts a coercion into [j], if needed, in such a way
/// it gets as type its base type (the notion depends on the coercion
/// system).
pub fn inh_coerce_to_base(
  loc? : @lib.Loc,
  program_mode~ : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  j : @kernel.Judgment,
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  ignore(loc)
  if program_mode {
    let (sigma, (ct, typ2, _trace)) = mu(env, sigma, j.uj_type)
    let (sigma, uj_val) = app_coercion(env, sigma, ct, j.uj_val)
    let res = @kernel.make_judge(uj_val, typ2)
    (sigma, res)
  } else {
    (sigma, j)
  }
}

///|
/// [class_has_args c]
fn class_has_args(c : ClTyp) -> Bool {
  match c {
    CL_FUN | CL_SORT => false
    _ => true
  }
}

///|
/// [lookup_path_between_class_reflexive (c1, c2)]: [None] stands for
/// [Not_found].
fn lookup_path_between_class_reflexive(
  c1 : ClTyp,
  c2 : ClTyp,
) -> InheritancePath? {
  if c1 == c2 {
    Some(@list.List([]))
  } else {
    lookup_path_between_class((c1, c2))
  }
}

///|
/// OCaml's [List.stable_sort cmp l], ported verbatim so that a non-total
/// [cmp] yields the same order.
fn coe_ocaml_stable_sort(
  cmp : (ClTyp, ClTyp) -> Int,
  l : @list.List[ClTyp],
) -> @list.List[ClTyp] {
  fn rev_append(
    l1 : @list.List[ClTyp],
    l2 : @list.List[ClTyp],
  ) -> @list.List[ClTyp] {
    let mut acc = l2
    for x in l1 {
      acc = acc.prepend(x)
    }
    acc
  }

  fn rev_merge(
    l1 : @list.List[ClTyp],
    l2 : @list.List[ClTyp],
    accu : @list.List[ClTyp],
  ) -> @list.List[ClTyp] {
    match (l1, l2) {
      (Empty, l2) => rev_append(l2, accu)
      (l1, Empty) => rev_append(l1, accu)
      (More(h1, tail=t1), More(h2, tail=t2)) =>
        if cmp(h1, h2) <= 0 {
          rev_merge(t1, l2, accu.prepend(h1))
        } else {
          rev_merge(l1, t2, accu.prepend(h2))
        }
    }
  }

  fn rev_merge_rev(
    l1 : @list.List[ClTyp],
    l2 : @list.List[ClTyp],
    accu : @list.List[ClTyp],
  ) -> @list.List[ClTyp] {
    match (l1, l2) {
      (Empty, l2) => rev_append(l2, accu)
      (l1, Empty) => rev_append(l1, accu)
      (More(h1, tail=t1), More(h2, tail=t2)) =>
        if cmp(h1, h2) > 0 {
          rev_merge_rev(t1, l2, accu.prepend(h1))
        } else {
          rev_merge_rev(l1, t2, accu.prepend(h2))
        }
    }
  }

  // [sort] and [rev_sort] are mutually recursive in OCaml; [rev] selects
  // [rev_sort] (the comparisons are flipped and the merge is [rev_merge]).
  fn sort(
    rev : Bool,
    n : Int,
    l : @list.List[ClTyp],
  ) -> (@list.List[ClTyp], @list.List[ClTyp]) {
    let le = (a : ClTyp, b : ClTyp) => if rev {
      cmp(a, b) > 0
    } else {
      cmp(a, b) <= 0
    }
    match (n, l) {
      (2, More(x1, tail=More(x2, tail=tl))) => {
        let s = if le(x1, x2) {
          @list.List([x1, x2])
        } else {
          @list.List([x2, x1])
        }
        (s, tl)
      }
      (3, More(x1, tail=More(x2, tail=More(x3, tail=tl)))) => {
        let s = if le(x1, x2) {
          if le(x2, x3) {
            @list.List([x1, x2, x3])
          } else if le(x1, x3) {
            @list.List([x1, x3, x2])
          } else {
            @list.List([x3, x1, x2])
          }
        } else if le(x1, x3) {
          @list.List([x2, x1, x3])
        } else if le(x2, x3) {
          @list.List([x2, x3, x1])
        } else {
          @list.List([x3, x2, x1])
        }
        (s, tl)
      }
      (n, l) => {
        let n1 = n >> 1
        let n2 = n - n1
        let (s1, l2) = sort(!rev, n1, l)
        let (s2, tl) = sort(!rev, n2, l2)
        if rev {
          (rev_merge(s1, s2, @list.List([])), tl)
        } else {
          (rev_merge_rev(s1, s2, @list.List([])), tl)
        }
      }
    }
  }

  let len = l.length()
  if len < 2 {
    l
  } else {
    sort(false, len, l).0
  }
}

///|
/// [lookup_reversible_path_to_common_point env sigma ~src_expected
/// ~src_inferred]: we find a path to a common class such that the path from
/// [src_expected] is reversible (the casted term is unknown but inferrable
/// via unification, eg CS inference). [None] stands for [Not_found].
fn lookup_reversible_path_to_common_point(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  src_expected~ : @kernel.Constr,
  src_inferred~ : @kernel.Constr,
) -> (Bool, Bool, InheritancePath, InheritancePath)? raise {
  guard class_of(env, sigma, src_expected) is Some((_, c_expected)) else {
    return None
  }
  guard class_of(env, sigma, src_inferred) is Some((_, c_inferred)) else {
    return None
  }
  let reachable_from_expected = reachable_from(c_expected)
  let reachable_from_inferred = reachable_from(c_inferred)
  let r = @list.List(
    reachable_from_expected.intersection(reachable_from_inferred).to_array(),
  )
  // XXX this order relation is not total ...
  let r = coe_ocaml_stable_sort(
    (c1, c2) => if reachable_from(c2).contains(c1) { 1 } else { -1 },
    r,
  )
  let r = if reachable_from_expected.contains(c_inferred) {
    r.prepend(c_inferred)
  } else {
    r
  }
  // This is unneeded since there is a dedicated case in inh_coerce_to_fail:
  //   let r = (if ClTypSet.mem c_expected reachable_from_inferred then
  //   [c_expected] else []) @ r in
  for c in r {
    guard lookup_path_between_class_reflexive(c_expected, c) is Some(reversible) else {
      return None
    }
    if path_is_reversible(reversible) {
      guard lookup_path_between_class_reflexive(c_inferred, c) is Some(direct) else {
        return None
      }
      return Some(
        (
          class_has_args(c_expected),
          class_has_args(c_inferred),
          reversible,
          direct,
        ),
      )
    }
  }
  None
}

///|
/// [add_reverse_coercion env sigma v'_ty v_ty v' v]
fn add_reverse_coercion(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  v2_ty : @kernel.Constr,
  v_ty : @kernel.Constr,
  v2 : @kernel.Constr,
  v : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  match @library.lib_ref_opt("core.coercion.reverse_coercion") {
    None => (sigma, v2)
    Some(reverse_coercion) => {
      let (sigma, v2_ty) = refresh_universes(
        onlyalg=true,
        status=@engine.univ_flexible,
        Some(false),
        env,
        sigma,
        v2_ty,
      )
      let (sigma, v_ty) = refresh_universes(
        onlyalg=true,
        status=@engine.univ_flexible,
        Some(false),
        env,
        sigma,
        v_ty,
      )
      let (sigma, reverse_coercion) = sigma.fresh_global(env, reverse_coercion)
      checked_appvect(env, sigma, reverse_coercion, [v2_ty, v_ty, v2, v])
    }
  }
}

///|
/// [inh_coerce_to_fail ?use_coercions flags env sigma rigidonly v v_ty
/// target_type]
fn inh_coerce_to_fail(
  use_coercions? : Bool = true,
  flags : UnifyFlags,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  rigidonly : Bool,
  v : @kernel.Constr,
  v_ty : @kernel.Constr,
  target_type : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr, CoercionTrace) raise {
  if !use_coercions ||
    (
      rigidonly &&
      !(is_rigid(env, sigma, target_type) && is_rigid(env, sigma, v_ty))
    ) {
    raise NoCoercion
  }
  try {
    let (sigma, v2, v2_ty, trace) = match
      lookup_path_between(env, sigma, src=v_ty, tgt=target_type) {
      // 1 path c of direct coercions
      Some(c) => apply_coercion(env, sigma, c, v, v_ty)
      None => {
        // 2 paths: one of direct coercions, one of reversible coercions
        guard lookup_reversible_path_to_common_point(
            env,
            sigma,
            src_expected=target_type,
            src_inferred=v_ty,
          )
          is Some((target_type_has_args, v_ty_has_args, reversible, direct)) else {
          raise CoercionNotFound
        }
        if !(v_ty_has_args || target_type_has_args) {
          raise CoercionNotFound
        }
        let typeclass_candidate = is_maybe_class_type(env, sigma, target_type)
        let (sigma, x) = @engine.new_evar(
          typeclass_candidate~,
          env,
          sigma,
          target_type,
        )
        let (sigma, rev_x, _, _) = apply_coercion(
          env, sigma, reversible, x, target_type,
        )
        let (sigma, direct_v, _, _) = apply_coercion(
          env, sigma, direct, v, v_ty,
        )
        let sigma = unify_leq_delay(flags~, env, sigma, direct_v, rev_x)
        if has_undefined_head_evar(sigma, x) {
          raise CoercionNotFound
        }
        let (sigma, rev_x) = add_reverse_coercion(
          env, sigma, target_type, v_ty, x, v,
        )
        (sigma, rev_x, target_type, ReplaceCoe(rev_x))
      }
    }
    (unify_leq_delay(flags~, env, sigma, v2_ty, target_type), v2, trace)
  } catch {
    e => {
      let handled = match @lib.Loc::strip(e) {
        UnableToUnify(_) | CoercionNotFound => true
        _ => false
      }
      if !handled {
        raise e
      }
      // 3 if none of the above works, try hook
      match
        coe_apply_hooks(
          env,
          sigma,
          flags,
          v,
          v_ty,
          ExpectedType(target_type),
        ) {
        Some((sigma, r, _)) => (sigma, r, ReplaceCoe(r))
        None => raise NoCoercion
      }
    }
  }
}

///|
/// [inh_conv_coerce_to_fail ?loc ?use_coercions env sigma ?flags rigidonly
/// v t c1]
fn inh_conv_coerce_to_fail(
  loc? : @lib.Loc,
  use_coercions? : Bool = true,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  flags? : UnifyFlags = coe_default_flags(),
  rigidonly : Bool,
  v : @kernel.Constr,
  t : @kernel.Constr,
  c1 : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr, CoercionTrace) raise {
  try unify_leq_delay(flags~, env, sigma, t, c1) catch {
    e =>
      match @lib.Loc::strip(e) {
        UnableToUnify(best_failed_sigma, err) =>
          inh_coerce_to_fail(
            use_coercions~,
            flags,
            env,
            sigma,
            rigidonly,
            v,
            t,
            c1,
          ) catch {
            NoCoercion =>
              match
                (
                  @engine.kind(sigma, whd_all(env, sigma, t)),
                  @engine.kind(sigma, whd_all(env, sigma, c1)),
                ) {
                (Prod(name, t1, _), Prod(_, u1, u2)) => {
                  // Conversion did not work, we may succeed with a coercion.
                  // We eta-expand (hence possibly modifying the original
                  // term!) and look for a coercion c:u1->t1 s.t.
                  // fun x:u1 => v' (c x)) has type forall (x:u1), u2 (with
                  // v' recursively obtained).
                  // Note: we retype the term because template polymorphism
                  // may have weakened its type.
                  let name : @kernel.BinderAnnot = {
                    ..name,
                    name: match name.name {
                      Anonymous => Name(@engine.default_dependent_ident)
                      na => na
                    },
                  }
                  let env1 = env.push_rel(LocalAssum(name, u1))
                  let (sigma, v1, trace1) = inh_conv_coerce_to_fail(
                    loc?,
                    use_coercions~,
                    env1,
                    sigma,
                    rigidonly,
                    @engine.mk_rel(1),
                    @engine.Vars::lift(1, u1),
                    @engine.Vars::lift(1, t1),
                  )
                  let v2 = beta_applist(sigma, (
                    @engine.Vars::lift(1, v),
                    @list.List([v1]),
                  ))
                  let t2 = get_type_of(env1, sigma, v2)
                  let (sigma, v2_, trace2) = inh_conv_coerce_to_fail(
                    loc?,
                    use_coercions~,
                    env1,
                    sigma,
                    rigidonly,
                    v2,
                    t2,
                    u2,
                  )
                  let trace = ProdCoe(na=name, ty=u1, dom=trace1, body=trace2)
                  (sigma, @engine.mk_lambda(name, u1, v2_), trace)
                }
                _ => raise NoCoercionNoUnifier(best_failed_sigma, err)
              }
            e2 => raise e2
          }
        _ => raise e
      }
  } noraise {
    sigma => (sigma, v, IdCoe)
  }
}

///|
/// [inh_conv_coerce_to_gen] (inner): look for [cj'] obtained from [cj] by
/// inserting coercions, s.t. [cj'.typ = t].
fn inh_conv_coerce_to_gen_aux(
  loc? : @lib.Loc,
  program_mode~ : Bool,
  resolve_tc~ : Bool,
  use_coercions? : Bool = true,
  rigidonly : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  flags? : UnifyFlags = coe_default_flags(),
  cj : @kernel.Judgment,
  t : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Judgment, CoercionTrace?) raise {
  let (sigma, val, otrace) = try {
    let (sigma, val, trace) = inh_conv_coerce_to_fail(
      loc?,
      use_coercions~,
      env,
      sigma,
      flags~,
      rigidonly,
      cj.uj_val,
      cj.uj_type,
      t,
    )
    (sigma, val, Some(trace))
  } catch {
    NoCoercionNoUnifier(best_failed_sigma, e) =>
      try {
        if program_mode {
          let (sigma, val) = coerce_itf(
            loc?,
            env,
            sigma,
            cj.uj_val,
            cj.uj_type,
            t,
          )
          (sigma, val, None)
        } else {
          raise NoSubtacCoercion
        }
      } catch {
        NoSubtacCoercion if !resolve_tc ||
          !get_use_typeclasses_for_conversion() =>
          error_actual_type(loc?, env, best_failed_sigma, cj, t, e)
        NoSubtacCoercion => {
          let sigma2 = saturate_evd(env, sigma)
          try {
            if physical_equal(sigma2, sigma) {
              error_actual_type(loc?, env, best_failed_sigma, cj, t, e)
            } else {
              let sigma = sigma2
              let (sigma, val, trace) = inh_conv_coerce_to_fail(
                loc?,
                use_coercions~,
                env,
                sigma,
                rigidonly,
                cj.uj_val,
                cj.uj_type,
                t,
              )
              (sigma, val, Some(trace))
            }
          } catch {
            NoCoercionNoUnifier(_, _) =>
              error_actual_type(loc?, env, best_failed_sigma, cj, t, e)
            e2 => raise e2
          }
        }
        e2 => raise e2
      }
    e => raise e
  }
  (sigma, @kernel.make_judge(val, t), otrace)
}

///|
/// [inh_conv_coerce_to_gen] (outer): attaches [loc] to an escaping error
/// without location.
fn inh_conv_coerce_to_gen(
  loc? : @lib.Loc,
  program_mode~ : Bool,
  resolve_tc~ : Bool,
  use_coercions? : Bool = true,
  rigidonly : Bool,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  flags? : UnifyFlags,
  cj : @kernel.Judgment,
  t : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Judgment, CoercionTrace?) raise {
  inh_conv_coerce_to_gen_aux(
    loc?,
    program_mode~,
    resolve_tc~,
    use_coercions~,
    rigidonly,
    env,
    sigma,
    flags?,
    cj,
    t,
  ) catch {
    e =>
      match loc {
        None => raise e
        Some(l) =>
          match @lib.Loc::get_loc(e) {
            Some(_) => raise e
            None => raise @lib.Loc::add_loc(e, l)
          }
      }
  }
}

///|
/// [inh_conv_coerce_to ?loc ~program_mode ~resolve_tc ?use_coercions env
/// sigma ?flags j t] coerces [j] to an object of type [t]; i.e. it inserts
/// a coercion into [j], if needed, in such a way [t] and [j.uj_type] are
/// convertible; it fails if no coercion is applicable. [resolve_tc=false]
/// disables resolving type classes (as the last resort before failing).
pub fn inh_conv_coerce_to(
  loc? : @lib.Loc,
  program_mode~ : Bool,
  resolve_tc~ : Bool,
  use_coercions? : Bool = true,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  flags? : UnifyFlags,
  j : @kernel.Judgment,
  t : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Judgment, CoercionTrace?) raise {
  inh_conv_coerce_to_gen(
    loc?,
    program_mode~,
    resolve_tc~,
    use_coercions~,
    false,
    env,
    evd,
    flags?,
    j,
    t,
  )
}

///|
/// [inh_conv_coerce_rigid_to]: as [inh_conv_coerce_to], but coercions are
/// only inserted between rigid types.
pub fn inh_conv_coerce_rigid_to(
  loc? : @lib.Loc,
  program_mode~ : Bool,
  resolve_tc~ : Bool,
  use_coercions? : Bool = true,
  env : @kernel.Env,
  evd : @engine.EvarMap,
  flags? : UnifyFlags,
  j : @kernel.Judgment,
  t : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Judgment, CoercionTrace?) raise {
  inh_conv_coerce_to_gen(
    loc?,
    program_mode~,
    resolve_tc~,
    use_coercions~,
    true,
    env,
    evd,
    flags?,
    j,
    t,
  )
}
