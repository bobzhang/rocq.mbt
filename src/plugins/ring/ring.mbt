// Port of plugins/ring/ring.ml (+ ring.mli): the [ring] / [field] tables
// ([Add Ring], [Add Field], [Print Rings], [Print Fields]), the lookup
// tactics [ring_lookup] / [field_lookup] and the controlled reduction
// [protect_fv]. This file holds the controlled reduction, the
// [closed_term] tactic, the tactic evaluator [exec_tactic], the library
// references, the ring table and [ring_lookup]; ring_part2.mbt holds the
// field part (from [new_field_path] on).
//
// Deviations:
// - Names. Functions keep their OCaml names; the two [subst_th] are
//   [subst_th] (rings) and [subst_field_th] (fields); [error] is
//   [ring_error]; the second [decl_constant] (with a suffix) is
//   [decl_constant_suffix]; the refs [rocq_*] / [afield_theory] / ... are
//   functions of no argument raising [@library.NotFoundRef] (OCaml's
//   [gen_reference]).
// - [protect_maps] (a [String.Map] ref, only looked up) is a builtin [Map];
//   [Cmap] (a [Map.Make(Termops.ConstrData)]) is a sorted map keyed by
//   [RingCarrierKey], whose [Compare] is [Termops.ConstrData.compare], so
//   [Print Rings] / [Print Fields] list the structures in upstream's order.
//   [GlobRef.Set] is a sorted set (only tested for membership).
// - Errors. [Not_found] (from [Cmap.find], [Rewrite.get_*_proof],
//   [Rewrite.Internal.default_morphism]) is [@clib.NotFound], matched
//   through [@lib.Loc::strip]; [Option.get] and [assert false] abort;
//   [List.hd []] raises [Failure("hd")]; [failwith] is [Failure].
// - [QGlobRef.equal env] is [==] (the canonical equality).
// - [closed_term_ast] and [get_res], whose initialisers register ML
//   tactics, are top-level [let]s kept alive in init_order.mbt; the
//   [let _ = add_map ...] blocks and [Redexpr.declare_reduction] are the
//   functions [init_ring_1] ... [init_ring_4] called from init_order.mbt.
// - Evaluation order. OCaml evaluates the operands of [++] and the
//   components of tuples right to left: the messages built from several
//   printers ([print_rings], [ring_equality]'s "Using setoid") compute
//   their printers right to left, and [protect_red] rewrites the body of a
//   product before its domain; [List.fold_right] (the arguments of
//   [exec_tactic], [make_hyp_list], [make_term_list]) processes the list
//   from its end.
// - [Proofview.apply] raises [TacticFailure] located at the error, as in
//   the rest of the port (see PORTING.md, "Exninfo").

///|
/// [error msg]
fn[T] ring_error(msg : String) -> T raise {
  @lib.user_err(@lib.str(msg))
}

// controlled reduction

///|
/// [protect_flag]
priv enum ProtectFlag {
  Eval
  Prot
  Rec
}

///|
/// ['a reduction]
priv enum Reduction[A] {
  Full
  Arg(A)
}

///|
/// [protection]
priv struct Protection {
  with_eq : Bool
  arguments : @list.List[
    (() -> @kernel.GlobRef raise, Reduction[(Int32) -> ProtectFlag]),
  ]
}

///|
/// [rprotection]
priv struct RProtection {
  r_with_eq : Bool
  r_arguments : @list.List[(@kernel.GlobRef, Reduction[(Int32) -> ProtectFlag])]
}

///|
/// [interp_map env sigma l c]
fn interp_map(
  _env : @kernel.Env,
  sigma : @engine.EvarMap,
  l : RProtection,
  c : @kernel.Constr,
) -> Reduction[(Int32) -> ProtectFlag]? {
  let (t, _) = @engine.dest_ref(sigma, c) catch {
    @kernel.DestKO => return None
  }
  // [List.assoc_f (QGlobRef.equal env) t l.r_arguments]
  for p in l.r_arguments {
    if p.0 == t {
      return match p.1 {
        Full => Some(Full)
        Arg(f) => Some(Arg(f))
      }
    }
  }
  None
}

///|
/// [fresh_rel (n, data) c]
fn fresh_rel(
  accu : (Int32, @list.List[@kernel.Constr]),
  c : @kernel.Constr,
) -> ((Int32, @list.List[@kernel.Constr]), @kernel.Constr) {
  let (n, data) = accu
  let n = n + 1
  ((n, data.prepend(c)), @engine.mk_rel(n))
}

///|
/// [mk_clos_but env sigma f_map accu t]
fn mk_clos_but(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  f_map : RProtection,
  accu : (Int32, @list.List[@kernel.Constr]),
  t : @kernel.Constr,
) -> ((Int32, @list.List[@kernel.Constr]), @kernel.Constr) {
  let (f, args) = @engine.decompose_app_e(sigma, t)
  match interp_map(env, sigma, f_map, f) {
    Some(Full) => (accu, t)
    Some(Arg(tag)) =>
      if args.is_empty() {
        (accu, t)
      } else {
        // [Array.fold_left_map_i]
        let mut accu = accu
        let args2 = []
        for i, a in args {
          let (accu2, a2) = tag_arg(env, sigma, f_map, accu, tag(i), a)
          accu = accu2
          args2.push(a2)
        }
        (accu, @engine.mk_app_e(f, args2))
      }
    None => fresh_rel(accu, t)
  }
}

///|
/// [tag_arg env sigma f_map accu tag c]
fn tag_arg(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  f_map : RProtection,
  accu : (Int32, @list.List[@kernel.Constr]),
  tag : ProtectFlag,
  c : @kernel.Constr,
) -> ((Int32, @list.List[@kernel.Constr]), @kernel.Constr) {
  match tag {
    Eval => (accu, c)
    Prot => fresh_rel(accu, c)
    Rec => mk_clos_but(env, sigma, f_map, accu, c)
  }
}

///|
/// [protect_maps]
let protect_maps : Ref[Map[String, Protection]] = Ref(Map([]))

///|
/// [add_map s m]
fn add_map(s : String, m : Protection) -> Unit {
  protect_maps.val.set(s, m)
}

///|
/// [dest_rel sigma t]
fn dest_rel(
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> (@kernel.Constr, @kernel.Constr, @kernel.Constr) raise {
  match @engine.kind(sigma, t) {
    App(f, args) if args.length() >= 2 => {
      let len = args.length()
      let rel = @engine.mk_app_e(f, args[0:len - 2].to_owned())
      if @engine.Vars::closed0(sigma, rel) {
        (rel, args[len - 2], args[len - 1])
      } else {
        ring_error("ring: cannot find relation (not closed)")
      }
    }
    _ => ring_error("ring: cannot find relation")
  }
}

///|
/// [lookup_map map]
fn lookup_map(map : String) -> RProtection raise {
  let map = match protect_maps.val.get(map) {
    Some(map) => map
    None =>
      @lib.user_err(@lib.str("Map ") + @lib.qs(map) + @lib.str("not found."))
  }
  // [List.map (fun (c, map) -> (c (), map)) map.arguments]
  let r_arguments = []
  for p in map.arguments {
    r_arguments.push(((p.0)(), p.1))
  }
  let r_with_eq = map.with_eq
  { r_with_eq, r_arguments: @list.List(r_arguments), }
}

///|
/// [protect_red map env sigma c]
fn protect_red(
  map : String,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  let map = lookup_map(map)
  protect_red_eval(map, env, sigma, 0, c)
}

///|
/// [eval n c] of [protect_red]
fn protect_red_eval(
  map : RProtection,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  n : Int32,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  match @engine.kind(sigma, c) {
    Prod(na, t, u) => {
      // OCaml evaluates the components of the tuple right to left
      let u2 = protect_red_eval(map, env, sigma, n + 1, u)
      let t2 = protect_red_eval(map, env, sigma, n, t)
      @engine.mk_prod(na, t2, u2)
    }
    _ => {
      let rels = @list.List(Array::makei(n, i => @engine.mk_rel(n - i)))
      let norm = (c : @kernel.Constr) => {
        let ((_, subterms), c) = mk_clos_but(env, sigma, map, (n, rels), c)
        let c = @pretyping.clos_norm_flags(@kernel.red_all, env, sigma, c)
        let subst = subterms.rev()
        @engine.Vars::substl(subst.to_array(), c)
      }
      if map.r_with_eq {
        let (rel, a1, a2) = dest_rel(sigma, c)
        let a2 = norm(a2)
        let a1 = norm(a1)
        @engine.mk_app_e(rel, [a1, a2])
      } else {
        norm(c)
      }
    }
  }
}

///|
/// [protect_tac map]
pub fn protect_tac(map : String) -> @engine.Tactic[Unit] {
  @tactics.reduct_option(
    check=false,
    ((env, sigma, c) => protect_red(map, env, sigma, c), DEFAULTcast),
    None,
  )
}

///|
/// [protect_tac_in map id]
pub fn protect_tac_in(map : String, id : String) -> @engine.Tactic[Unit] {
  @tactics.reduct_option(
    check=false,
    ((env, sigma, c) => protect_red(map, env, sigma, c), DEFAULTcast),
    Some((id, InHyp)),
  )
}

// closed terms

///|
/// [closed_under sigma cset t]
fn closed_under(
  sigma : @engine.EvarMap,
  cset : @sorted_set.SortedSet[@kernel.GlobRef],
  t : @kernel.Constr,
) -> Bool {
  let (gr, _) = @engine.dest_ref(sigma, t) catch {
    @kernel.DestKO =>
      return match @engine.kind(sigma, t) {
        Cast(c, _, _) => closed_under(sigma, cset, c)
        App(f, l) =>
          closed_under(sigma, cset, f) &&
          l.iter().all(c => closed_under(sigma, cset, c))
        _ => false
      }
  }
  cset.contains(gr)
}

///|
/// [closed_term args _]
fn closed_term(
  args : @list.List[@pretyping.Val],
  _ist : @ltac.InterpSign,
) -> @engine.Tactic[Unit] raise {
  match args {
    More(t, tail=More(l, tail=Empty)) => {
      let t = match @ltac.Value::to_constr(t) {
        Some(t) => t
        None => abort("Option.get")
      }
      let l = match @ltac.Value::to_list(l) {
        Some(l) => l
        None => abort("Option.get")
      }
      let l = l.map(c => {
        @ltac.Value::cast(@pretyping.Genarg::topwit(@tactics.wit_ref), c)
      })
      @engine.tcl_bind(@engine.tcl_evarmap(), sigma => {
        // [List.fold_right GlobRef.Set.add l GlobRef.Set.empty]
        let mut cs = @sorted_set.SortedSet::empty()
        for gr in l.rev() {
          cs = cs.insert(gr)
        }
        if closed_under(sigma, cs, t) {
          @engine.tcl_unit(())
        } else {
          @tactics.tcl_fail(@lib.mt())
        }
      })
    }
    _ => abort("Ring.closed_term: assert false")
  }
}

///|
/// [closed_term_ast]: registers the ML tactic [closed_term] and builds
/// [fun t => closed_term t l].
let closed_term_ast : (@list.List[@kernel.GlobRef]) -> @ltac.GlobTacticExpr = {
  let tacname : @ltac.MlTacticName = {
    mltac_plugin: "rocq-runtime.plugins.ring",
    mltac_tactic: "closed_term",
  }
  @ltac.register_ml_tactic(tacname, [(a, i) => closed_term(a, i)])
  let tacname : @ltac.MlTacticEntry = { mltac_name: tacname, mltac_index: 0, }
  l => {
    let l : @list.List[@pretyping.OrVar[(@lib.Loc?, @kernel.GlobRef)]] = l.map(gr => {
      ArgArg((None, gr))
    })
    @lib.CAst::make(
      TacFun(
        (
          @list.List([@kernel.Name::Name("t")]),
          @lib.CAst::make(
            TacML(
              tacname,
              @list.List([
                TacGeneric(
                  None,
                  @pretyping.Genarg::in_gen(
                    @pretyping.Genarg::glbwit(@tactics.wit_constr),
                    (@lib.DAst::make(@pretyping.GlobConstrR::GVar("t")), None),
                  ),
                ),
                TacGeneric(
                  None,
                  @pretyping.Genarg::in_gen(
                    @pretyping.Genarg::glbwit(
                      @pretyping.Genarg::wit_list(@tactics.wit_ref),
                    ),
                    l,
                  ),
                ),
              ]),
            ),
          ),
        ),
      ),
    )
  }
}

// declaring constants and evaluating tactics

///|
/// [ic env sigma c]
fn ic(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @interp.ConstrExpr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let (c, uctx) = @interp.interp_constr(env, sigma, c)
  (@engine.EvarMap::from_ustate(uctx), c)
}

///|
/// [decl_constant name univs c]
fn decl_constant(
  name : String,
  univs : @kernel.ContextSet,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  let vars = @kernel.sort_and_universes_of_constr(c).1
  let univs = @engine.restrict_universe_context(univs, vars)
  let univs : @kernel.ContextSet = match
    @library.Global::env().universes().check_declared_universes(univs.levels) {
    Ok(_) =>
      {
        levels: @sorted_set.SortedSet::empty(),
        constraints: univs.constraints,
      }
    Err(undeclared) => { levels: undeclared, constraints: univs.constraints, }
  }
  @library.Global::push_context_set(univs)
  let types = @kernel.infer(@library.Global::env(), c).uj_type
  let univs = (
    @engine.UniversesEntry::MonomorphicEntry(
      @kernel.empty_context_set,
      @sorted_map.SortedMap::empty(),
    ),
    @engine.empty_binders,
  )
  // UnsafeMonomorphic: we always do poly:false
  @kernel.mk_const(
    @vernac.declare_constant(
      name~,
      kind=IsProof(Lemma),
      DefinitionEntry(@vernac.definition_entry(opaque_=true, types~, univs~, c)),
    ),
  )
}

///|
/// [decl_constant na suff univs c]
fn decl_constant_suffix(
  na : String,
  suff : String,
  univs : @kernel.ContextSet,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  let na = @engine.next_global_ident_away(
    @library.Global::safe_env(),
    @engine.add_suffix(na, suff),
    @sorted_set.SortedSet::empty(),
  )
  decl_constant(na, univs, c)
}

///|
/// [ltac_call tac args]: calling a global tactic
fn ltac_call(
  tac : @kernel.KerName,
  args : @list.List[@ltac.GlobTacticArg],
) -> @ltac.GlobTacticExpr {
  @lib.CAst::make(TacArg(TacCall(@lib.CAst::make((ArgArg((None, tac)), args)))))
}

///|
/// [constr_of sigma v]
fn constr_of(
  sigma : @engine.EvarMap,
  v : @pretyping.Val,
) -> @kernel.Constr raise {
  match @ltac.Value::to_constr(v) {
    Some(c) => @engine.to_constr(sigma, c)
    None => raise Failure("Ring.exec_tactic: anomaly")
  }
}

///|
/// [tactic_res]
let tactic_res : Ref[Array[@pretyping.Val]] = Ref([])

///|
/// [get_res]: registers the ML tactic storing the values of [x0] ...
/// [x(n-1)] in [tactic_res].
let get_res : @ltac.MlTacticEntry = {
  let name : @ltac.MlTacticName = {
    mltac_plugin: "rocq-runtime.plugins.ring",
    mltac_tactic: "get_res",
  }
  let entry : @ltac.MlTacticEntry = { mltac_name: name, mltac_index: 0, }
  let tac = (args : @list.List[@pretyping.Val], ist : @ltac.InterpSign) => {
    let a = match args {
      More(a, ..) => a
      Empty => raise Failure("hd")
    }
    let n = @ltac.Value::cast(@pretyping.Genarg::topwit(@tactics.wit_int), a)
    // [Array.init n init] (exec_tactic always passes 5 or 9)
    if n < 0 {
      raise @clib.InvalidArgument("Array.init")
    }
    let res = []
    for i in 0..<n {
      match ist.lfun.get("x" + i.to_string()) {
        Some(v) => res.push(v)
        None => raise @clib.NotFound
      }
    }
    tactic_res.val = res
    @engine.tcl_unit(())
  }
  @ltac.register_ml_tactic(name, [tac])
  entry
}

///|
/// [exec_tactic env sigma n f args]
fn exec_tactic(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  n : Int32,
  f : @kernel.KerName,
  args : @list.List[@kernel.Constr],
) -> (Array[@kernel.Constr], @kernel.ContextSet) raise {
  // [List.fold_right fold args (0, [], Id.Map.empty)]
  let mut i = 0
  let mut vars : @list.List[@ltac.GlobTacticArg] = @list.List([])
  let mut lfun : @sorted_map.SortedMap[String, @pretyping.Val] = @sorted_map.SortedMap::empty()
  for arg in args.rev() {
    let id = "x" + i.to_string()
    let x : @ltac.GlobTacticArg = Reference(ArgVar(@lib.CAst::make(id)))
    i = i + 1
    vars = vars.prepend(x)
    lfun = lfun.insert(id, @ltac.Value::of_constr(arg))
  }
  let args = vars
  let ist = { ..@ltac.default_ist(), lfun, }
  // Build the getter
  let lid = @list.List(Array::makei(n, i => "x" + i.to_string()))
  let n = @pretyping.Genarg::in_gen(
    @pretyping.Genarg::glbwit(@tactics.wit_int),
    n,
  )
  let get_res : @ltac.GlobTacticExpr = @lib.CAst::make(
    TacML(get_res, @list.List([TacGeneric(None, n)])),
  )
  let getter : @ltac.GlobTacticArg = Tacexp(
    @ltac.GTacexpr(
      @lib.CAst::make(TacFun((lid.map(n => @kernel.Name::Name(n)), get_res))),
    ),
  )
  // Evaluate the whole result
  let (_, pv) = @engine.proofview_init(
    sigma,
    @list.List([(env, @engine.mk_prop)]),
  )
  let tac = @ltac.eval_tactic_ist(
    ist,
    ltac_call(f, args.concat(@list.List([getter]))),
  )
  let (_, pv, _, _, _) = @engine.apply(
    name="ring",
    poly=ist.poly,
    @library.Global::env(),
    tac,
    pv,
  )
  let sigma = @engine.proofview_return(pv).minimize_universes()
  let uctx = sigma.ustate().check_mono_univ_decl(@engine.default_univ_decl)
  // The universes are declared by the lemmas built from the results
  let (uctx, subst) = @engine.globalize_context_set(uctx)
  let nf = (c : @pretyping.Val) => {
    @kernel.subst_univs_level_constr(
      @kernel.SortLevelSubst::make(@sorted_map.SortedMap::empty(), subst),
      constr_of(sigma, c),
    )
  }
  let res = []
  for c in tactic_res.val {
    res.push(nf(c))
  }
  (res, uctx)
}

///|
/// [params.(i)] on the result of [exec_tactic]: the Ltac lemma tactic may
/// succeed without calling its continuation (or call it for fewer
/// results), so the index may be out of bounds, OCaml's noncritical
/// [Invalid_argument].
fn ring_param(
  params : Array[@kernel.Constr],
  i : Int32,
) -> @kernel.Constr raise {
  if i < 0 || i >= params.length() {
    raise @clib.InvalidArgument("index out of bounds")
  }
  params[i]
}

///|
/// [gen_reference n]
fn gen_reference(n : String) -> () -> @kernel.GlobRef raise {
  () => @library.lib_ref(n)
}

///|
fn rocq_mk_Setoid() -> @kernel.GlobRef raise {
  @library.lib_ref("plugins.ring.Build_Setoid_Theory")
}

///|
fn rocq_None() -> @kernel.GlobRef raise {
  @library.lib_ref("core.option.None")
}

///|
fn rocq_Some() -> @kernel.GlobRef raise {
  @library.lib_ref("core.option.Some")
}

///|
fn rocq_eq() -> @kernel.GlobRef raise {
  @library.lib_ref("core.eq.type")
}

///|
fn rocq_cons() -> @kernel.GlobRef raise {
  @library.lib_ref("core.list.cons")
}

///|
fn rocq_nil() -> @kernel.GlobRef raise {
  @library.lib_ref("core.list.nil")
}

///|
/// [plapp sigma f args]
fn plapp(
  sigma : @engine.EvarMap,
  f : () -> @kernel.GlobRef raise,
  args : Array[@kernel.Constr],
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let gr = f()
  let (sigma, fc) = sigma.fresh_global(@library.Global::env(), gr)
  (sigma, @engine.mk_app_e(fc, args))
}

// Library linking

///|
let plugin_dir : String = "setoid_ring"

///|
/// [cdir]
let cdir : Array[String] = ["Stdlib", plugin_dir]

///|
/// [znew_ring_path]: Stdlib.setoid_ring.InitialRing
let znew_ring_path : @kernel.DirPath = @kernel.DirPath::make([
  "Stdlib", plugin_dir, "InitialRing",
])

///|
/// [zltac s]
fn zltac(s : String) -> @kernel.KerName {
  @kernel.KerName::make(MPfile(znew_ring_path), s)
}

// Ring theory

///|
/// almost_ring defs
fn rocq_almost_ring_theory() -> @kernel.GlobRef raise {
  @library.lib_ref("plugins.ring.almost_ring_theory")
}

///|
/// setoid and morphism utilities
fn rocq_eq_setoid() -> @kernel.GlobRef raise {
  @library.lib_ref("plugins.ring.Eqsth")
}

///|
fn rocq_eq_morph() -> @kernel.GlobRef raise {
  @library.lib_ref("plugins.ring.Eq_ext")
}

///|
fn rocq_eq_smorph() -> @kernel.GlobRef raise {
  @library.lib_ref("plugins.ring.Eq_s_ext")
}

///|
/// ring -> almost_ring utilities
fn rocq_ring_theory() -> @kernel.GlobRef raise {
  @library.lib_ref("plugins.ring.ring_theory")
}

///|
fn rocq_mk_reqe() -> @kernel.GlobRef raise {
  @library.lib_ref("plugins.ring.mk_reqe")
}

///|
/// semi_ring -> almost_ring utilities
fn rocq_semi_ring_theory() -> @kernel.GlobRef raise {
  @library.lib_ref("plugins.ring.semi_ring_theory")
}

///|
fn rocq_mk_seqe() -> @kernel.GlobRef raise {
  @library.lib_ref("plugins.ring.mk_seqe")
}

///|
fn rocq_abstract() -> @kernel.GlobRef raise {
  @library.lib_ref("plugins.ring.Abstract")
}

///|
fn rocq_comp() -> @kernel.GlobRef raise {
  @library.lib_ref("plugins.ring.Computational")
}

///|
fn rocq_morph() -> @kernel.GlobRef raise {
  @library.lib_ref("plugins.ring.Morphism")
}

///|
/// power function
fn ltac_inv_morph_nothing() -> @kernel.KerName {
  zltac("inv_morph_nothing")
}

///|
/// hypothesis
fn rocq_mkhypo() -> @kernel.GlobRef raise {
  @library.lib_ref("plugins.ring.mkhypo")
}

///|
fn rocq_hypo() -> @kernel.GlobRef raise {
  @library.lib_ref("plugins.ring.hypo")
}

///|
/// [map_with_eq arg_map]: Equality: do not evaluate but make recursive call
/// on both sides
fn map_with_eq(
  arg_map : @list.List[
    (() -> @kernel.GlobRef raise, Reduction[(Int32) -> ProtectFlag]),
  ],
) -> Protection {
  { with_eq: true, arguments: arg_map, }
}

///|
/// [map_without_eq arg_map]
fn map_without_eq(
  arg_map : @list.List[
    (() -> @kernel.GlobRef raise, Reduction[(Int32) -> ProtectFlag]),
  ],
) -> Protection {
  { with_eq: false, arguments: arg_map, }
}

///|
/// [base_red]
fn base_red() -> @list.List[
  (() -> @kernel.GlobRef raise, Reduction[(Int32) -> ProtectFlag]),
] {
  @list.List([
    (
      () => rocq_cons(),
      Arg(i => {
        match i {
          2 => Rec
          _ => Prot
        }
      }),
    ),
    (() => rocq_nil(), Arg(_ => Prot)),
    (gen_reference("plugins.ring.IDphi"), Full),
    (gen_reference("plugins.ring.gen_phiZ"), Full),
  ])
}

///|
/// [ring_red]
fn ring_red() -> @list.List[
  (() -> @kernel.GlobRef raise, Reduction[(Int32) -> ProtectFlag]),
] {
  @list.List([
    // Pphi_dev: evaluate polynomial and coef operations, protect
    //   ring operations and make recursive call on the var map
    (
      gen_reference("plugins.ring.Pphi_dev"),
      Arg(i => {
        match i {
          8 | 9 | 10 | 12 | 14 => Eval
          11 | 13 => Rec
          _ => Prot
        }
      }),
    ),
    (
      gen_reference("plugins.ring.Pphi_pow"),
      Arg(i => {
        match i {
          8 | 9 | 10 | 13 | 15 | 17 => Eval
          11 | 16 => Rec
          _ => Prot
        }
      }),
    ),
    // PEeval: evaluate polynomial, protect ring
    //   operations and make recursive call on the var map
    (
      gen_reference("plugins.ring.eval"),
      Arg(i => {
        match i {
          10 | 13 => Eval
          8 | 12 => Rec
          _ => Prot
        }
      }),
    ),
  ])
}

///|
/// [let _ = add_map "ring" (map_with_eq (base_red @ ring_red))]
fn init_ring_1() -> Unit {
  add_map("ring", map_with_eq(base_red().concat(ring_red())))
}

// Ring database

///|
/// The keys of [Cmap = Map.Make(Termops.ConstrData)]
priv struct RingCarrierKey(@kernel.Constr)

///|
impl Eq for RingCarrierKey with fn equal(a, b) {
  @engine.ConstrData::compare(a.0, b.0) == 0
}

///|
impl Compare for RingCarrierKey with fn compare(a, b) {
  @engine.ConstrData::compare(a.0, b.0)
}

///|
/// [from_carrier]
let from_carrier : Ref[@sorted_map.SortedMap[RingCarrierKey, RingInfo]] = @library.Summary::ref_(
  name="ring-tac-carrier-table",
  @sorted_map.SortedMap::empty(),
)

///|
/// [print_rings ()]
pub fn print_rings() -> Unit raise {
  @lib.Feedback::msg_notice(
    @lib.strbrk("The following ring structures have been declared:"),
  )
  from_carrier.val.each((_carrier, ring) => {
    let env = @library.Global::env()
    let sigma = @engine.EvarMap::from_env(env)
    // the operands of [++] are evaluated right to left
    let req = @printing.pr_constr_env(env, sigma, ring.ring_req)
    let carrier = @printing.pr_constr_env(env, sigma, ring.ring_carrier)
    @lib.Feedback::msg_notice(
      @lib.hov(
        2,
        @printing.pr_id(ring.ring_name) +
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
/// [ring_for_carrier r]
fn ring_for_carrier(r : @kernel.Constr) -> RingInfo raise @clib.NotFound {
  match from_carrier.val.get(RingCarrierKey(r)) {
    Some(e) => e
    None => raise @clib.NotFound
  }
}

///|
/// [find_ring_structure env sigma l]
fn find_ring_structure(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  l : @list.List[@kernel.Constr],
) -> RingInfo raise {
  match l {
    More(t, tail=cl2) => {
      let ty = @pretyping.get_type_of(env, sigma, t)
      let check = (c : @kernel.Constr) => {
        let ty2 = @pretyping.get_type_of(env, sigma, c)
        if !@pretyping.is_conv(env, sigma, ty, ty2) {
          @lib.user_err(
            @lib.str(
              "Arguments of ring_simplify do not have all the same type.",
            ),
          )
        }
      }
      cl2.each(check)
      ring_for_carrier(
        @engine.to_constr(abort_on_undefined_evars=false, sigma, ty),
      ) catch {
        @clib.NotFound =>
          @lib.user_err(
            @lib.str("Cannot find a declared ring structure over") +
            @lib.spc() +
            @lib.str("\"") +
            @printing.pr_econstr_env(env, sigma, ty) +
            @lib.str("\"."),
          )
      }
    }
    Empty => abort("Ring.find_ring_structure: assert false")
  }
}

///|
/// [add_entry e]
fn add_entry(e : RingInfo) -> Unit {
  from_carrier.val = from_carrier.val.insert(RingCarrierKey(e.ring_carrier), e)
}

///|
/// [subst_th (subst, th)] (rings)
fn subst_th(subst : @kernel.Substitution, th : RingInfo) -> RingInfo {
  let c2 = @kernel.subst_mps(subst, th.ring_carrier)
  let eq2 = @kernel.subst_mps(subst, th.ring_req)
  let set2 = @kernel.subst_mps(subst, th.ring_setoid)
  let ext2 = @kernel.subst_mps(subst, th.ring_ext)
  let morph2 = @kernel.subst_mps(subst, th.ring_morph)
  let th2 = @kernel.subst_mps(subst, th.ring_th)
  let thm1 = @kernel.subst_mps(subst, th.ring_lemma1)
  let thm2 = @kernel.subst_mps(subst, th.ring_lemma2)
  let tac2 = @ltac.subst_tactic(subst, th.ring_cst_tac)
  let pow_tac2 = @ltac.subst_tactic(subst, th.ring_pow_tac)
  let pretac2 = @ltac.subst_tactic(subst, th.ring_pre_tac)
  let posttac2 = @ltac.subst_tactic(subst, th.ring_post_tac)
  if physical_equal(c2, th.ring_carrier) &&
    physical_equal(eq2, th.ring_req) &&
    set2 == th.ring_setoid &&
    physical_equal(ext2, th.ring_ext) &&
    physical_equal(morph2, th.ring_morph) &&
    physical_equal(th2, th.ring_th) &&
    physical_equal(thm1, th.ring_lemma1) &&
    physical_equal(thm2, th.ring_lemma2) &&
    physical_equal(tac2, th.ring_cst_tac) &&
    physical_equal(pow_tac2, th.ring_pow_tac) &&
    physical_equal(pretac2, th.ring_pre_tac) &&
    physical_equal(posttac2, th.ring_post_tac) {
    th
  } else {
    {
      ring_name: th.ring_name,
      ring_carrier: c2,
      ring_req: eq2,
      ring_setoid: set2,
      ring_ext: ext2,
      ring_morph: morph2,
      ring_th: th2,
      ring_cst_tac: tac2,
      ring_pow_tac: pow_tac2,
      ring_lemma1: thm1,
      ring_lemma2: thm2,
      ring_pre_tac: pretac2,
      ring_post_tac: posttac2,
    }
  }
}

///|
/// [theory_to_obj]
let theory_to_obj : (RingInfo) -> @library.Obj = @library.declare_object(
  @library.global_object_nodischarge(
    "tactic-new-ring-theory",
    cache=e => add_entry(e),
    subst=Some((s, th) => subst_th(s, th)),
  ),
)

///|
/// [setoid_of_relation env sigma a r]
fn setoid_of_relation(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  a : @kernel.Constr,
  r : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  try {
    let (sigma, refl) = @tactics.get_reflexive_proof(env, sigma, a, r)
    let (sigma, sym) = @tactics.get_symmetric_proof(env, sigma, a, r)
    let (sigma, trans) = @tactics.get_transitive_proof(env, sigma, a, r)
    plapp(sigma, () => rocq_mk_Setoid(), [a, r, refl, sym, trans])
  } catch {
    e if @lib.Loc::strip(e) is @clib.NotFound =>
      @lib.user_err(
        @lib.str("Cannot find a setoid structure for relation ") +
        @printing.pr_econstr_env(env, sigma, r) +
        @lib.str("."),
      )
    e => raise e
  }
}

///|
/// [op_morph sigma r add mul opp req m1 m2 m3]
fn op_morph(
  sigma : @engine.EvarMap,
  r : @kernel.Constr,
  add : @kernel.Constr,
  mul : @kernel.Constr,
  opp : @kernel.Constr,
  req : @kernel.Constr,
  m1 : @kernel.Constr,
  m2 : @kernel.Constr,
  m3 : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  plapp(sigma, () => rocq_mk_reqe(), [r, add, mul, opp, req, m1, m2, m3])
}

///|
/// [op_smorph sigma r add mul req m1 m2]
fn op_smorph(
  sigma : @engine.EvarMap,
  r : @kernel.Constr,
  add : @kernel.Constr,
  mul : @kernel.Constr,
  req : @kernel.Constr,
  m1 : @kernel.Constr,
  m2 : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  plapp(sigma, () => rocq_mk_seqe(), [r, add, mul, req, m1, m2])
}

///|
/// [Rewrite.Internal.default_morphism], raising the user error [msg ()]
/// on [Not_found]
fn ring_default_morphism(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  signature : (
    @list.List[(@kernel.Constr, @kernel.Constr?)?],
    (@kernel.Constr, @kernel.Constr?)?,
  ),
  m : @kernel.Constr,
  msg : () -> @lib.Pp raise,
) -> (@engine.EvarMap, @kernel.Constr, @kernel.Constr) raise {
  @tactics.RewriteInternal::default_morphism(env, sigma, signature, m) catch {
    e if @lib.Loc::strip(e) is @clib.NotFound => @lib.user_err(msg())
    e => raise e
  }
}

///|
/// [ring_equality env sigma (r,add,mul,opp,req)]
fn ring_equality(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  r : @kernel.Constr,
  add : @kernel.Constr,
  mul : @kernel.Constr,
  opp : @kernel.Constr?,
  req : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr, @kernel.Constr) raise {
  match @engine.kind(sigma, req) {
    App(f, [_]) if @engine.is_ref_x(env, sigma, rocq_eq(), f) => {
      let (sigma, setoid) = plapp(sigma, () => rocq_eq_setoid(), [r])
      let (sigma, op_morph) = match opp {
        Some(opp) => plapp(sigma, () => rocq_eq_morph(), [r, add, mul, opp])
        None => plapp(sigma, () => rocq_eq_smorph(), [r, add, mul])
      }
      let (sigma, setoid) = @pretyping.solve_evars(env, sigma, setoid)
      let (sigma, op_morph) = @pretyping.solve_evars(env, sigma, op_morph)
      (sigma, setoid, op_morph)
    }
    _ => {
      let (sigma, setoid) = setoid_of_relation(env, sigma, r, req)
      let signature = (
        @list.List([Some((r, Some(req))), Some((r, Some(req)))]),
        Some((r, Some(req))),
      )
      let (sigma, add_m, add_m_lem) = ring_default_morphism(
        env,
        sigma,
        signature,
        add,
        () => {
          @lib.str("Ring addition ") +
          @printing.pr_econstr_env(env, sigma, add) +
          @lib.str(" should be declared as a morphism.")
        },
      )
      let (sigma, mul_m, mul_m_lem) = ring_default_morphism(
        env,
        sigma,
        signature,
        mul,
        () => {
          @lib.str("Ring multiplication ") +
          @printing.pr_econstr_env(env, sigma, mul) +
          @lib.str(" should be declared as a morphism.")
        },
      )
      let (sigma, op_morph) = match opp {
        Some(opp) => {
          let (sigma, opp_m, opp_m_lem) = ring_default_morphism(
            env,
            sigma,
            (@list.List([Some((r, Some(req)))]), Some((r, Some(req)))),
            opp,
            () => {
              @lib.str("Ring opposite ") +
              @printing.pr_econstr_env(env, sigma, opp) +
              @lib.str(" should be declared as a morphism.")
            },
          )
          let (sigma, op_morph) = op_morph(
            sigma, r, add, mul, opp, req, add_m_lem, mul_m_lem, opp_m_lem,
          )
          // the operands of [++] are evaluated right to left
          let p_opp = @printing.pr_econstr_env(env, sigma, opp_m)
          let p_mul = @printing.pr_econstr_env(env, sigma, mul_m)
          let p_add = @printing.pr_econstr_env(env, sigma, add_m)
          let p_req = @printing.pr_econstr_env(env, sigma, req)
          @lib.Flags::if_verbose(
            pp => @lib.Feedback::msg_info(pp),
            @lib.str("Using setoid \"") +
            p_req +
            @lib.str("\"") +
            @lib.spc() +
            @lib.str("and morphisms \"") +
            p_add +
            @lib.str("\",") +
            @lib.spc() +
            @lib.str("\"") +
            p_mul +
            @lib.str("\"") +
            @lib.spc() +
            @lib.str("and \"") +
            p_opp +
            @lib.str("\""),
          )
          (sigma, op_morph)
        }
        None => {
          let p_mul = @printing.pr_econstr_env(env, sigma, mul_m)
          let p_add = @printing.pr_econstr_env(env, sigma, add_m)
          let p_req = @printing.pr_econstr_env(env, sigma, req)
          @lib.Flags::if_verbose(
            pp => @lib.Feedback::msg_info(pp),
            @lib.str("Using setoid \"") +
            p_req +
            @lib.str("\"") +
            @lib.spc() +
            @lib.str("and morphisms \"") +
            p_add +
            @lib.str("\"") +
            @lib.spc() +
            @lib.str("and \"") +
            p_mul +
            @lib.str("\""),
          )
          op_smorph(sigma, r, add, mul, req, add_m_lem, mul_m_lem)
        }
      }
      (sigma, setoid, op_morph)
    }
  }
}

///|
/// [build_setoid_params env sigma r add mul opp req eqth]
fn build_setoid_params(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  r : @kernel.Constr,
  add : @kernel.Constr,
  mul : @kernel.Constr,
  opp : @kernel.Constr?,
  req : @kernel.Constr,
  eqth : (@kernel.Constr, @kernel.Constr)?,
) -> (@engine.EvarMap, @kernel.Constr, @kernel.Constr) raise {
  match eqth {
    Some((a, b)) => (sigma, a, b)
    None => ring_equality(env, sigma, r, add, mul, opp, req)
  }
}

///|
/// The result of [dest_ring]: [(kind, r, zero, one, add, mul, sub, opp,
/// req)]
#warnings("-unused_field")
priv struct DestRing {
  kind : Bool?
  r : @kernel.Constr
  zero : @kernel.Constr
  one : @kernel.Constr
  add : @kernel.Constr
  mul : @kernel.Constr
  sub : @kernel.Constr?
  opp : @kernel.Constr?
  req : @kernel.Constr
}

///|
/// [dest_ring env sigma th_spec]
fn dest_ring(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  th_spec : @kernel.Constr,
) -> DestRing raise {
  let th_typ = @pretyping.get_type_of(env, sigma, th_spec)
  match @engine.kind(sigma, th_typ) {
    App(f, [r, zero, one, add, mul, sub, opp, req]) if @engine.is_ref_x(
        env,
        sigma,
        rocq_almost_ring_theory(),
        f,
      ) =>
      {
        kind: None,
        r,
        zero,
        one,
        add,
        mul,
        sub: Some(sub),
        opp: Some(opp),
        req,
      }
    App(f, [r, zero, one, add, mul, req]) if @engine.is_ref_x(
        env,
        sigma,
        rocq_semi_ring_theory(),
        f,
      ) =>
      { kind: Some(true), r, zero, one, add, mul, sub: None, opp: None, req, }
    App(f, [r, zero, one, add, mul, sub, opp, req]) if @engine.is_ref_x(
        env,
        sigma,
        rocq_ring_theory(),
        f,
      ) =>
      {
        kind: Some(false),
        r,
        zero,
        one,
        add,
        mul,
        sub: Some(sub),
        opp: Some(opp),
        req,
      }
    _ => ring_error("bad ring structure")
  }
}

///|
/// [reflect_coeff sigma rkind]
fn reflect_coeff(
  sigma : @engine.EvarMap,
  rkind : CoeffSpec[@kernel.Constr],
) -> (@engine.EvarMap, @kernel.Constr) raise {
  // We build an ill-typed terms on purpose...
  match rkind {
    Abstract => plapp(sigma, () => rocq_abstract(), [])
    Computational(c) => plapp(sigma, () => rocq_comp(), [c])
    Morphism(m) => plapp(sigma, () => rocq_morph(), [m])
  }
}

///|
/// [interp_cst_tac env sigma rk kind (zero,one,add,mul,opp) cst_tac]
fn interp_cst_tac(cst_tac : CstTacSpec?) -> @ltac.GlobTacticExpr raise {
  match cst_tac {
    Some(CstTac(t)) => @ltac.glob_tactic(t)
    Some(Closed(lc)) =>
      closed_term_ast(lc.map(q => @interp.global_with_alias(q)))
    None => {
      let t : @pretyping.OrVar[(@lib.Loc?, @kernel.KerName)] = ArgArg(
        (None, ltac_inv_morph_nothing()),
      )
      @lib.CAst::make(TacArg(TacCall(@lib.CAst::make((t, @list.List([]))))))
    }
  }
}

///|
/// [make_hyp env sigma c]
fn make_hyp(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let t = @pretyping.get_type_of(env, sigma, c)
  plapp(sigma, () => rocq_mkhypo(), [t, c])
}

///|
/// [make_hyp_list env sigma lH]
fn make_hyp_list(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  lH : @list.List[@kernel.Constr],
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let (sigma, carrier) = sigma.fresh_global(env, rocq_hypo())
  // [List.fold_right]: the initial value first, then from the end
  let mut acc = plapp(sigma, () => rocq_nil(), [carrier])
  for c in lH.rev() {
    let (sigma, l) = acc
    let (sigma, c) = make_hyp(env, sigma, c)
    acc = plapp(sigma, () => rocq_cons(), [carrier, c, l])
  }
  let (sigma, l) = acc
  let (sigma, l2) = @pretyping.solve_evars(env, sigma, l)
  (sigma, l2)
}

///|
/// [interp_power env sigma pow]
fn interp_power(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  pow : (CstTacSpec, @interp.ConstrExpr)?,
) -> (@engine.EvarMap, (@ltac.GlobTacticExpr, @kernel.Constr)) raise {
  let (sigma, carrier) = sigma.fresh_global(env, rocq_hypo())
  match pow {
    None => {
      let t : @pretyping.OrVar[(@lib.Loc?, @kernel.KerName)] = ArgArg(
        (None, ltac_inv_morph_nothing()),
      )
      let (sigma, c) = plapp(sigma, () => rocq_None(), [carrier])
      (
        sigma,
        (
          @lib.CAst::make(TacArg(TacCall(@lib.CAst::make((t, @list.List([])))))),
          c,
        ),
      )
    }
    Some((tac, spec)) => {
      let tac = match tac {
        CstTac(t) => @ltac.glob_tactic(t)
        Closed(lc) => closed_term_ast(lc.map(q => @interp.global_with_alias(q)))
      }
      let (sigma, spec) = ic(env, sigma, spec)
      let (sigma, spec) = make_hyp(env, sigma, spec)
      let (sigma, pow) = plapp(sigma, () => rocq_Some(), [carrier, spec])
      (sigma, (tac, pow))
    }
  }
}

///|
/// [interp_sign env sigma sign]
fn interp_sign(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  sign : @interp.ConstrExpr?,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let (sigma, carrier) = sigma.fresh_global(env, rocq_hypo())
  match sign {
    None => plapp(sigma, () => rocq_None(), [carrier])
    Some(spec) => {
      let (sigma, spec) = ic(env, sigma, spec)
      let (sigma, spec) = make_hyp(env, sigma, spec)
      plapp(sigma, () => rocq_Some(), [carrier, spec])
      // Same remark on ill-typed terms ...
    }
  }
}

///|
/// [interp_div env sigma div]
fn interp_div(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  div : @interp.ConstrExpr?,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let (sigma, carrier) = sigma.fresh_global(env, rocq_hypo())
  match div {
    None => plapp(sigma, () => rocq_None(), [carrier])
    Some(spec) => {
      let (sigma, spec) = ic(env, sigma, spec)
      let (sigma, spec) = make_hyp(env, sigma, spec)
      plapp(sigma, () => rocq_Some(), [carrier, spec])
      // Same remark on ill-typed terms ...
    }
  }
}

///|
/// [add_theory0 env sigma name rth eqth morphth cst_tac (pre,post) power
/// sign div]
fn add_theory0(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  name : String,
  rth : @kernel.Constr,
  eqth : (@kernel.Constr, @kernel.Constr)?,
  morphth : CoeffSpec[@kernel.Constr],
  cst_tac : CstTacSpec?,
  pre : @ltac.RawTacticExpr?,
  post : @ltac.RawTacticExpr?,
  power : (CstTacSpec, @interp.ConstrExpr)?,
  sign : @interp.ConstrExpr?,
  div : @interp.ConstrExpr?,
) -> Unit raise {
  @library.check_required_library([..cdir, "Ring_base"])
  let { r, add, mul, opp, req, .. } = dest_ring(env, sigma, rth)
  let (sigma, sth, ext) = build_setoid_params(
    env, sigma, r, add, mul, opp, req, eqth,
  )
  let (sigma, (pow_tac, pspec)) = interp_power(env, sigma, power)
  let (sigma, sspec) = interp_sign(env, sigma, sign)
  let (sigma, dspec) = interp_div(env, sigma, div)
  let (sigma, rk) = reflect_coeff(sigma, morphth)
  let (params, ctx) = exec_tactic(
    env,
    sigma,
    5,
    zltac("ring_lemmas"),
    @list.List([sth, ext, rth, pspec, sspec, dspec, rk]),
  )
  let lemma1 = ring_param(params, 3)
  let lemma2 = ring_param(params, 4)
  let lemma1 = decl_constant_suffix(name, "_ring_lemma1", ctx, lemma1)
  let lemma2 = decl_constant_suffix(name, "_ring_lemma2", ctx, lemma2)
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
  let sth = @engine.to_constr(sigma, sth)
  @library.Lib::add_leaf(
    theory_to_obj({
      ring_name: name,
      ring_carrier: r,
      ring_req: req,
      ring_setoid: sth,
      ring_ext: ring_param(params, 1),
      ring_morph: ring_param(params, 2),
      ring_th: ring_param(params, 0),
      ring_cst_tac: cst_tac,
      ring_pow_tac: pow_tac,
      ring_lemma1: lemma1,
      ring_lemma2: lemma2,
      ring_pre_tac: pretac,
      ring_post_tac: posttac,
    }),
  )
}

///|
/// [ic_coeff_spec env sigma spec]
fn ic_coeff_spec(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  spec : CoeffSpec[@interp.ConstrExpr],
) -> (@engine.EvarMap, CoeffSpec[@kernel.Constr]) raise {
  match spec {
    Computational(t) => {
      let (sigma, t) = ic(env, sigma, t)
      (sigma, Computational(t))
    }
    Morphism(t) => {
      let (sigma, t) = ic(env, sigma, t)
      (sigma, Morphism(t))
    }
    Abstract => (sigma, Abstract)
  }
}

///|
/// [set_once s r v]
fn[A] set_once(s : String, r : Ref[A?], v : A) -> Unit raise {
  if r.val is None {
    r.val = Some(v)
  } else {
    ring_error(s + " cannot be set twice")
  }
}

///|
/// The modifiers of [Add Ring] once processed ([process_ring_mods]'s
/// result, [(k, set, cst_tac, pre, post, power, sign, div)]).
priv struct RingMods {
  kind : CoeffSpec[@kernel.Constr]
  set : (@kernel.Constr, @kernel.Constr)?
  cst_tac : CstTacSpec?
  pre : @ltac.RawTacticExpr?
  post : @ltac.RawTacticExpr?
  power : (CstTacSpec, @interp.ConstrExpr)?
  sign : @interp.ConstrExpr?
  div : @interp.ConstrExpr?
}

///|
/// [process_ring_mods env sigma l]
fn process_ring_mods(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  l : @list.List[RingMod[@interp.ConstrExpr]],
) -> (@engine.EvarMap, RingMods) raise {
  let kind = Ref(None)
  let set = Ref(None)
  let cst_tac = Ref(None)
  let pre = Ref(None)
  let post = Ref(None)
  let sign = Ref(None)
  let power = Ref(None)
  let div = Ref(None)
  let evd = Ref(sigma)
  for m in l {
    match m {
      Ring_kind(k) => {
        let (sigma, cs) = ic_coeff_spec(env, evd.val, k)
        evd.val = sigma
        set_once("ring kind", kind, cs)
      }
      Const_tac(t) => set_once("tactic recognizing constants", cst_tac, t)
      Pre_tac(t) => set_once("preprocess tactic", pre, t)
      Post_tac(t) => set_once("postprocess tactic", post, t)
      Setoid(sth, ext) => {
        let (sigma, sth) = ic(env, evd.val, sth)
        let (sigma, ext) = ic(env, sigma, ext)
        evd.val = sigma
        set_once("setoid", set, (sth, ext))
      }
      Pow_spec(t, spec) => set_once("power", power, (t, spec))
      Sign_spec(t) => set_once("sign", sign, t)
      Div_spec(t) => set_once("div", div, t)
    }
  }
  let k = match kind.val {
    Some(k) => k
    None => Abstract
  }
  (
    evd.val,
    {
      kind: k,
      set: set.val,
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
/// [add_theory id rth l]
pub fn add_theory(
  id : String,
  rth : @interp.ConstrExpr,
  l : @list.List[RingMod[@interp.ConstrExpr]],
) -> Unit raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let (sigma, rth) = ic(env, sigma, rth)
  let (sigma, m) = process_ring_mods(env, sigma, l)
  add_theory0(
    env,
    sigma,
    id,
    rth,
    m.set,
    m.kind,
    m.cst_tac,
    m.pre,
    m.post,
    m.power,
    m.sign,
    m.div,
  )
}

// The tactics consist then only in a lookup in the ring database and
// call the appropriate ltac.

///|
/// [make_args_list sigma rl t]
fn make_args_list(
  sigma : @engine.EvarMap,
  rl : @list.List[@kernel.Constr],
  t : @kernel.Constr,
) -> @list.List[@kernel.Constr] raise {
  match rl {
    Empty => {
      let (_, t1, t2) = dest_rel(sigma, t)
      @list.List([t1, t2])
    }
    _ => rl
  }
}

///|
/// [make_term_list env sigma carrier rl]
fn make_term_list(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  carrier : @kernel.Constr,
  rl : @list.List[@kernel.Constr],
) -> (@engine.EvarMap, @kernel.Constr) raise {
  // [List.fold_right]: the initial value first, then from the end
  let mut acc = plapp(sigma, () => rocq_nil(), [carrier])
  for x in rl.rev() {
    let (sigma, l) = acc
    acc = plapp(sigma, () => rocq_cons(), [carrier, x, l])
  }
  let (sigma, l) = acc
  @pretyping.solve_evars(env, sigma, l)
}

///|
/// [carg c]
fn carg(c : @kernel.Constr) -> @pretyping.Val {
  @ltac.Value::of_constr(@engine.of_constr(c))
}

///|
/// [tacarg expr]
fn tacarg(expr : @ltac.GlobTacticExpr) -> @pretyping.Val {
  @ltac.Value::of_closure(@ltac.default_ist(), expr)
}

///|
/// [ltac_ring_structure e]
fn ltac_ring_structure(e : RingInfo) -> @list.List[@pretyping.Val] {
  let req = carg(e.ring_req)
  let sth = carg(e.ring_setoid)
  let ext = carg(e.ring_ext)
  let morph = carg(e.ring_morph)
  let th = carg(e.ring_th)
  let cst_tac = tacarg(e.ring_cst_tac)
  let pow_tac = tacarg(e.ring_pow_tac)
  let lemma1 = carg(e.ring_lemma1)
  let lemma2 = carg(e.ring_lemma2)
  let pretac = tacarg(
    @lib.CAst::make(TacFun((@list.List([Anonymous]), e.ring_pre_tac))),
  )
  let posttac = tacarg(
    @lib.CAst::make(TacFun((@list.List([Anonymous]), e.ring_post_tac))),
  )
  @list.List([
    req, sth, ext, morph, th, cst_tac, pow_tac, lemma1, lemma2, pretac, posttac,
  ])
}

///|
/// [ring_lookup f lH rl t]
pub fn ring_lookup(
  f : @ltac.TacValue,
  lH : @list.List[@kernel.Constr],
  rl : @list.List[@kernel.Constr],
  t : @kernel.Constr,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let sigma = gl.sigma()
    let env = gl.env()
    let rl = make_args_list(sigma, rl, t)
    let e = find_ring_structure(env, sigma, rl)
    let (sigma, l) = make_term_list(
      env,
      sigma,
      @engine.of_constr(e.ring_carrier),
      rl,
    )
    let rl = @ltac.Value::of_constr(l)
    let (sigma, l) = make_hyp_list(env, sigma, lH)
    let lH = @ltac.Value::of_constr(l)
    let ring = ltac_ring_structure(e)
    @engine.tcl_then(
      @engine.PvUnsafe::tcl_evars(sigma),
      @ltac.Value::apply(f, ring.concat(@list.List([lH, rl]))),
    )
  })
}
