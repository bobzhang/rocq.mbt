// Port of plugins/ssr/ssripats.ml (+ ssripats.mli): the [=>] tactical
// (the intro pattern machine: compilation of the intro patterns to atomic
// operations [ssriop], the per-goal state of delayed clears,
// generalisations and name seeds, the execution of the operations) and the
// [:] pseudo-tactical of [move], [case], [elim] and [abstract] (with the
// injection of the equation name [E] of [tac E: gens => ipats] at the right
// place of the intro patterns).
//
// The port is split in two files: ssripats.mbt (the operations, their
// printer, the state, the machine, [tclIPAT], [tclIPATssr],
// [tclCompileIPats]) and _part2 (the generalisation lists, [elim], [case],
// [move], [abstract]).
//
// Deviations:
// - Names are the snake_case of the OCaml ones: [tclIPAT] is [tcl_ipat],
//   [tclIPATssr] [tcl_ipat_ssr], [tclCompileIPats] [tcl_compile_ipats]; the
//   type [ssriop] is [Ssriop] (same constructors, [IOpTemporay] included)
//   and [ssriops] the alias [Ssriops]. The private functions of the
//   submodules [IpatMachine] and [IpatMachine.State] and of the module are
//   prefixed with [ssrip_] ([isCLR_PUSH] is [ssrip_is_clr_push],
//   [tclSEED_SUBGOALS] [ssrip_tcl_seed_subgoals], [tclLAST_GEN]
//   [ssrip_tcl_last_gen], ...). The submodule [Internal] is flattened:
//   [Internal.examine_abstract] and [Internal.find_abstract_proof] are the
//   package-level [examine_abstract] and [find_abstract_proof].
// - The records [istate] and [delayed_gen] are the private structs
//   [SsripIstate] and [SsripDelayedGen]; the [MakeState] instance (which
//   declares the [StateStore] field "ssripats") is the registering
//   top-level [let ssrip_state]; the summary reference [SSR:abstractid] of
//   [mk_abstract_id] is the registering top-level [let ssrip_abstract_id];
//   the warning [duplicate-clear] is the registering top-level
//   [let ssrip_duplicate_clear] (see init_order.mbt).
// - [tcl_compile_ipats], [tcl_ipat_ssr], [ssrmovetac], [ssrelimtac] and
//   [ssrcasetac] raise: OCaml evaluates [debug_ssr] (whose printers may
//   raise), [errorstrm] (elim with several lemmas) or [tclCompileIPats]
//   when building the tactic. [tcl_ipat] and [ssrabstract] do not. The
//   continuations passed to [Ssrelim.ssrelim] / [Ssrelim.casetac] take the
//   optional [?seed] positionally (see ssrelim.mbt). [ssrsmovetac],
//   [ssrscasetoptac] and [ssrselimtoptac] are top-level values, as
//   upstream.
// - Labelled arguments of continuations ([~orig_name ~new_name],
//   [~to_clear]) are positional; [tacVIEW_THEN_GRAB ?simple_types vs
//   ~conclusion info] is [ssrip_tac_view_then_grab(vs, conclusion~, info,
//   simple_types~)].
// - [Goal.enter_one ~__LOC__] passes "plugins/ssr/ssripats.ml NAME" as
//   location.
// - [Not_found] of [Context.Named.lookup] is [@clib.NotFound];
//   [occur_existential_or_casted_meta] uses a private suberror for its
//   local [Not_found]; [List.tl []] raises [Failure("tl")]; out-of-bounds
//   array accesses raise [@clib.InvalidArgument("index out of bounds")];
//   [assert false] and [Option.get] abort.
// - Identifiers are strings ([Id.print] is [Pp.str], [Id.equal] is [==]).
// - Where OCaml evaluates the right operand of [<*>] (which may print a
//   debug message or raise) before the left one, the port binds it first.

///|
/// [ssriop]: the atomic operations of the intro pattern machine. Use them
/// when "patching" an intro pattern written by the user (e.g. adding a
/// clear in front of a view at the AST level also disposes the view).
pub(all) enum Ssriop {
  IOpId(String)
  IOpDrop
  IOpTemporay
  IOpInaccessible(String?)
  IOpInaccessibleAll
  IOpAbstractVars(@list.List[String])
  IOpFastNondep
  IOpInj(@list.List[@list.List[Ssriop]])
  IOpDispatchBlock(IdBlock)
  IOpDispatchBranches(@list.List[@list.List[Ssriop]])
  IOpCaseBlock(IdBlock)
  IOpCaseBranches(@list.List[@list.List[Ssriop]])
  IOpRewrite(SsrOcc, SsrDir)
  /// extra clears to be performed, views
  IOpView(SsrClear?, SsrView)
  /// must clear, may clear
  IOpClear(SsrClear, SsrHyp?)
  IOpSimpl(SsrSimpl)
  /// generation of eqn
  IOpEqGen(@engine.Tactic[Unit])
  IOpNoop
}

///|
/// [ssriops]
pub type Ssriops = @list.List[Ssriop]

///|
/// [Name.print]
fn ssrip_pr_name(n : @kernel.Name) -> @lib.Pp {
  match n {
    Anonymous => @lib.str("_")
    Name(id) => @lib.str(id)
  }
}

///|
/// [pr_ipatop]
fn ssrip_pr_ipatop(op : Ssriop) -> @lib.Pp raise {
  match op {
    IOpId(id) => @lib.str(id)
    IOpDrop => @lib.str("_")
    IOpTemporay => @lib.str("+")
    IOpInaccessible(None) => @lib.str("?")
    IOpInaccessible(Some(s)) => @lib.str("?«" + s + "»")
    IOpInaccessibleAll => @lib.str("*")
    IOpAbstractVars(l) =>
      @lib.str("[:" + l.to_array().join(" ") + "]")
    IOpFastNondep => @lib.str(">")
    IOpInj(l) => @lib.str("[=") + ssrip_ppl(l) + @lib.str("]")
    IOpDispatchBlock(b) => @lib.str("(") + pr_block(b) + @lib.str(")")
    IOpDispatchBranches(l) => @lib.str("(") + ssrip_ppl(l) + @lib.str(")")
    IOpCaseBlock(b) => @lib.str("[") + pr_block(b) + @lib.str("]")
    IOpCaseBranches(l) => @lib.str("[") + ssrip_ppl(l) + @lib.str("]")
    IOpRewrite(occ, dir) => pr_occ(occ) + pr_dir(dir)
    IOpView(None, vs) =>
      pr_list(@lib.mt, c => @lib.str("/") + pr_ast_closure_term(c), vs)
    IOpView(Some(cl), vs) =>
      pr_clear(@lib.spc, cl) +
      pr_list(@lib.mt, c => @lib.str("/") + pr_ast_closure_term(c), vs)
    IOpClear(clmust, clmay) =>
      pr_clear(@lib.spc, clmust) +
      (match clmay {
        Some(cl) =>
          @lib.str("(try ") +
          pr_clear(@lib.spc, @list.List([cl])) +
          @lib.str(")")
        None => @lib.mt()
      })
    IOpSimpl(s) => pr_simpl(s)
    IOpEqGen(_) => @lib.str("E:")
    IOpNoop => @lib.str("-")
  }
}

///|
/// [ppl]
fn ssrip_ppl(x : @list.List[Ssriops]) -> @lib.Pp raise {
  pr_list(() => @lib.str("|"), l => pr_list(@lib.spc, ssrip_pr_ipatop, l), x)
}

// IpatMachine.State ------------------------------------------------------

///|
/// [delayed_gen]
priv struct SsripDelayedGen {
  /// Temporary name
  tmp_id : String
  /// Old name
  orig_name : @kernel.Name
}

///|
/// [istate]
priv struct SsripIstate {
  /// Delayed clear
  to_clear : @list.List[String]
  /// Temporary intros, to be generalized back
  to_generalize : @list.List[SsripDelayedGen]
  /// The type of the inductive constructor corresponding to the current
  /// proof branch: name seeds are taken from that in an intro block
  name_seed : @list.List[@kernel.Name]?
}

///|
/// [empty_state]
let ssrip_empty_state : SsripIstate = {
  to_clear: @list.List([]),
  to_generalize: @list.List([]),
  name_seed: None,
}

///|
/// [include Ssrcommon.MakeState(struct type state = istate let init =
/// empty_state let name = "ssripats" end)] (declares the [StateStore]
/// field "ssripats"; registered at initialisation, see init_order.mbt).
let ssrip_state : MakeState[SsripIstate] = make_state({
  init: ssrip_empty_state,
  name: "ssripats",
})

///|
/// [print_name_seed env sigma]
fn ssrip_print_name_seed(
  _env : @kernel.Env,
  _sigma : @engine.EvarMap,
  s : @list.List[@kernel.Name]?,
) -> @lib.Pp {
  match s {
    None => @lib.str("-")
    Some(nl) => nl.fold(init=@lib.mt(), (acc, n) => acc + ssrip_pr_name(n))
  }
}

///|
/// [print_delayed_gen]
fn ssrip_print_delayed_gen(g : SsripDelayedGen) -> @lib.Pp {
  @lib.str(g.tmp_id) + @lib.str("->") + ssrip_pr_name(g.orig_name)
}

///|
/// [isPRINT g]
fn ssrip_is_print(g : @engine.Goal) -> @lib.Pp {
  let env = g.env()
  let sigma = g.sigma()
  let state = ssrip_state.get(g)
  @lib.str("{{ to_clear: ") +
  pr_list(@lib.spc, @lib.str, state.to_clear) +
  @lib.spc() +
  @lib.str("to_generalize: ") +
  pr_list(@lib.spc, ssrip_print_delayed_gen, state.to_generalize) +
  @lib.spc() +
  @lib.str("name_seed: ") +
  ssrip_print_name_seed(env, sigma, state.name_seed) +
  @lib.str(" }}")
}

///|
/// [isCLR_PUSH id]
fn ssrip_is_clr_push(id : String) -> @engine.Tactic[Unit] {
  ssrip_state.tcl_get(s => {
    ssrip_state.tcl_set({ ..s, to_clear: s.to_clear.prepend(id) })
  })
}

///|
/// [isCLR_PUSHL more_ids]
fn ssrip_is_clr_pushl(more_ids : @list.List[String]) -> @engine.Tactic[Unit] {
  ssrip_state.tcl_get(s => {
    ssrip_state.tcl_set({ ..s, to_clear: more_ids.concat(s.to_clear) })
  })
}

///|
/// [isCLR_CONSUME]
fn ssrip_is_clr_consume() -> @engine.Tactic[Unit] {
  ssrip_state.tcl_get(s => {
    let ids = s.to_clear
    @engine.tcl_then(
      ssrip_state.tcl_set({ ..s, to_clear: @list.List([]) }),
      @tactics.clear(ids),
    )
  })
}

///|
/// [isGEN_PUSH dg]
fn ssrip_is_gen_push(dg : SsripDelayedGen) -> @engine.Tactic[Unit] {
  ssrip_state.tcl_get(s => {
    ssrip_state.tcl_set({ ..s, to_generalize: s.to_generalize.prepend(dg) })
  })
}

///|
/// [gen_astac id new_name]: generalizes [id] as [new_name].
fn ssrip_gen_astac(id : String, new_name : @kernel.Name) -> @engine.Tactic[Unit] {
  let gen = (
    (None, Some((false, @list.List([])))),
    @ssrmatching.cpattern_of_id(id),
  )
  @engine.tcl_then(gentac(gen), tcl_rename_hd_prod(new_name))
}

///|
/// [isGEN_CONSUME]: performs and resets all delayed generalizations.
fn ssrip_is_gen_consume() -> @engine.Tactic[Unit] {
  ssrip_state.tcl_get(s => {
    let dgs = s.to_generalize
    @engine.tcl_then(
      @engine.tcl_then(
        ssrip_state.tcl_set({ ..s, to_generalize: @list.List([]) }),
        @tactics.tcl_thenlist(
          dgs.map(g => ssrip_gen_astac(g.tmp_id, g.orig_name)),
        ),
      ),
      @tactics.clear(dgs.map(g => g.tmp_id)),
    )
  })
}

///|
/// [isNSEED_SET ty]
fn ssrip_is_nseed_set(ty : @list.List[@kernel.Name]) -> @engine.Tactic[Unit] {
  ssrip_state.tcl_get(s => ssrip_state.tcl_set({ ..s, name_seed: Some(ty) }))
}

///|
/// [isNSEED_CONSUME k]
fn ssrip_is_nseed_consume(
  k : (@list.List[@kernel.Name]?) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  ssrip_state.tcl_get(s => {
    let x = s.name_seed
    let kx = k(x)
    @engine.tcl_then(ssrip_state.tcl_set({ ..s, name_seed: None }), kx)
  })
}

///|
/// [isTICK]: some data may expire.
fn ssrip_is_tick(op : Ssriop) -> @engine.Tactic[Unit] {
  match op {
    IOpSimpl(_) | IOpClear(_, _) => @engine.tcl_unit(())
    _ => ssrip_state.tcl_get(s => ssrip_state.tcl_set({ ..s, name_seed: None }))
  }
}

// IpatMachine ------------------------------------------------------------

// [=> *]

///|
/// [nb_assums]: the number of dependent premises. Warning: unlike
/// [nb_deps_assums], it does not perform reduction.
fn ssrip_nb_assums(
  cur : Int,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> Int {
  match @engine.kind(sigma, t) {
    Prod(_, _, body) => ssrip_nb_assums(cur + 1, env, sigma, body)
    LetIn(_, _, _, t2) => ssrip_nb_assums(cur + 1, env, sigma, t2)
    Cast(t, _, _) => ssrip_nb_assums(cur, env, sigma, t)
    _ => cur
  }
}

///|
/// [intro_anon_all]
fn ssrip_intro_anon_all() -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let g = gl.concl()
    let n = ssrip_nb_assums(0, env, sigma, g)
    @tactics.tcl_do(n, tcl_intro_anon())
  })
}

// [=> >*]

///|
/// [nb_deps_assums]: the number of dependent premises.
fn ssrip_nb_deps_assums(
  cur : Int,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> Int raise {
  let t_ = @pretyping.whd_allnolet(env, sigma, t)
  match @engine.kind(sigma, t_) {
    Prod(_, ty, body) =>
      if @engine.Vars::noccurn(sigma, 1, body) &&
        !@pretyping.is_class_type(env, sigma, ty) {
        cur
      } else {
        ssrip_nb_deps_assums(cur + 1, env, sigma, body)
      }
    LetIn(_, _, _, t2) => ssrip_nb_deps_assums(cur + 1, env, sigma, t2)
    Cast(t, _, _) => ssrip_nb_deps_assums(cur, env, sigma, t)
    _ => cur
  }
}

///|
/// [intro_anon_deps]
fn ssrip_intro_anon_deps() -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let sigma = gl.sigma()
    let g = gl.concl()
    let n = ssrip_nb_deps_assums(0, env, sigma, g)
    @tactics.tcl_do(n, tcl_intro_anon())
  })
}

///|
/// [intro_drop]: behaves like [intro_anon] but registers the id of the
/// introduced assumption for a delayed clear.
fn ssrip_intro_drop() -> @engine.Tactic[Unit] {
  tcl_intro(id=Anon, conclusion=(_orig_name, new_name) => {
    ssrip_is_clr_push(new_name)
  })
}

///|
/// [intro_temp]: behaves like [intro_anon] but registers the id of the
/// introduced assumption for a regeneralization.
fn ssrip_intro_anon_temp() -> @engine.Tactic[Unit] {
  tcl_intro(id=Anon, conclusion=(orig_name, new_name) => {
    ssrip_is_gen_push({ tmp_id: new_name, orig_name })
  })
}

///|
/// [intro_end]: performs the actions that have been delayed.
fn ssrip_intro_end() -> @engine.Tactic[Unit] {
  tcl0g(
    default=(),
    @engine.tcl_then(ssrip_is_clr_consume(), ssrip_is_gen_consume()),
  )
}

// [=> _]

///|
/// [intro_clear ids]
fn ssrip_intro_clear(ids : @list.List[String]) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let fold = (
      acc : (
        @kernel.NamedContextVal,
        @list.List[String],
        @list.List[(String, String)],
      ),
      id : String,
    ) => {
      let (used_ids, clear_ids, ren) = acc
      let new_id = mk_anon_id(id, used_ids)
      let used_ids = used_ids.push(
        ProofVar,
        NLocalAssum(new_id, Relevant, Sort(Prop)),
      )
      (used_ids, clear_ids.prepend(new_id), ren.prepend((id, new_id)))
    }
    let (_, clear_ids, ren) = ids.fold(
      init=(env.named_context_val(), @list.List([]), @list.List([])),
      fold,
    )
    @engine.tcl_then(@tactics.rename_hyp(ren), ssrip_is_clr_pushl(clear_ids))
  })
}

///|
/// [tacCHECK_HYPS_EXIST hyps]
fn ssrip_tac_check_hyps_exist(hyps : @list.List[SsrHyp]) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let ctx = gl.hyps()
    hyps.each(h => check_hyp_exists(ctx, h))
    @engine.tcl_unit(())
  })
}

///|
/// [tacFILTER_HYP_EXIST hyps k]
fn ssrip_tac_filter_hyp_exist(
  hyps : SsrHyp?,
  k : (SsrHyp?) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let ctx = gl.hyps()
    k(
      match hyps {
        None => None
        Some(h) =>
          if test_hyp_exists(ctx, h) && not_section_id(hyp_id(h)) {
            Some(h)
          } else {
            None
          }
      },
    )
  })
}

// [=> []]

///|
/// [tclTHENin t1 t2]: calls [t1] then [t2] on each subgoal passing to [t2]
/// the index of the current subgoal (starting from 0) as well as the
/// number of subgoals.
fn ssrip_tcl_then_in(
  t1 : @engine.Tactic[Unit],
  t2 : (Int, Int) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  @engine.tcl_bind(@engine.tcl_unit(()), _ => {
    let i = Ref(-1)
    @engine.tcl_bind(@engine.tcl_then(t1, @engine.numgoals()), n => {
      @engine.Goal::enter(_ => {
        i.val = i.val + 1
        t2(i.val, n)
      })
    })
  })
}

///|
/// [tclSEED_SUBGOALS seeds tac]: attaches one element of [seeds] to each
/// of the last k goals generated by [tac], where k is the size of [seeds].
fn ssrip_tcl_seed_subgoals(
  seeds : Array[@list.List[@kernel.Name]],
  tac : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  ssrip_tcl_then_in(tac, (i, n) => {
    debug_ssr(() => @lib.str("seeding"))
    // eg [case: (H _ : nat)] generates 3 goals:
    // - 1 for _
    // - 2 for the nat constructors
    let extra_goals = n - seeds.length()
    if i < extra_goals {
      @engine.tcl_unit(())
    } else {
      ssrip_is_nseed_set(ssrip_array_get(seeds, i - extra_goals))
    }
  })
}

///|
/// [a.(i)]: raises [Invalid_argument "index out of bounds"] as OCaml.
fn[A] ssrip_array_get(a : Array[A], i : Int) -> A raise {
  if i < 0 || i >= a.length() {
    raise @clib.InvalidArgument("index out of bounds")
  }
  a[i]
}

///|
/// [tac_case t]
fn ssrip_tac_case(t : @kernel.Constr) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(_ => {
    @engine.tcl_bind(tac_typeof(t), ty => {
      @engine.tcl_bind(tac_is_injection_case(t, ty~), is_inj => {
        if is_inj {
          perform_injection(t)
        } else {
          @engine.Goal::enter(_ => {
            casetac(t, (seed, k) => {
              match seed {
                None => k
                Some(seed) => ssrip_tcl_seed_subgoals(seed, k)
              }
            })
          })
        }
      })
    })
  })
}

// [=> [^ seed ]]

///|
/// [tac_intro_seed interp_ipats fix]
fn ssrip_tac_intro_seed(
  interp_ipats : (Ssriops) -> @engine.Tactic[Unit],
  fix : IdBlock,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(_ => {
    ssrip_is_nseed_consume(seeds => {
      let seeds = match seeds {
        Some(seeds) => seeds
        None =>
          @lib.user_err(
            @lib.str("Block intro patterns cannot be used with injection."),
          )
      }
      let ipats = seeds.map(n => {
        match n {
          Anonymous => {
            let s = match fix {
              Prefix(id) => id + "?"
              SuffixNum(n) => "?" + n.to_string()
              SuffixId(id) => "?" + id
            }
            IOpInaccessible(Some(s))
          }
          Name(id) => {
            let s = match fix {
              Prefix(fix) => fix + id
              SuffixNum(n) => id + n.to_string()
              SuffixId(fix) => id + fix
            }
            IOpId(s)
          }
        }
      })
      interp_ipats(ipats)
    })
  })
}

// [=> [: id]]

///|
/// The counter of [mk_abstract_id] (the summary reference
/// [SSR:abstractid], registered at initialisation, see init_order.mbt).
let ssrip_abstract_id : Ref[Int] = @library.Summary::ref_(
  name="SSR:abstractid",
  0,
)

///|
/// [mk_abstract_id env sigma]: a fresh natural number (as a term).
fn ssrip_mk_abstract_id(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let (sigma, zero) = @engine.fresh_global_e(
    env,
    sigma,
    @library.lib_ref("num.nat.O"),
  )
  let (sigma, succ) = @engine.fresh_global_e(
    env,
    sigma,
    @library.lib_ref("num.nat.S"),
  )
  fn nat_of_n(n : Int) -> @kernel.Constr {
    if n == 0 {
      zero
    } else {
      @engine.mk_app_e(succ, [nat_of_n(n - 1)])
    }
  }

  ssrip_abstract_id.val = ssrip_abstract_id.val + 1
  (sigma, nat_of_n(ssrip_abstract_id.val))
}

///|
/// [tclMK_ABSTRACT_VAR id]
fn ssrip_tcl_mk_abstract_var(id : String) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let env = gl.env()
    let concl = gl.concl()
    let step = (ablock : @kernel.Constr, abstract_ : @kernel.Constr) => {
      (sigma : @engine.EvarMap) => {
        let (sigma, (abstract_proof, abstract_ty)) = {
          let (sigma, (ty, _)) = @engine.new_type_evar(
            env,
            sigma,
            @engine.univ_flexible_alg,
          )
          let (sigma, lock) = @engine.new_evar(env, sigma, ablock)
          let (sigma, abstract_id) = ssrip_mk_abstract_id(env, sigma)
          let abstract_ty = @engine.mk_app_e(abstract_, [ty, abstract_id, lock])
          let (sigma, m) = @engine.new_evar(env, sigma, abstract_ty)
          (sigma, (m, abstract_ty))
        }
        let (sigma, kont) = {
          let rd : @kernel.RelDecl = LocalAssum(
            @kernel.BinderAnnot::make(Name(id), Relevant),
            abstract_ty,
          )
          @engine.new_evar(@engine.push_rel(rd, env), sigma, concl)
        }
        let term = @engine.mk_app_e(
          @engine.mk_lambda(
            @kernel.BinderAnnot::make(Name(id), Relevant),
            abstract_ty,
            kont,
          ),
          [abstract_proof],
        )
        let (sigma, _) = @pretyping.type_of(env, sigma, term)
        (sigma, term)
      }
    }
    @engine.tcl_bind(tac_mk_ssr_const("abstract_lock"), ablock => {
      @engine.tcl_bind(tac_mk_ssr_const("abstract"), abstract_ => {
        @engine.tcl_then(
          @tactics.refine(typecheck=false, step(ablock, abstract_)),
          @engine.tcl_focus(1, 3, @engine.shelve()),
        )
      })
    })
  })
}

///|
/// [tclMK_ABSTRACT_VARS ids]
fn ssrip_tcl_mk_abstract_vars(ids : @list.List[String]) -> @engine.Tactic[Unit] {
  ids
  .rev()
  .fold(init=@engine.tcl_unit(()), (tac, id) => {
    @tactics.tcl_thenfirst(ssrip_tcl_mk_abstract_var(id), tac)
  })
}

// Debugging

///|
/// [tclLOG p t]
fn[A] ssrip_tcl_log(
  p : Ssriop,
  t : (Ssriop) -> @engine.Tactic[A],
) -> @engine.Tactic[A] {
  let tp = t(p)
  @engine.tcl_bind(
    @engine.tcl_then(
      @engine.tcl_then(
        @engine.tcl_bind(@engine.tcl_unit(()), _ => {
          debug_ssr(() => @lib.str("exec: ") + ssrip_pr_ipatop(p))
          @engine.tcl_unit(())
        }),
        @engine.Goal::enter(g => {
          debug_ssr(() => {
            @lib.str(" on state:") +
            @lib.spc() +
            ssrip_is_print(g) +
            @lib.str(" goal:") +
            @lib.spc() +
            @printing.debug_pr_goal(g)
          })
          @engine.tcl_unit(())
        }),
      ),
      tp,
    ),
    ret => {
      @engine.tcl_bind(
        @engine.Goal::enter(g => {
          debug_ssr(() => @lib.str("done: ") + ssrip_is_print(g))
          @engine.tcl_unit(())
        }),
        _ => @engine.tcl_unit(ret),
      )
    },
  )
}

///|
/// [notTAC]
fn ssrip_not_tac() -> @engine.Tactic[Bool] {
  @engine.tcl_unit(false)
}

///|
/// The warning [duplicate-clear] (registered at initialisation, see
/// init_order.mbt).
let ssrip_duplicate_clear : @lib.WarnMsg[String] = @lib.CWarnings::create(
  name="duplicate-clear",
  category=@lib.CoreCategories::ssr(),
  id => {
    @lib.str("Duplicate clear of") +
    @lib.spc() +
    @lib.str(id) +
    @lib.str(".") +
    @lib.spc() +
    @lib.str("Use {}") +
    @lib.str(id) +
    @lib.spc() +
    @lib.str("instead of {") +
    @lib.str(id) +
    @lib.str("}") +
    @lib.str(id)
  },
)

///|
/// [CList.intersect Id.equal l1 l2]
fn ssrip_list_intersect(
  l1 : @list.List[String],
  l2 : @list.List[String],
) -> @list.List[String] {
  l1.filter(x => l2.contains(x))
}

///|
/// [CList.union Id.equal l1 l2]
fn ssrip_list_union(
  l1 : @list.List[String],
  l2 : @list.List[String],
) -> @list.List[String] {
  match l1 {
    Empty => l2
    More(a, tail=l) =>
      if l2.contains(a) {
        ssrip_list_union(l, l2)
      } else {
        ssrip_list_union(l, l2).prepend(a)
      }
  }
}

///|
/// [ipat_tac1 ipat]: returns true if it was a tactic (eg /ltac:tactic).
fn ssrip_ipat_tac1(ipat : Ssriop) -> @engine.Tactic[Bool] {
  match ipat {
    IOpView(glued_clear, l) => {
      let (clear_if_id, extra_clear) = match glued_clear {
        None => (false, @list.List([]))
        Some(x) => (true, x.map(hyp_id))
      }
      tcl_ipat_views(
        views=l,
        clear_if_id~,
        conclusion=clr => {
          let inter = ssrip_list_intersect(clr, extra_clear)
          inter.each(id => ssrip_duplicate_clear.warn(id))
          let cl = ssrip_list_union(clr, extra_clear)
          ssrip_intro_clear(cl)
        },
      )
    }
    IOpDispatchBranches(ipatss) =>
      @engine.tcl_then(
        @engine.tcl_dispatch(ipatss.map(ssrip_ipat_tac)),
        ssrip_not_tac(),
      )
    IOpDispatchBlock(id_block) =>
      @engine.tcl_then(
        ssrip_tac_intro_seed(ssrip_ipat_tac, id_block),
        ssrip_not_tac(),
      )
    IOpCaseBlock(id_block) =>
      @engine.tcl_then(
        @engine.tcl_then(
          tcl_withtop(t => ssrip_tac_case(t)),
          ssrip_tac_intro_seed(ssrip_ipat_tac, id_block),
        ),
        ssrip_not_tac(),
      )
    IOpCaseBranches(ipatss) =>
      @engine.tcl_then(
        ssrip_tcl_iorpat(tcl_withtop(t => ssrip_tac_case(t)), ipatss),
        ssrip_not_tac(),
      )
    IOpId(id) => @engine.tcl_then(tcl_intro_id(id), ssrip_not_tac())
    IOpFastNondep => @engine.tcl_then(ssrip_intro_anon_deps(), ssrip_not_tac())
    IOpDrop => @engine.tcl_then(ssrip_intro_drop(), ssrip_not_tac())
    IOpInaccessible(seed) =>
      @engine.tcl_then(tcl_intro_anon(seed?), ssrip_not_tac())
    IOpInaccessibleAll =>
      @engine.tcl_then(ssrip_intro_anon_all(), ssrip_not_tac())
    IOpTemporay => @engine.tcl_then(ssrip_intro_anon_temp(), ssrip_not_tac())
    IOpSimpl(Nop) => abort("Ssripats.ipat_tac1: IOpSimpl Nop")
    IOpInj(ipatss) =>
      @engine.tcl_then(
        ssrip_tcl_iorpat(tcl_withtop(t => perform_injection(t)), ipatss),
        ssrip_not_tac(),
      )
    IOpClear(must, may) =>
      @engine.tcl_then(
        @engine.tcl_then(
          ssrip_tac_check_hyps_exist(must),
          ssrip_tac_filter_hyp_exist(may, may => {
            let must = must.map(hyp_id)
            let cl = match may {
              None => must
              Some(SsrHyp((_, id))) =>
                if must.contains(id) {
                  ssrip_duplicate_clear.warn(id)
                  must
                } else {
                  must.prepend(id)
                }
            }
            ssrip_intro_clear(cl)
          }),
        ),
        ssrip_not_tac(),
      )
    IOpSimpl(x) => @engine.tcl_then(simpltac(x), ssrip_not_tac())
    IOpRewrite(occ, dir) =>
      @engine.tcl_then(
        tcl_withtop(x => ipat_rewrite(occ, dir, x)),
        ssrip_not_tac(),
      )
    IOpAbstractVars(ids) =>
      @engine.tcl_then(ssrip_tcl_mk_abstract_vars(ids), ssrip_not_tac())
    IOpEqGen(t) => @engine.tcl_then(t, ssrip_not_tac())
    IOpNoop => ssrip_not_tac()
  }
}

///|
/// [ipat_tac pl]
fn ssrip_ipat_tac(pl : Ssriops) -> @engine.Tactic[Unit] {
  match pl {
    Empty => @engine.tcl_unit(())
    More(pat, tail=pl) =>
      @engine.tcl_bind(
        tcl0g(default=false, ssrip_tcl_log(pat, ssrip_ipat_tac1)),
        was_tac => {
          @engine.tcl_bind(ssrip_is_tick(pat), _ => {
            // drops expired seeds
            if was_tac {
              // exception
              let (ip_before, case, ip_after) = ssrip_split_at_first_case(pl)
              let case = ssrip_ssr_exception(true, case)
              let case = ssrip_option_to_list(case)
              ssrip_ipat_tac(ip_before.concat(case).concat(ip_after))
            } else {
              ssrip_ipat_tac(pl)
            }
          })
        },
      )
  }
}

///|
/// [tclIORPAT tac]
fn ssrip_tcl_iorpat(
  tac : @engine.Tactic[Unit],
  p : @list.List[Ssriops],
) -> @engine.Tactic[Unit] {
  match p {
    More(Empty, tail=Empty) => tac
    p => @tactics.tcl_thens(tac, p.map(ssrip_ipat_tac))
  }
}

///|
/// [ssr_exception is_on]
fn ssrip_ssr_exception(is_on : Bool, x : Ssriop?) -> Ssriop? {
  match x {
    Some(IOpCaseBranches(More(Empty, tail=Empty))) if is_on => Some(IOpNoop)
    Some(IOpCaseBranches(l)) if is_on => Some(IOpDispatchBranches(l))
    Some(IOpCaseBlock(s)) if is_on => Some(IOpDispatchBlock(s))
    x => x
  }
}

///|
/// [option_to_list]
fn[A] ssrip_option_to_list(x : A?) -> @list.List[A] {
  match x {
    None => @list.List([])
    Some(x) => @list.List([x])
  }
}

///|
/// [split_at_first_case ipats]
fn ssrip_split_at_first_case(ipats : Ssriops) -> (Ssriops, Ssriop?, Ssriops) {
  ssrip_split_loop(@list.List([]), ipats)
}

///|
/// [split_at_first_case]'s [loop]
fn ssrip_split_loop(
  acc : Ssriops,
  ipats : Ssriops,
) -> (Ssriops, Ssriop?, Ssriops) {
  match ipats {
    More(IOpSimpl(_) | IOpClear(_, _) as x, tail=rest) =>
      ssrip_split_loop(acc.prepend(x), rest)
    More(
      IOpCaseBlock(_)
      | IOpCaseBranches(_)
      | IOpDispatchBlock(_)
      | IOpDispatchBranches(_) as x,
      tail=xs
    ) => (acc.rev(), Some(x), xs)
    pats => (acc.rev(), None, pats)
  }
}

///|
/// [tclCompileIPats]'s [elab]: a simple pass doing [{x}/v] -> [/v{x}].
fn ssrip_elab(l : SsrIpats) -> Ssriops {
  match l {
    More(IPatClear(cl), tail=More(IPatView(v), tail=rest)) =>
      ssrip_elab(rest).prepend(IOpView(Some(cl), v))
    More(IPatClear(cl), tail=More(IPatId(id), tail=rest)) =>
      ssrip_elab(rest)
      .prepend(IOpId(id))
      .prepend(IOpClear(cl, Some(SsrHyp((None, id)))))
    // boring code
    Empty => @list.List([])
    More(IPatId(id), tail=rest) => ssrip_elab(rest).prepend(IOpId(id))
    More(IPatAnon(One(hint)), tail=rest) =>
      ssrip_elab(rest).prepend(IOpInaccessible(hint))
    More(IPatAnon(Drop), tail=rest) => ssrip_elab(rest).prepend(IOpDrop)
    More(IPatAnon(All), tail=rest) =>
      ssrip_elab(rest).prepend(IOpInaccessibleAll)
    More(IPatAnon(Temporary), tail=rest) =>
      ssrip_elab(rest).prepend(IOpTemporay)
    More(IPatAbstractVars(vs), tail=rest) =>
      ssrip_elab(rest).prepend(IOpAbstractVars(vs))
    More(IPatFastNondep, tail=rest) => ssrip_elab(rest).prepend(IOpFastNondep)
    More(IPatInj(pats), tail=rest) =>
      ssrip_elab(rest).prepend(IOpInj(pats.map(ssrip_elab)))
    More(IPatRewrite(occ, dir), tail=rest) =>
      ssrip_elab(rest).prepend(IOpRewrite(occ, dir))
    More(IPatView(vs), tail=rest) =>
      ssrip_elab(rest).prepend(IOpView(None, vs))
    More(IPatSimpl(s), tail=rest) => ssrip_elab(rest).prepend(IOpSimpl(s))
    More(IPatClear(cl), tail=rest) =>
      ssrip_elab(rest).prepend(IOpClear(cl, None))
    More(IPatCase(Block(seed)), tail=rest) =>
      ssrip_elab(rest).prepend(IOpCaseBlock(seed))
    More(IPatCase(Regular(bs)), tail=rest) =>
      ssrip_elab(rest).prepend(IOpCaseBranches(bs.map(ssrip_elab)))
    More(IPatDispatch(Block(seed)), tail=rest) =>
      ssrip_elab(rest).prepend(IOpDispatchBlock(seed))
    More(IPatDispatch(Regular(bs)), tail=rest) =>
      ssrip_elab(rest).prepend(IOpDispatchBranches(bs.map(ssrip_elab)))
    More(IPatNoop, tail=rest) => ssrip_elab(rest).prepend(IOpNoop)
  }
}

///|
/// [tclCompileIPats ipats]: compiles intro patterns to atomic operations
/// (printing the input and the output when the debug flag "ssreflect" is
/// set).
pub fn tcl_compile_ipats(l : SsrIpats) -> Ssriops raise {
  debug_ssr(() => {
    @lib.str("tclCompileIPats input: ") + pr_list(@lib.spc, pr_ipat, l)
  })
  let ops = ssrip_elab(l)
  debug_ssr(() => {
    @lib.str("tclCompileIPats output: ") +
    pr_list(@lib.spc, ssrip_pr_ipatop, ops)
  })
  ops
}

///|
/// [IpatMachine.main ?eqtac ~first_case_is_dispatch iops]: the [=>]
/// tactical. [eqtac] is a tactic to be eventually run after the first
/// [..] block; [first_case_is_dispatch] is the ssr exception to elim: and
/// case:.
fn ssrip_main(
  eqtac? : @engine.Tactic[Unit],
  first_case_is_dispatch~ : Bool,
  iops : Ssriops,
) -> @engine.Tactic[Unit] {
  let (ip_before, case, ip_after) = ssrip_split_at_first_case(iops)
  let case = ssrip_ssr_exception(first_case_is_dispatch, case)
  let case = ssrip_option_to_list(case)
  let eqtac = ssrip_option_to_list(eqtac.map(x => IOpEqGen(x)))
  let ipats = ip_before.concat(case).concat(eqtac).concat(ip_after)
  tcl0g(default=(), @engine.tcl_then(ssrip_ipat_tac(ipats), ssrip_intro_end()))
}

///|
/// [tclIPAT_EQ eqtac ip]
fn ssrip_tcl_ipat_eq(
  eqtac : @engine.Tactic[Unit],
  ip : SsrIpats,
) -> @engine.Tactic[Unit] raise {
  debug_ssr(() => @lib.str("ipat@run: ") + pr_ipats(ip))
  ssrip_main(eqtac~, first_case_is_dispatch=true, tcl_compile_ipats(ip))
}

///|
/// [tclIPATssr ip]: the [=>] tactical with the SSR exception (the first
/// case is a dispatch).
pub fn tcl_ipat_ssr(ip : SsrIpats) -> @engine.Tactic[Unit] raise {
  debug_ssr(() => @lib.str("ipat@run: ") + pr_ipats(ip))
  ssrip_main(first_case_is_dispatch=true, tcl_compile_ipats(ip))
}

///|
/// [tclIPAT ip]: the [=>] tactical.
pub fn tcl_ipat(ip : Ssriops) -> @engine.Tactic[Unit] {
  ssrip_main(first_case_is_dispatch=false, ip)
}
