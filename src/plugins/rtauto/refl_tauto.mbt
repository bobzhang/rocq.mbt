// Port of plugins/rtauto/refl_tauto.ml (+ refl_tauto.mli): the rtauto
// tactic: reification of the goal and of the propositional hypotheses into
// a [Proof_search.form], proof search, and construction of the reflexive
// proof term [Reflect env formula proof hyp1 .. hypn] from the constants
// that Stdlib's rtauto/Bintree.v and rtauto/Rtauto.v register.
//
// Deviations:
// - The module [Search] is the functions [search_msg_with_position],
//   [search_push], [search_depth_first] (whose local mutually recursive
//   functions [explore] / [explore_many] are the top-level
//   [search_explore] / [search_explore_many]); its [position] is
//   [@list.List[Int]]. [Not_found] (raised by the search when no proof is
//   found) is [@clib.NotFound].
// - The constants ([l_xI], [l_Atom], [l_Reflect], ...; [gen_constant n]
//   is [fun () -> ...] upstream) are functions of no argument; [li_False],
//   [li_and], [li_or] return the inductive of the registered reference
//   ([Constr.destInd] raises [@kernel.DestKO] if it is not one; only its
//   first component is used upstream). [Environ.QInd.equal] is structural
//   equality (names have no user / canonical pair in this port).
// - OCaml evaluates the components of tuples and the elements of arrays
//   right to left: in [build_pos], [build_form], [build_proof], [build_env]
//   and the main term, the arguments are built before the head constant,
//   and the last argument first, so that the first [Rocqlib.lib_ref] that
//   fails (an unregistered reference) is the one OCaml reports first.
// - [System.get_time] / [System.fmt_time_difference] are
//   [@vernac.system_get_time] / [@vernac.system_fmt_time_difference]
//   (real time only, see src/vernac/vernac_control.mbt).
// - The options "Rtauto Verbose" and "Rtauto Check"
//   ([declare_bool_option_and_ref] on constant keys, which cannot fail) are
//   the top-level [let]s [rtauto_verbose] / [rtauto_check] (kept alive in
//   init_order.mbt); [verbose ()] / [check ()] read them.
// - [rtauto_tac], a module-level tactic upstream, is a function of no
//   argument. [EConstr.Unsafe.to_constr] / [EConstr.of_constr] are the
//   identity (EConstr and Constr are one type in this port); the
//   [Id.t binder_annot] of [make_hyps] is the pair (identifier,
//   relevance).

// module Search

///|
/// [Search.msg_with_position p s]
fn search_msg_with_position(p : @list.List[Int32], s : State) -> Unit {
  match p {
    Empty => ()
    More(_, tail=_) => {
      let pp = pp(s)
      @lib.Feedback::msg_debug(@lib.h(search_pp_rec(p)) + pp)
    }
  }
}

///|
/// [pp_rec] (local to [Search.msg_with_position])
fn search_pp_rec(p : @list.List[Int32]) -> @lib.Pp {
  match p {
    Empty => @lib.mt()
    More(i, tail=Empty) => @lib.int(i)
    More(i, tail=l) => search_pp_rec(l) + @lib.str(".") + @lib.int(i)
  }
}

///|
/// [Search.push i p]
fn search_push(i : Int32, p : @list.List[Int32]) -> @list.List[Int32] {
  match p {
    Empty => @list.List([])
    More(_, tail=_) => p.prepend(i)
  }
}

///|
/// [explore p s] (local to [Search.depth_first])
fn search_explore(p : @list.List[Int32], s : State) -> State raise {
  search_msg_with_position(p, s)
  if success(s) {
    s
  } else {
    search_explore_many(1, p, branching(s))
  }
}

///|
/// [explore_many i p l] (local to [Search.depth_first])
fn search_explore_many(
  i : Int32,
  p : @list.List[Int32],
  l : @list.List[State],
) -> State raise {
  match l {
    Empty => raise @clib.NotFound
    More(s, tail=Empty) => search_explore(search_push(i, p), s)
    More(s, tail=l) =>
      search_explore(search_push(i, p), s) catch {
        @clib.NotFound => search_explore_many(i + 1, p, l)
        e => raise e
      }
  }
}

///|
/// [Search.depth_first ?debug s]: depth-first search of a successful state
/// from [s]; raises [@clib.NotFound] if there is none. With [debug], each
/// visited state is printed with its position.
fn search_depth_first(debug~ : Bool = false, s : State) -> State raise {
  let pos = if debug { @list.List([1]) } else { @list.List([]) }
  search_explore(pos, s)
}

///|
/// [force count lazc ()]
fn force(
  count : Ref[Int32],
  lazc : () -> @kernel.Constr raise,
) -> @kernel.Constr raise {
  count.val = count.val + 1
  lazc()
}

///|
let step_count : Ref[Int32] = Ref(0)

///|
let node_count : Ref[Int32] = Ref(0)

///|
/// [Constr.destInd]
fn rtauto_dest_ind(
  c : @kernel.Constr,
) -> @kernel.Inductive raise @kernel.DestKO {
  match c {
    Ind(ind, _) => ind
    _ => raise @kernel.DestKO
  }
}

///|
/// [fst (li_False ())]
fn li_false() -> @kernel.Inductive raise {
  rtauto_dest_ind(
    @engine.constr_of_monomorphic_global(
      @library.Global::env(),
      @library.lib_ref("core.False.type"),
    ),
  )
}

///|
/// [fst (li_and ())]
fn li_and() -> @kernel.Inductive raise {
  rtauto_dest_ind(
    @engine.constr_of_monomorphic_global(
      @library.Global::env(),
      @library.lib_ref("core.and.type"),
    ),
  )
}

///|
/// [fst (li_or ())]
fn li_or() -> @kernel.Inductive raise {
  rtauto_dest_ind(
    @engine.constr_of_monomorphic_global(
      @library.Global::env(),
      @library.lib_ref("core.or.type"),
    ),
  )
}

///|
/// [gen_constant n ()]
fn gen_constant(n : String) -> @kernel.Constr raise {
  @engine.constr_of_monomorphic_global(
    @library.Global::env(),
    @library.lib_ref(n),
  )
}

///|
fn l_xI() -> @kernel.Constr raise {
  gen_constant("num.pos.xI")
}

///|
fn l_xO() -> @kernel.Constr raise {
  gen_constant("num.pos.xO")
}

///|
fn l_xH() -> @kernel.Constr raise {
  gen_constant("num.pos.xH")
}

///|
fn l_empty() -> @kernel.Constr raise {
  gen_constant("plugins.rtauto.empty")
}

///|
fn l_push() -> @kernel.Constr raise {
  gen_constant("plugins.rtauto.push")
}

///|
fn l_Reflect() -> @kernel.Constr raise {
  gen_constant("plugins.rtauto.Reflect")
}

///|
fn l_Atom() -> @kernel.Constr raise {
  gen_constant("plugins.rtauto.Atom")
}

///|
fn l_Arrow() -> @kernel.Constr raise {
  gen_constant("plugins.rtauto.Arrow")
}

///|
fn l_Bot() -> @kernel.Constr raise {
  gen_constant("plugins.rtauto.Bot")
}

///|
fn l_Conjunct() -> @kernel.Constr raise {
  gen_constant("plugins.rtauto.Conjunct")
}

///|
fn l_Disjunct() -> @kernel.Constr raise {
  gen_constant("plugins.rtauto.Disjunct")
}

///|
fn l_Ax() -> @kernel.Constr raise {
  gen_constant("plugins.rtauto.Ax")
}

///|
fn l_I_Arrow() -> @kernel.Constr raise {
  gen_constant("plugins.rtauto.I_Arrow")
}

///|
fn l_E_Arrow() -> @kernel.Constr raise {
  gen_constant("plugins.rtauto.E_Arrow")
}

///|
fn l_D_Arrow() -> @kernel.Constr raise {
  gen_constant("plugins.rtauto.D_Arrow")
}

///|
fn l_E_False() -> @kernel.Constr raise {
  gen_constant("plugins.rtauto.E_False")
}

///|
fn l_I_And() -> @kernel.Constr raise {
  gen_constant("plugins.rtauto.I_And")
}

///|
fn l_E_And() -> @kernel.Constr raise {
  gen_constant("plugins.rtauto.E_And")
}

///|
fn l_D_And() -> @kernel.Constr raise {
  gen_constant("plugins.rtauto.D_And")
}

///|
fn l_I_Or_l() -> @kernel.Constr raise {
  gen_constant("plugins.rtauto.I_Or_l")
}

///|
fn l_I_Or_r() -> @kernel.Constr raise {
  gen_constant("plugins.rtauto.I_Or_r")
}

///|
fn l_E_Or() -> @kernel.Constr raise {
  gen_constant("plugins.rtauto.E_Or")
}

///|
fn l_D_Or() -> @kernel.Constr raise {
  gen_constant("plugins.rtauto.D_Or")
}

///|
/// [special_whd env sigma c]
fn special_whd(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  @pretyping.clos_whd_flags(@kernel.red_all, env, sigma, c)
}

///|
/// [special_nf env sigma c]
fn special_nf(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr raise {
  @pretyping.clos_norm_flags(@kernel.red_betaiotazeta, env, sigma, c)
}

///|
/// [atom_env]: the atoms met so far, numbered from 1.
pub(all) struct AtomEnv {
  mut next : Int32
  mut env : @list.List[(@kernel.Constr, Int32)]
}

///|
/// [make_atom atom_env term]
fn make_atom(atom_env : AtomEnv, term : @kernel.Constr) -> Form {
  match atom_env.env.find(ti => @kernel.eq_constr(term, ti.0)) {
    Some((_, i)) => Atom(i)
    None => {
      let i = atom_env.next
      atom_env.env = atom_env.env.prepend((term, i))
      atom_env.next = i + 1
      Atom(i)
    }
  }
}

///|
/// [Sorts.Quality.is_qprop]
fn rtauto_is_qprop(q : @kernel.Quality) -> Bool {
  q is QConstant(QProp)
}

///|
/// [make_form env sigma atom_env term]: the reification of the
/// proposition [term].
pub fn make_form(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  atom_env : AtomEnv,
  term : @kernel.Constr,
) -> Form raise {
  let normalize = c => special_nf(env, sigma, c)
  let cciterm = special_whd(env, sigma, term)
  match @engine.kind(sigma, cciterm) {
    Prod(_, a, b) =>
      if @engine.Vars::noccurn(sigma, 1, b) &&
        rtauto_is_qprop(@pretyping.get_sort_quality_of(env, sigma, a)) {
        let fa = make_form(env, sigma, atom_env, a)
        let fb = make_form(env, sigma, atom_env, b)
        Arrow(fa, fb)
      } else {
        make_atom(atom_env, normalize(term))
      }
    Cast(a, _, _) => make_form(env, sigma, atom_env, a)
    Ind(ind, _) =>
      if ind == li_false() {
        Bot
      } else {
        make_atom(atom_env, normalize(term))
      }
    App(hd, argv) if argv.length() == 2 =>
      try {
        let (ind, _) = @engine.dest_ind(sigma, hd)
        if ind == li_and() {
          let fa = make_form(env, sigma, atom_env, argv[0])
          let fb = make_form(env, sigma, atom_env, argv[1])
          Conjunct(fa, fb)
        } else if ind == li_or() {
          let fa = make_form(env, sigma, atom_env, argv[0])
          let fb = make_form(env, sigma, atom_env, argv[1])
          Disjunct(fa, fb)
        } else {
          make_atom(atom_env, normalize(term))
        }
      } catch {
        @kernel.DestKO => make_atom(atom_env, normalize(term))
        e => raise e
      }
    _ => make_atom(atom_env, normalize(term))
  }
}

///|
/// [make_hyps env sigma atom_env lenv hyps]: the reification of the
/// propositional hypotheses of [hyps] (a named context, the most recent
/// declaration first) on which nothing in [lenv] (nor in a later
/// declaration) depends.
pub fn make_hyps(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  atom_env : AtomEnv,
  lenv : @list.List[@kernel.Constr],
  hyps : @list.List[@kernel.NamedDecl],
) -> @list.List[((String, @kernel.Relevance), Form)] raise {
  match hyps {
    Empty => @list.List([])
    More(NLocalDef(_, _, body, typ), tail=rest) =>
      make_hyps(env, sigma, atom_env, lenv.prepend(body).prepend(typ), rest)
    More(NLocalAssum(id, r, typ), tail=rest) => {
      let hrec = make_hyps(env, sigma, atom_env, lenv.prepend(typ), rest)
      if lenv.any(c => @engine.local_occur_var(sigma, id, c)) ||
        !rtauto_is_qprop(@pretyping.get_sort_quality_of(env, sigma, typ)) {
        hrec
      } else {
        hrec.prepend(((id, r), make_form(env, sigma, atom_env, typ)))
      }
    }
  }
}

///|
/// [build_pos n]: the binary positive number [n].
fn build_pos(n : Int32) -> @kernel.Constr raise {
  if n <= 1 {
    force(node_count, l_xH)
  } else if (n & 1) == 0 {
    let arg = build_pos(n >> 1)
    @kernel.mk_app(force(node_count, l_xO), [arg])
  } else {
    let arg = build_pos(n >> 1)
    @kernel.mk_app(force(node_count, l_xI), [arg])
  }
}

///|
/// [build_form f]
fn build_form(f : Form) -> @kernel.Constr raise {
  match f {
    Atom(n) => {
      let a = build_pos(n)
      @kernel.mk_app(force(node_count, l_Atom), [a])
    }
    Arrow(f1, f2) => {
      let b = build_form(f2)
      let a = build_form(f1)
      @kernel.mk_app(force(node_count, l_Arrow), [a, b])
    }
    Bot => force(node_count, l_Bot)
    Conjunct(f1, f2) => {
      let b = build_form(f2)
      let a = build_form(f1)
      @kernel.mk_app(force(node_count, l_Conjunct), [a, b])
    }
    Disjunct(f1, f2) => {
      let b = build_form(f2)
      let a = build_form(f1)
      @kernel.mk_app(force(node_count, l_Disjunct), [a, b])
    }
  }
}

///|
/// [decal k pops]
fn decal(k : Int32, pops : @list.List[(Int32, Int32)]) -> Int32 {
  match pops {
    Empty => k
    More((start, delta), tail=rest) =>
      if k > start {
        k - delta
      } else {
        decal(k, rest)
      }
  }
}

///|
/// [add_pop size d pops]
fn add_pop(
  size : Int32,
  d : Int32,
  pops : @list.List[(Int32, Int32)],
) -> @list.List[(Int32, Int32)] {
  match pops {
    Empty => @list.List([(size + d, d)])
    More((_, sum), tail=_) => pops.prepend((size + sum, sum + d))
  }
}

///|
/// [build_proof pops size p]
fn build_proof(
  pops : @list.List[(Int32, Int32)],
  size : Int32,
  p : Proof,
) -> @kernel.Constr raise {
  match p {
    Ax(i) => {
      let a = build_pos(decal(i, pops))
      @kernel.mk_app(force(step_count, l_Ax), [a])
    }
    I_Arrow(p) => {
      let a = build_proof(pops, size + 1, p)
      @kernel.mk_app(force(step_count, l_I_Arrow), [a])
    }
    E_Arrow(i, j, p) => {
      let c = build_proof(pops, size + 1, p)
      let b = build_pos(decal(j, pops))
      let a = build_pos(decal(i, pops))
      @kernel.mk_app(force(step_count, l_E_Arrow), [a, b, c])
    }
    D_Arrow(i, p1, p2) => {
      let c = build_proof(pops, size + 1, p2)
      let b = build_proof(pops, size + 2, p1)
      let a = build_pos(decal(i, pops))
      @kernel.mk_app(force(step_count, l_D_Arrow), [a, b, c])
    }
    E_False(i) => {
      let a = build_pos(decal(i, pops))
      @kernel.mk_app(force(step_count, l_E_False), [a])
    }
    I_And(p1, p2) => {
      let b = build_proof(pops, size, p2)
      let a = build_proof(pops, size, p1)
      @kernel.mk_app(force(step_count, l_I_And), [a, b])
    }
    E_And(i, p) => {
      let b = build_proof(pops, size + 2, p)
      let a = build_pos(decal(i, pops))
      @kernel.mk_app(force(step_count, l_E_And), [a, b])
    }
    D_And(i, p) => {
      let b = build_proof(pops, size + 1, p)
      let a = build_pos(decal(i, pops))
      @kernel.mk_app(force(step_count, l_D_And), [a, b])
    }
    I_Or_l(p) => {
      let a = build_proof(pops, size, p)
      @kernel.mk_app(force(step_count, l_I_Or_l), [a])
    }
    I_Or_r(p) => {
      let a = build_proof(pops, size, p)
      @kernel.mk_app(force(step_count, l_I_Or_r), [a])
    }
    E_Or(i, p1, p2) => {
      let c = build_proof(pops, size + 1, p2)
      let b = build_proof(pops, size + 1, p1)
      let a = build_pos(decal(i, pops))
      @kernel.mk_app(force(step_count, l_E_Or), [a, b, c])
    }
    D_Or(i, p) => {
      let b = build_proof(pops, size + 2, p)
      let a = build_pos(decal(i, pops))
      @kernel.mk_app(force(step_count, l_D_Or), [a, b])
    }
    Pop(d, p) => build_proof(add_pop(size, d, pops), size, p)
  }
}

///|
/// [build_env gamma]: the store of the atoms of [gamma] (atom [i] at
/// index [i]).
fn build_env(gamma : AtomEnv) -> @kernel.Constr raise {
  let e0 = @kernel.mk_app(force(node_count, l_empty), [@kernel.mk_prop])
  gamma.env
  .rev()
  .fold(init=e0, (e, pi) => {
    @kernel.mk_app(force(node_count, l_push), [@kernel.mk_prop, pi.0, e])
  })
}

///|
/// [let { Goptions.get = verbose } = declare_bool_option_and_ref
/// ~key:["Rtauto";"Verbose"] ~value:false ()]
let rtauto_verbose : @library.Getter[Bool] = @library.declare_bool_option_and_ref(
  key=["Rtauto", "Verbose"],
  value=false,
) catch {
  e => abort("Refl_tauto: " + @lib.string_of_ppcmds(@lib.CErrors::print(e)))
}

///|
/// [verbose ()]
fn verbose() -> Bool {
  (rtauto_verbose.get)()
}

///|
/// [let { Goptions.get = check } = declare_bool_option_and_ref
/// ~key:["Rtauto";"Check"] ~value:false ()]
let rtauto_check : @library.Getter[Bool] = @library.declare_bool_option_and_ref(
  key=["Rtauto", "Check"],
  value=false,
) catch {
  e => abort("Refl_tauto: " + @lib.string_of_ppcmds(@lib.CErrors::print(e)))
}

///|
/// [check ()]
fn check() -> Bool {
  (rtauto_check.get)()
}

///|
/// [rtauto_tac]: the rtauto tactic.
pub fn rtauto_tac() -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let hyps = gl.hyps()
    let concl = gl.concl()
    let env = gl.env()
    let sigma = gl.sigma()
    @library.check_required_library(["Stdlib", "rtauto", "Rtauto"])
    let gamma : AtomEnv = { next: 1, env: @list.List([]), }
    if !rtauto_is_qprop(@pretyping.get_sort_quality_of(env, sigma, concl)) {
      @lib.user_err(@lib.str("Goal should be in Prop."))
    }
    let glf = make_form(env, sigma, gamma, concl)
    let hyps = make_hyps(env, sigma, gamma, @list.List([concl]), hyps)
    let formula = hyps.fold(init=glf, (gl, h) => Arrow(h.1, gl))
    let debug = match @ltac.get_debug() {
      DebugOn(0) => true
      _ => false
    }
    let search_fun = (s : State) => search_depth_first(debug~, s)
    reset_info()
    if verbose() {
      @lib.Feedback::msg_info(@lib.str("Starting proof-search ..."))
    }
    let search_start_time = @vernac.system_get_time()
    let no_hyps : @list.List[(Unit, Form, Unit)] = @list.List([])
    let prf = project(search_fun(init_state(no_hyps, formula))) catch {
      @clib.NotFound => @lib.user_err(@lib.str("rtauto couldn't find a proof."))
      e => raise e
    }
    let search_end_time = @vernac.system_get_time()
    if verbose() {
      @lib.Feedback::msg_info(
        @lib.str("Proof tree found in ") +
        @vernac.system_fmt_time_difference(search_start_time, search_end_time),
      )
      pp_info()
      @lib.Feedback::msg_info(@lib.str("Building proof term ... "))
    }
    let build_start_time = @vernac.system_get_time()
    step_count.val = 0
    node_count.val = 0
    let main = {
      let c = build_proof(@list.List([]), 0, prf)
      let b = build_form(formula)
      let a = build_env(gamma)
      @kernel.mk_app(force(node_count, l_Reflect), [a, b, c])
    }
    let term = @kernel.mk_app(
      main,
      hyps.rev_map(h => (Var(h.0.0) : @kernel.Constr)).to_array(),
    )
    let build_end_time = @vernac.system_get_time()
    if verbose() {
      @lib.Feedback::msg_info(
        @lib.str("Proof term built in ") +
        @vernac.system_fmt_time_difference(build_start_time, build_end_time) +
        @lib.fnl() +
        @lib.str("Proof size : ") +
        @lib.int(step_count.val) +
        @lib.str(" steps") +
        @lib.fnl() +
        @lib.str("Proof term size : ") +
        @lib.int(step_count.val + node_count.val) +
        @lib.str(" nodes (constants)") +
        @lib.fnl() +
        @lib.str("Giving proof term to Rocq ... "),
      )
    }
    let tac_start_time = @vernac.system_get_time()
    let result = if check() {
      @tactics.exact_check(term)
    } else {
      @tactics.exact_no_check(term)
    }
    let tac_end_time = @vernac.system_get_time()
    if check() {
      @lib.Feedback::msg_info(@lib.str("Proof term type-checking is on"))
    }
    if verbose() {
      @lib.Feedback::msg_info(
        @lib.str("Internal tactic executed in ") +
        @vernac.system_fmt_time_difference(tac_start_time, tac_end_time),
      )
    }
    result
  })
}
