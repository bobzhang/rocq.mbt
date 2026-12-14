// Port of vernac/comTactic.ml (+ comTactic.mli): toplevel execution of
// tactic expressions (the tactic interpreters, e.g. Ltac or Ltac2, register
// their interpretation function), and the [par:] goal selector.
//
// Deviations:
// - [Dyn.Make ()] and its map of interpreters ([DMap]) are a private
//   [@clib.DynRegistry] and a table from tag ids to the interpreter applied
//   to the projected value; [interpretable] (the existential
//   [I : 'a Dyn.tag * 'a]) is the abstract struct [Interpretable] holding a
//   [@clib.Dyn]. [Dyn.create] on a name already used raises
//   [@clib.DynAlreadyRegistered] (an anomaly upstream).
// - The private constructor [Interpreter] of ['a tactic_interpreter] is the
//   constructor of the [pub] (read-only) enum [TacticInterpreter[A]].
// - [parallel_solver] is the closure type [ParallelSolver]; its labelled
//   arguments ([~pstate ~info t ~abstract]) are positional.

///|
/// [Dyn.Make ()] of ComTactic.
let ctac_dyn : @clib.DynRegistry = @clib.DynRegistry::new()

///|
/// [interp_map]: the registered interpreters, by tag id.
let ctac_interp_map : Map[Int32, (@clib.Dyn) -> @engine.Tactic[Unit] raise] = Map([],
)

///|
/// [ComTactic.interpretable]: a tactic expression together with the tag of
/// its interpreter.
pub struct Interpretable {
  priv value : @clib.Dyn
}

///|
/// [ComTactic.tactic_interpreter]: [Interpreter f] makes the interpretable
/// value of an expression of the tactic language.
pub enum TacticInterpreter[A] {
  Interpreter((A) -> Interpretable)
}

///|
/// [ComTactic.register_tactic_interpreter na f]: registers the
/// interpretation function [f] of a tactic language. Must be called no more
/// than once per process with a particular string: make sure to use partial
/// application.
pub fn[A] register_tactic_interpreter(
  na : String,
  f : (A) -> @engine.Tactic[Unit] raise,
) -> TacticInterpreter[A] raise @clib.DynAlreadyRegistered {
  let t : @clib.DynTag[A] = ctac_dyn.create(na)
  ctac_interp_map[t.id()] = d => {
    match d.prj(t) {
      Some(x) => f(x)
      None => abort("ComTactic.interp_tac: ill-typed interpretable")
    }
  }
  Interpreter(x => { value: @clib.Dyn::inj(x, t), })
}

///|
/// [interp_tac (I (tag, t))]
fn ctac_interp_tac(i : Interpretable) -> @engine.Tactic[Unit] raise {
  match ctac_interp_map.get(i.value.tag_id()) {
    Some(f) => f(i.value)
    None => abort("ComTactic.interp_tac: Not_found")
  }
}

///|
/// [ComTactic.parallel_solver]: [par: tac] runs tac on all goals, possibly
/// in parallel using a worker pool. If tac is [abstract tac1], then
/// [abstract] is passed explicitly to the solver and [tac1] passed to
/// worker since it is up to master to opacify the sub proofs produced by the
/// workers. Arguments: [pstate], [info], the tactic, [abstract] (the tactic
/// result has to be opacified as per abstract).
pub type ParallelSolver = (DeclareProof, Int32?, Interpretable, Bool) -> DeclareProof raise

///|
/// The option "Info Level" ([print_info_trace]).
let ctac_print_info_trace : @library.Getter[Int32?] = @library.declare_intopt_option_and_ref(
  key=["Info", "Level"],
  value=None,
) catch {
  _ => abort("ComTactic: failed to declare the option Info Level")
}

///|
/// [check_end_tac ?loc end_tac]
fn ctac_check_end_tac(
  loc? : @lib.Loc,
  end_tac : @tactics.GlobGenericTactic?,
) -> Unit raise {
  match end_tac {
    None =>
      @lib.user_err(
        loc?,
        @lib.str("This \"...\" is useless, use \".\" instead."),
      )
    Some(_) => ()
  }
}

///|
/// [use_end_tac ~with_end_tac end_tac]
fn ctac_use_end_tac(
  with_end_tac~ : @lib.CAst[Bool],
  end_tac : @tactics.GlobGenericTactic?,
) -> @engine.Tactic[Unit]? raise {
  if !with_end_tac.v {
    None
  } else {
    ctac_check_end_tac(loc?=with_end_tac.loc, end_tac)
    match end_tac {
      None => None
      Some(t) => Some(@tactics.Gentactic::interp(t))
    }
  }
}

///|
/// [solve_core ~pstate n ~info ?with_end_tac t]
fn ctac_solve_core(
  pstate~ : DeclareProof,
  n : @proofs.GoalSelect,
  info~ : Int32?,
  with_end_tac~ : @lib.CAst[Bool] = @lib.CAst::make(false),
  t : @engine.Tactic[Unit],
) -> DeclareProof raise {
  let (pstate, status) = DeclareProof::map_fold_endline(
    f=(etac, p) => {
      let with_end_tac = ctac_use_end_tac(with_end_tac~, etac)
      let info = match info {
        None => (ctac_print_info_trace.get)()
        Some(_) => info
      }
      let (p, status) = @proofs.Proof::solve(
        with_end_tac?,
        @library.Global::env(),
        n,
        info,
        t,
        p,
      )
      // in case a strict subtree was completed,
      // go back to the top of the prooftree
      let p = @proofs.Proof::maximal_unfocus(command_focus, p)
      (p, status)
    },
    pstate,
  )
  let pstate = DeclareInternal::register_side_effects(pstate)
  if !status {
    @lib.Feedback::feedback(AddedAxiom)
  }
  pstate
}

///|
/// [ComTactic.solve ~pstate n ~info ?with_end_tac t]: entry point for
/// toplevel tactic expression execution. It calls [Proof.solve] after
/// having interpreted the tactic, and after the tactic runs it unfocus as
/// much as needed to put a goal under focus.
pub fn solve(
  pstate~ : DeclareProof,
  n : @proofs.GoalSelect,
  info~ : Int32?,
  with_end_tac? : @lib.CAst[Bool],
  t : Interpretable,
) -> DeclareProof raise {
  let t = ctac_interp_tac(t)
  ctac_solve_core(pstate~, n, info~, t, with_end_tac?)
}

///|
/// [Context.Named.Declaration.for_all]
fn ctac_named_decl_for_all(
  f : (@kernel.Constr) -> Bool,
  d : @kernel.NamedDecl,
) -> Bool {
  match d {
    NLocalAssum(_, _, ty) => f(ty)
    NLocalDef(_, _, v, ty) => f(v) && f(ty)
  }
}

///|
/// [check_par_applicable pstate]
fn ctac_check_par_applicable(pstate : DeclareProof) -> Unit raise {
  DeclareProof::fold(
    f=p => {
      for goal in p.data().goals {
        let is_ground = {
          let sigma0 = DeclareProof::fold(f=p => p.data(), pstate).sigma
          let g = sigma0.find_undefined(goal)
          let concl = @engine.evar_concl(g)
          let hyps = @engine.evar_context(g)
          @engine.is_ground_term(sigma0, concl) &&
          hyps.all(d => {
            ctac_named_decl_for_all(c => @engine.is_ground_term(sigma0, c), d)
          })
        }
        if !is_ground {
          @lib.user_err(
            @lib.strbrk(
              "The par: goal selector does not support goals with existential variables",
            ),
          )
        }
      }
    },
    pstate,
  )
}

///|
/// [par_implementation]: by default [par:] is implemented with [all:]
/// (sequential).
let ctac_par_implementation : Ref[ParallelSolver] = Ref((
  pstate,
  info,
  t,
  abstract_,
) => {
  let t = ctac_interp_tac(t)
  let t = @engine.Goal::enter(_ => {
    if abstract_ {
      @tactics.tcl_abstract(None, opaque_=true, t)
    } else {
      t
    }
  })
  ctac_solve_core(pstate~, SelectAll, info~, t)
})

///|
/// [ComTactic.set_par_implementation f]: the STM and LSP document manager
/// provide "more parallel" implementations of [par:].
pub fn set_par_implementation(f : ParallelSolver) -> Unit {
  ctac_par_implementation.val = f
}

///|
/// [ComTactic.solve_parallel ~pstate ~info t ~abstract]: entry point when
/// the goal selector is [par:].
pub fn solve_parallel(
  pstate~ : DeclareProof,
  info~ : Int32?,
  t : Interpretable,
  abstract_~ : Bool,
) -> DeclareProof raise {
  ctac_check_par_applicable(pstate)
  (ctac_par_implementation.val)(pstate, info, t, abstract_)
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(ctac_print_info_trace)
}
