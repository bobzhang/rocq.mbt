// Port of tactics/abstract.ml: the [abstract] tactical, which saves the
// proof of the current goal (generalised over the local context) as an
// auxiliary constant.
//
// Deviations:
// * [tclABSTRACT] is [tcl_abstract]; [name_op_to_name] and
//   [abstract_subproof] carry the prefix [abs_].
// * [?(goal_type=None)] is the optional argument [goal_type? : Constr?]
//   (default [None]), as in OCaml.
// * [lookup_named_val id section_sign] raising [Not_found] is a lookup in
//   the map of the named context value; [Names.Constant.make1] is the
//   identity (constants are a single [KerName]).
// * The option "Inline Abstract Subproof" is declared by a top-level [let]
//   (evaluated at initialisation); [Hook.set Proof.abstract_hook] is
//   [@proofs.set_abstract_hook] in [fn init].

///|
fn abs_name_op_to_name(
  name_op~ : String?,
  name~ : String,
  suffix : String,
) -> String {
  match name_op {
    Some(s) => s
    None => @engine.add_suffix(name, suffix)
  }
}

///|
/// [cache_term_by_tactic_then ~opaque ~name_op ?goal_type tac tacK]: solves
/// the goal (or [goal_type]), generalised over the local context, with
/// [tac] in a separate proof, declares the result as an auxiliary constant
/// [lem] (named after [name_op] or the current proof) and continues with
/// [tacK lem args], [args] being the arguments of the generalisation.
pub fn cache_term_by_tactic_then(
  opaque_~ : Bool,
  name_op~ : String?,
  goal_type? : @kernel.Constr? = None,
  tac : @engine.Tactic[Unit],
  tac_k : (@kernel.Constr, @list.List[@kernel.Constr]) -> @engine.Tactic[Unit] raise,
) -> @engine.Tactic[Unit] {
  @engine.tcl_bind(@engine.tcl_proof_info(), info => {
    let (name, poly) = info
    let suffix = if opaque_ { "_subproof" } else { "_subterm" }
    let name = abs_name_op_to_name(name_op~, name~, suffix)
    @engine.Goal::enter(gl => {
      let env = gl.env()
      let sigma = gl.sigma()
      // XXX we cannot use [tclENV] here because toplevel callers may pass
      // wrong named contexts when nesting abstracts. See #5641.
      let section_sign = @library.Global::named_context_val()
      let goal_sign = gl.hyps()
      let (sign, secsign) = goal_sign.rev().fold(
        init=(@list.List([]), @kernel.empty_named_context_val),
        (acc, d) => {
          let (s1, s2) = acc
          match env.var_status(d.id()) {
            SecVar => (s1, s2.push(SecVar, d))
            ProofVar => (s1.prepend(d), s2)
          }
        },
      )
      let bad = (id : String) => match section_sign.env_named_map.get(id) {
        Some(_) => true
        None =>
          @engine.seff_mem_label(id, sigma.eval_side_effects()) || {
            // The local environment is OK when it comes to constants
            // though, including those defined by [tclABSTRACT].
            let kn = @library.Lib::make_kn(id)
            env.mem_constant(kn)
          }
      }
      let name = @engine.next_ident_away_from(name, bad)
      let concl = match goal_type {
        None => gl.concl()
        Some(ty) => ty
      }
      let concl = @engine.it_mk_named_prod_or_letin(sigma, concl, sign)
      let solve_tac = tcl_complete(
        @engine.tcl_then(intros_mustbe_force(sign.rev_map(d => d.id())), tac),
      )
      let (sigma, lem, args, safe) = @proofs.declare_abstract(
        name~,
        poly~,
        sign~,
        secsign~,
        opaque_~,
        solve_tac~,
        env,
        sigma,
        concl,
      )
      let pose_tac = match name_op {
        None => @engine.tcl_unit(())
        Some(id) =>
          if opaque_ {
            pose_proof(Name(id), lem)
          } else {
            pose_tac(Name(id), lem)
          }
      }
      let mark = if !safe { @engine.mark_as_unsafe() } else { tcl_idtac() }
      tcl_thenlist(
        @list.List([
          @engine.PvUnsafe::tcl_evars(sigma),
          mark,
          pose_tac,
          tac_k(lem, args),
        ]),
      )
    })
  })
}

///|
fn abs_abstract_subproof(
  opaque_~ : Bool,
  name_op~ : String?,
  tac : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  cache_term_by_tactic_then(opaque_~, name_op~, tac, (lem, args) => exact_no_check(
    @engine.applist(lem, args),
  ))
}

///|
/// [tclABSTRACT ?opaque name_op tac]: [abstract tac] (opaque by default),
/// naming the auxiliary lemma [name_op] if given.
pub fn tcl_abstract(
  opaque_? : Bool = true,
  name_op : String?,
  tac : @engine.Tactic[Unit],
) -> @engine.Tactic[Unit] {
  abs_abstract_subproof(opaque_~, name_op~, tac)
}

///|
let abs_inline_abstract_subproof : @library.Getter[Bool] = @library.declare_bool_option_and_ref(
  depr=@lib.Deprecation::make(since="9.3"),
  key=["Inline", "Abstract", "Subproof"],
  value=false,
) catch {
  e =>
    abort(
      "Abstract: cannot declare option: " +
      @lib.string_of_ppcmds(@lib.CErrors::print(e)),
    )
}

///|
/// The value of the (deprecated) option "Inline Abstract Subproof".
pub fn get_inline_abstract_subproof() -> Bool {
  (abs_inline_abstract_subproof.get)()
}

///|
fn init {
  @proofs.set_abstract_hook((args, tac) => {
    let { transparent, using_ } = args
    tcl_abstract(opaque_=!transparent, using_, tac)
  })
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(abs_inline_abstract_subproof)
}
