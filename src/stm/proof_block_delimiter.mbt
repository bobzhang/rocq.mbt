// Port of stm/proofBlockDelimiter.ml (+ proofBlockDelimiter.mli): the
// proof block delimiters "bullet" (- foo - bar), "curly" ({ block }),
// "par" (par:) and "indent" (simple indentation), registered with
// [Stm::register_proof_block_delimiter] at initialisation (init_order.mbt).
//
// Deviations:
// - The polymorphic variants [`Simple of Evar.t list | `Not] are
//   [FocusedGoal] ([Simple], [NotSimple]), ['a until] is [Until[A]]
//   ([UStop], [UFound], [UCont]).
// - [DynBlockData.Easy.make_dyn] is [@clib.DynRegistry::make_dyn_tag] on
//   the registry of [DynBlockData]; [to_*_val] on a value of another tag
//   aborts (OCaml: an assertion failure in [Dyn.Easy.prj]).
// - [Proof_bullet.t] has no [Eq] instance: bullets are compared by a
//   private function (OCaml's structural [=]).
// - [assert] failures abort.

///|
/// [unit_tag]
let pbd_unit_tag : @clib.DynTag[Unit] = dyn_block_data.create("unit") catch {
  _ => abort("ProofBlockDelimiter: unit already registered")
}

///|
/// [unit_val]
let pbd_unit_val : @clib.Dyn = @clib.Dyn::inj((), pbd_unit_tag)

///|
let pbd_bullet_dyn : (
  (@proofs.Bullet) -> @clib.Dyn,
  (@clib.Dyn) -> @proofs.Bullet,
  @clib.DynTag[@proofs.Bullet],
) = dyn_block_data.make_dyn_tag("bullet") catch {
  _ => abort("ProofBlockDelimiter: bullet already registered")
}

///|
let pbd_vernac_control_dyn : (
  (@vernac.VernacControl) -> @clib.Dyn,
  (@clib.Dyn) -> @vernac.VernacControl,
  @clib.DynTag[@vernac.VernacControl],
) = dyn_block_data.make_dyn_tag("vernac_control") catch {
  _ => abort("ProofBlockDelimiter: vernac_control already registered")
}

///|
/// [simple_goal sigma g gs]
pub fn simple_goal(
  sigma : @engine.EvarMap,
  g : Int32,
  gs : @list.List[Int32],
) -> Bool raise {
  guard !sigma.is_defined(g) else {
    abort("ProofBlockDelimiter.simple_goal: defined goal")
  }
  let evi = sigma.find_undefined(g)
  @engine.evars_of_term(sigma, @engine.evar_concl(evi)).is_empty() &&
  @engine.evars_of_filtered_evar_info(sigma, @engine.nf_evar_info(sigma, evi)).is_empty() &&
  !gs.any(x => @engine.depends_on(sigma, g, x))
}

///|
/// [`Simple of Evar.t list | `Not]
pub(all) enum FocusedGoal {
  Simple(@list.List[Int32])
  NotSimple
}

///|
/// [is_focused_goal_simple ~doc id]
pub fn is_focused_goal_simple(
  doc~ : Doc,
  id : @lib.Stateid,
) -> FocusedGoal raise {
  ignore(doc)
  match state_of_id(id) {
    Expired | Error(_) | Valid(None) => NotSimple
    Valid(Some({ interp: { lemmas, .. }, .. })) =>
      match lemmas {
        None => NotSimple
        Some(lemmas) =>
          lemmas.with_top(f=proof => {
            let proof = proof.get()
            let { goals: focused, stack: r1, sigma, .. } = proof.data()
            let rest = r1
              .map(p => p.0.concat(p.1))
              .flatten()
              .concat(@list.from_array(sigma.shelf()))
              .concat(@list.from_array(sigma.given_up().to_array()))
            if focused.all(x => simple_goal(sigma, x, rest)) {
              Simple(focused)
            } else {
              NotSimple
            }
          })
      }
  }
}

///|
/// ['a until]
pub(all) enum Until[A] {
  UStop
  UFound(StaticBlockDeclaration)
  UCont(A)
}

///|
/// [crawl { entry_point; prev_node } ?init f acc] ([init] defaults to
/// [Some entry_point] upstream).
pub fn[A] crawl(
  view : DocumentView,
  init~ : DocumentNode?,
  f : (A, DocumentNode) -> Until[A] raise,
  acc : A,
) -> StaticBlockDeclaration? raise {
  let mut node = init
  let mut acc = acc
  while true {
    match node {
      None => return None
      Some(n) =>
        match f(acc, n) {
          UStop => return None
          UFound(x) => return Some(x)
          UCont(a) => {
            acc = a
            node = (view.prev_node)(n)
          }
        }
    }
  }
  None
}

///|
/// OCaml's structural equality on [Proof_bullet.t].
fn pbd_bullet_equal(b1 : @proofs.Bullet, b2 : @proofs.Bullet) -> Bool {
  match (b1, b2) {
    (Dash(n1), Dash(n2)) | (Star(n1), Star(n2)) | (Plus(n1), Plus(n2)) =>
      n1 == n2
    _ => false
  }
}

// - foo - bar - baz

///|
/// [static_bullet view]
fn static_bullet(view : DocumentView) -> StaticBlockDeclaration? raise {
  let { entry_point, prev_node, } = view
  guard !@vernac.has_query_control(entry_point.ast) else {
    abort("ProofBlockDelimiter.static_bullet: query control")
  }
  match entry_point.ast.v.expr {
    VernacSynPure(VernacBullet(b)) => {
      let base = entry_point.indentation
      let last_tac = prev_node(entry_point)
      crawl(
        view,
        init=last_tac,
        (prev : DocumentNode, node : DocumentNode) => {
          if node.indentation < base {
            UStop
          } else if node.indentation > base {
            UCont(node)
          } else if @vernac.has_query_control(node.ast) {
            UStop
          } else {
            match node.ast.v.expr {
              VernacSynPure(VernacBullet(b1)) if pbd_bullet_equal(b, b1) =>
                UFound({
                  block_stop: entry_point.id,
                  block_start: prev.id,
                  dynamic_switch: node.id,
                  carry_on_data: (pbd_bullet_dyn.0)(b),
                })
              _ => UStop
            }
          }
        },
        entry_point,
      )
    }
    _ => abort("ProofBlockDelimiter.static_bullet: not a bullet")
  }
}

///|
/// [dynamic_bullet doc decl]
fn dynamic_bullet(
  doc : Doc,
  decl : StaticBlockDeclaration,
) -> BlockClassification raise {
  let { dynamic_switch: id, carry_on_data: b, .. } = decl
  match is_focused_goal_simple(doc~, id) {
    Simple(focused) =>
      ValidBlock({
        base_state: id,
        goals_to_admit: focused,
        recovery_command: Some(
          @lib.CAst::make({
            control: @list.empty(),
            attrs: @list.empty(),
            expr: VernacSynPure(VernacBullet((pbd_bullet_dyn.1)(b))),
          }),
        ),
      })
    NotSimple => Leaks
  }
}

// { block }

///|
/// [static_curly_brace view]
fn static_curly_brace(view : DocumentView) -> StaticBlockDeclaration? raise {
  let entry_point = view.entry_point
  guard entry_point.ast.v.expr is VernacSynPure(VernacEndSubproof) else {
    abort("ProofBlockDelimiter.static_curly_brace: not a }")
  }
  crawl(
    view,
    init=Some(entry_point),
    (acc : (Int32, DocumentNode), node : DocumentNode) => {
      let (nesting, prev) = acc
      if @vernac.has_query_control(node.ast) {
        UCont((nesting, node))
      } else {
        match node.ast.v.expr {
          VernacSynPure(VernacSubproof(_)) if nesting == 0 =>
            UFound({
              block_stop: entry_point.id,
              block_start: prev.id,
              dynamic_switch: node.id,
              carry_on_data: pbd_unit_val,
            })
          VernacSynPure(VernacSubproof(_)) => UCont((nesting - 1, node))
          VernacSynPure(VernacEndSubproof) => UCont((nesting + 1, node))
          _ => UCont((nesting, node))
        }
      }
    },
    (-1, entry_point),
  )
}

///|
/// [dynamic_curly_brace doc decl]
fn dynamic_curly_brace(
  doc : Doc,
  decl : StaticBlockDeclaration,
) -> BlockClassification raise {
  let id = decl.dynamic_switch
  match is_focused_goal_simple(doc~, id) {
    Simple(focused) =>
      ValidBlock({
        base_state: id,
        goals_to_admit: focused,
        recovery_command: Some(
          @lib.CAst::make({
            control: @list.empty(),
            attrs: @list.empty(),
            expr: VernacSynPure(VernacEndSubproof),
          }),
        ),
      })
    NotSimple => Leaks
  }
}

// par:

///|
/// [static_par view]
fn static_par(view : DocumentView) -> StaticBlockDeclaration? raise {
  let { entry_point, prev_node, } = view
  match prev_node(entry_point) {
    None => None
    Some({ id: pid, .. }) =>
      Some({
        block_stop: entry_point.id,
        block_start: pid,
        dynamic_switch: pid,
        carry_on_data: pbd_unit_val,
      })
  }
}

///|
/// [dynamic_par doc decl]
fn dynamic_par(
  doc : Doc,
  decl : StaticBlockDeclaration,
) -> BlockClassification raise {
  let id = decl.dynamic_switch
  match is_focused_goal_simple(doc~, id) {
    Simple(focused) =>
      ValidBlock({
        base_state: id,
        goals_to_admit: focused,
        recovery_command: None,
      })
    NotSimple => Leaks
  }
}

// simple indentation

///|
/// [static_indent view]
fn static_indent(view : DocumentView) -> StaticBlockDeclaration? raise {
  let { entry_point, prev_node, } = view
  eprintln("@" + entry_point.id.to_int().to_string())
  match prev_node(entry_point) {
    None => None
    Some(last_tac) =>
      if last_tac.indentation <= entry_point.indentation {
        None
      } else {
        crawl(
          view,
          init=Some(last_tac),
          (_prev : DocumentNode, node : DocumentNode) => {
            if node.indentation >= last_tac.indentation {
              UCont(node)
            } else {
              UFound({
                block_stop: entry_point.id,
                block_start: node.id,
                dynamic_switch: node.id,
                carry_on_data: (pbd_vernac_control_dyn.0)(entry_point.ast),
              })
            }
          },
          last_tac,
        )
      }
  }
}

///|
/// [dynamic_indent doc decl]
fn dynamic_indent(
  doc : Doc,
  decl : StaticBlockDeclaration,
) -> BlockClassification raise {
  let { dynamic_switch: id, carry_on_data: e, .. } = decl
  eprintln(id.to_string())
  match is_focused_goal_simple(doc~, id) {
    Simple(Empty) => Leaks
    Simple(focused) => {
      let but_last = focused.rev().unsafe_tail()
      ValidBlock({
        base_state: id,
        goals_to_admit: but_last,
        recovery_command: Some((pbd_vernac_control_dyn.1)(e)),
      })
    }
    NotSimple => Leaks
  }
}

///|
/// The four [let () = register_proof_block_delimiter ...] (called from
/// init_order.mbt)
fn init_proof_block_delimiter() -> Unit {
  let reg = (
    name : String,
    s : StaticBlockDetection,
    d : DynamicBlockErrorRecovery,
  ) => {
    register_proof_block_delimiter_gen(name, s, d) catch {
      _ => abort("ProofBlockDelimiter: duplicate delimiter " + name)
    }
  }
  reg("bullet", v => static_bullet(v), (doc, d) => dynamic_bullet(doc, d))
  reg("curly", v => static_curly_brace(v), (doc, d) => {
    dynamic_curly_brace(doc, d)
  })
  reg("par", v => static_par(v), (doc, d) => dynamic_par(doc, d))
  reg("indent", v => static_indent(v), (doc, d) => dynamic_indent(doc, d))
}
