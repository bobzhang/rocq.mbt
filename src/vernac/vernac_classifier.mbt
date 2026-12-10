// Port of vernac/vernac_classifier.ml (+ vernac_classifier.mli): the
// static classification of commands (what does a vernacular do), used by
// the STM.
//
// No deviations.

///|
/// [string_of_vernac_when]
fn vcls_string_of_vernac_when(w : VernacWhen) -> String {
  match w {
    VtLater => "Later"
    VtNow => "Now"
  }
}

///|
/// [Vernac_classifier.string_of_vernac_classification]
pub fn string_of_vernac_classification(c : VernacClassification) -> String {
  match c {
    VtStartProof(_) => "StartProof"
    VtSideff((_, w)) => "Sideff" + " " + vcls_string_of_vernac_when(w)
    VtQed(VtKeep(VtKeepAxiom)) => "Qed(admitted)"
    VtQed(VtKeep(VtKeepOpaque | VtKeepDefined)) => "Qed(keep)"
    VtQed(VtDrop) => "Qed(drop)"
    VtProofStep(proof_block_detection~) =>
      "ProofStep " + proof_block_detection.unwrap_or("")
    VtQuery => "Query"
    VtMeta => "Meta "
    VtProofMode(_) => "Proof Mode"
  }
}

///|
/// [vtkeep_of_opaque]
fn vcls_vtkeep_of_opaque(o : OpacityFlag) -> VernacKeepAs {
  match o {
    Opaque => VtKeepOpaque
    Transparent => VtKeepDefined
  }
}

///|
/// [idents_of_name]
fn vcls_idents_of_name(n : @kernel.Name) -> @list.List[String] {
  match n {
    Anonymous => @list.List([])
    Name(n) => @list.List([n])
  }
}

///|
/// [Vernac_classifier.stm_allow_nested_proofs_option_name]
pub let stm_allow_nested_proofs_option_name : Array[String] = [
  "Nested", "Proofs", "Allowed",
]

///|
/// [options_affecting_stm_scheduling]
fn vcls_options_affecting_stm_scheduling() -> Array[Array[String]] {
  [
    universe_polymorphism_option_name, stm_allow_nested_proofs_option_name, proof_mode_opt_name,
    program_mode_option_name, proof_using_opt_name,
  ]
}

///|
/// [static_synterp_classifier ~atts e]
fn vcls_static_synterp_classifier(
  atts~ : VernacFlags,
  e : SynterpVernacExpr,
) -> VernacClassification raise {
  match e {
    // Univ poly compatibility: we run it now, so that we can just look at
    // Flags in stm.ml. Would be nicer to have the stm look at the entire
    // dag to detect this option.
    VernacSetOption(_, l, _) if vcls_options_affecting_stm_scheduling()
      .iter()
      .any(o => o == l) => VtSideff((@list.List([]), VtNow))
    VernacBeginSection(lid) => VtSideff((@list.List([lid.v]), VtLater))
    VernacChdir(_) | VernacExtraDependency(_) | VernacSetOption(_) =>
      VtSideff((@list.List([]), VtLater))
    // (Local) Notations have to disappear
    VernacEndSegment(_) => VtSideff((@list.List([]), VtNow))
    // Modules with parameters have to be executed: can import notations
    VernacDeclareModule(exp, lid, bl, _)
    | VernacDefineModule(exp, lid, bl, _, _) =>
      VtSideff(
        (
          @list.List([lid.v]),
          if bl.is_empty() && exp is None {
            VtLater
          } else {
            VtNow
          },
        ),
      )
    VernacDeclareModuleType(lid, bl, _, _) =>
      VtSideff(
        (@list.List([lid.v]), if bl.is_empty() { VtLater } else { VtNow }),
      )
    // These commands alter the parser
    VernacDeclareCustomEntry(_)
    | VernacNotation(_)
    | VernacReservedNotation(_)
    | VernacRequire(_)
    | VernacImport(_)
    | VernacInclude(_)
    | VernacDeclareMLModule(_) => VtSideff((@list.List([]), VtNow))
    VernacProofMode(pm) =>
      match lookup_proof_mode(pm) {
        None =>
          @lib.CErrors::user_err(
            @lib.str("No proof mode named \"" + pm + "\"."),
          )
        Some(proof_mode) => VtProofMode(proof_mode)
      }
    // Plugins should classify their commands
    VernacLoad(_) => VtSideff((@list.List([]), VtNow))
    VernacExtend(s, l) =>
      Vernacextend::get_vernac_classifier(s)(l)(atts) catch {
        e =>
          match @lib.Loc::strip(e) {
            @library.NotFound =>
              @lib.CErrors::anomaly(
                @lib.str("No classifier for") +
                @lib.spc() +
                @lib.str(s.ext_entry) +
                @lib.str("."),
              )
            _ => raise e
          }
      }
  }
}

///|
/// The identifiers and the [open_proof] flag of a (co)fixpoint
/// ([List.fold_left], the identifiers in reverse order).
fn vcls_fix_ids(
  refine : Bool,
  l : @list.List[RecursiveExprGen],
) -> (@list.List[String], Bool) {
  l.fold(init=(@list.List([]), refine), (acc, r) => {
    let (l, b) = acc
    (l.prepend(r.fname.v), b || r.body_def is None)
  })
}

///|
/// [static_pure_classifier ~atts e]
fn vcls_static_pure_classifier(
  atts~ : VernacFlags,
  e : SynpureVernacExpr,
) -> VernacClassification raise {
  match e {
    // Qed
    VernacAbort => VtQed(VtDrop)
    VernacEndProof(Admitted) => VtQed(VtKeep(VtKeepAxiom))
    VernacEndProof(Proved(opaque_, _)) =>
      VtQed(VtKeep(vcls_vtkeep_of_opaque(opaque_)))
    VernacExactProof(_) => VtQed(VtKeep(VtKeepOpaque))
    // Query
    VernacShow(_)
    | VernacPrint(_)
    | VernacSearch(_)
    | VernacLocate(_)
    | VernacCheckGuard
    | VernacValidateProof
    | VernacGlobalCheck(_)
    | VernacCheckMayEval(_) => VtQuery
    // ProofStep
    VernacProof(_)
    | VernacFocus(_)
    | VernacUnfocus
    | VernacSubproof(_)
    | VernacUnfocused
    | VernacBullet(_) => VtProofStep(proof_block_detection=Some("bullet"))
    VernacEndSubproof => VtProofStep(proof_block_detection=Some("curly"))
    // StartProof
    VernacDefinition((DoDischarge, _), (i, _), ProveBody(_)) =>
      VtStartProof((DoesntGuaranteeOpacity, vcls_idents_of_name(i.v)))
    VernacDefinition(_, (i, _), ProveBody(_)) => {
      let polymorphic = Attributes::parse_drop_extra(attr_polymorphic, atts)
      let guarantee = if polymorphic {
        DoesntGuaranteeOpacity
      } else {
        GuaranteesOpacity
      }
      VtStartProof((guarantee, vcls_idents_of_name(i.v)))
    }
    VernacStartTheoremProof(_, l) => {
      let polymorphic = Attributes::parse_drop_extra(attr_polymorphic, atts)
      let ids = l.map(x => x.0.0.v)
      let guarantee = if polymorphic {
        DoesntGuaranteeOpacity
      } else {
        GuaranteesOpacity
      }
      VtStartProof((guarantee, ids))
    }
    VernacFixpoint(discharge, (_, l)) => {
      let (refine, polymorphic) = Attributes::parse_drop_extra(
        Attributes::combine(refine_att, attr_polymorphic),
        atts,
      )
      let guarantee = if discharge == DoDischarge || polymorphic || refine {
        DoesntGuaranteeOpacity
      } else {
        GuaranteesOpacity
      }
      let (ids, open_proof) = vcls_fix_ids(refine, l)
      if open_proof {
        VtStartProof((guarantee, ids))
      } else {
        VtSideff((ids, VtLater))
      }
    }
    VernacCoFixpoint(discharge, l) => {
      let (refine, polymorphic) = Attributes::parse_drop_extra(
        Attributes::combine(refine_att, attr_polymorphic),
        atts,
      )
      let guarantee = if discharge == DoDischarge || polymorphic || refine {
        DoesntGuaranteeOpacity
      } else {
        GuaranteesOpacity
      }
      let (ids, open_proof) = vcls_fix_ids(refine, l)
      if open_proof {
        VtStartProof((guarantee, ids))
      } else {
        VtSideff((ids, VtLater))
      }
    }
    // Sideff: apply to all open branches. usually run on master only
    VernacAssumption(_, _, l) => {
      let ids = l.map(x => x.1.0.map(id => id.0.v)).flatten()
      VtSideff((ids, VtLater))
    }
    VernacSymbol(l) => {
      let ids = l.map(x => x.1.0.map(id => id.0.v)).flatten()
      VtSideff((ids, VtLater))
    }
    VernacPrimitive((id, _), _, _) => VtSideff((@list.List([id.v]), VtLater))
    VernacDefinition(_, (id, _), DefineBody(_)) => {
      let refine = Attributes::parse_drop_extra(refine_att, atts)
      if refine {
        // Type may still be an evar
        VtStartProof((DoesntGuaranteeOpacity, vcls_idents_of_name(id.v)))
      } else {
        VtSideff((vcls_idents_of_name(id.v), VtLater))
      }
    }
    VernacInductive(_, l) => {
      let ids = l.map(x => {
        let (((_, (id, _)), _, _, cl), _) = x
        let rest = match cl {
          Constructors(l) => l.map(c => c.1.0.v)
          RecordDecl(oid, l, obinder) => {
            let a = match oid {
              Some(x) => @list.List([x.v])
              None => @list.List([])
            }
            let b = match obinder {
              Some(x) => @list.List([x.v])
              None => @list.List([])
            }
            let c = l.filter_map(f => {
              match f {
                (AssumExpr({ v: Name(n), .. }, _, _), _) => Some(n)
                _ => None
              }
            })
            a.concat(b).concat(c)
          }
        }
        rest.prepend(id.v)
      })
      VtSideff((ids.flatten(), VtLater))
    }
    VernacScheme(l) => {
      let ids = l.filter_map(x => x.0).map(x => x.v)
      VtSideff((ids, VtLater))
    }
    VernacCombinedScheme(id, _) => VtSideff((@list.List([id.v]), VtLater))
    VernacUniverse(_)
    | VernacSort(_)
    | VernacConstraint(_)
    | VernacCanonical(_)
    | VernacCoercion(_)
    | VernacIdentityCoercion(_)
    | VernacCreateHintDb(_)
    | VernacRemoveHints(_)
    | VernacHints(_)
    | VernacArguments(_)
    | VernacReserve(_)
    | VernacGeneralizable(_)
    | VernacSetOpacity(_)
    | VernacSetStrategy(_)
    | VernacAddOption(_)
    | VernacRemoveOption(_)
    | VernacMemOption(_)
    | VernacPrintOption(_)
    | VernacDeclareReduction(_)
    | VernacExistingClass(_)
    | VernacExistingInstance(_)
    | VernacRegister(_)
    | VernacNameSectionHypSet(_)
    | VernacComments(_)
    | VernacAttributes(_)
    | VernacSchemeEquality(_)
    | VernacSchemeAll(_)
    | VernacAddRewRule(_)
    | VernacDeclareInstance(_) => VtSideff((@list.List([]), VtLater))
    // Who knows
    VernacOpenCloseScope(_)
    | VernacDeclareScope(_)
    | VernacDelimiters(_)
    | VernacBindScope(_)
    | VernacEnableNotation(_)
    | VernacAbbreviation(_)
    | VernacContext(_) => // TASSI: unsure
      VtSideff((@list.List([]), VtNow))
    VernacInstance((name, _), _, _, props, _) => {
      let (program, refine) = Attributes::parse_drop_extra(
        Attributes::combine(attr_program, refine_att),
        atts,
      )
      if program || (props is Some(_) && !refine) {
        VtSideff((vcls_idents_of_name(name.v), VtLater))
      } else {
        let polymorphic = Attributes::parse_drop_extra(attr_polymorphic, atts)
        let guarantee = if polymorphic {
          DoesntGuaranteeOpacity
        } else {
          GuaranteesOpacity
        }
        VtStartProof((guarantee, vcls_idents_of_name(name.v)))
      }
    }
    // Stm will install a new classifier to handle these
    VernacBack(_)
    | VernacAbortAll
    | VernacUndoTo(_)
    | VernacUndo(_)
    | VernacResetName(_)
    | VernacResetInitial
    | VernacRestart => VtMeta
  }
}

///|
/// [static_classifier ~atts e]
fn vcls_static_classifier(
  atts~ : VernacFlags,
  e : VernacExpr,
) -> VernacClassification raise {
  match e {
    VernacSynPure(e) => vcls_static_pure_classifier(atts~, e)
    VernacSynterp(e) => vcls_static_synterp_classifier(atts~, e)
  }
}

///|
/// [Vernac_classifier.classify_vernac]: what does a vernacular do.
pub fn classify_vernac(e : VernacControl) -> VernacClassification raise {
  let v = e.v
  // Fail Qed or Fail Lemma must not join/fork the DAG
  // XXX why is Fail not always Query?
  if has_query_control(e) {
    match vcls_static_classifier(atts=v.attrs, v.expr) {
      VtQuery | VtProofStep(_) | VtSideff(_) | VtMeta as x => x
      VtQed(_) => VtProofStep(proof_block_detection=None)
      VtStartProof(_) | VtProofMode(_) => VtQuery
    }
  } else {
    vcls_static_classifier(atts=v.attrs, v.expr)
  }
}
