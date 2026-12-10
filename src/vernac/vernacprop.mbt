// Port of vernac/vernacprop.ml: names of vernacular commands that need
// special treatment, mainly by the UI components. No deviations.

///|
/// [Vernacprop.has_query_control]
pub fn has_query_control(v : VernacControl) -> Bool {
  v.v.control.iter().any(c => c.v is (ControlFail | ControlSucceed))
}

///|
/// [Vernacprop.is_navigation_vernac]
pub fn is_navigation_vernac(v : VernacExpr) -> Bool {
  v is VernacSynPure(VernacResetInitial | VernacResetName(_) | VernacBack(_))
}

///|
/// [Vernacprop.is_reset]
pub fn is_reset(v : VernacExpr) -> Bool {
  v is VernacSynPure(VernacResetInitial | VernacResetName(_))
}

///|
/// [Vernacprop.is_debug]
pub fn is_debug(v : VernacExpr) -> Bool {
  match v {
    VernacSynterp(VernacSetOption(_, ["Ltac", "Debug"], _)) => true
    _ => false
  }
}

///|
/// [Vernacprop.is_undo]
pub fn is_undo(v : VernacExpr) -> Bool {
  v is VernacSynPure(VernacUndo(_) | VernacUndoTo(_))
}
