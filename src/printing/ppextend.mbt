// Port of printing/ppextend.ml: printing rules of notations (boxes, cuts
// and the unparsing hunks produced by vernac/metasyntax.ml).
//
// Deviations:
// * [Loc.located] is the pair [(@lib.Loc?, A)].
// * The summaries [generic-notation-printing-rules] (stage Synterp) and
//   [specific-notation-printing-rules] are registered when the package is
//   initialised (top-level [let]s), as OCaml does at module
//   initialisation.
// * [find_generic_notation_printing_rule] and
//   [find_specific_notation_printing_rule] raise [Not_found] in OCaml, which
//   callers catch: they return an [Option]. [find_notation_printing_rule]
//   raises [Not_found] when no rule exists, which no caller catches (the
//   printers are only called on notations that have a printing rule): it is
//   an [abort] here.

///|
/// [ppbox]
#derive(Eq, Debug)
pub(all) enum PpBox {
  PpHB
  PpHOVB(Int)
  PpHVB(Int)
  PpVB(Int)
}

///|
/// [ppcut]
#derive(Eq, Debug)
pub(all) enum PpCut {
  PpBrk(Int, Int)
  PpFnl
}

///|
/// [ppcmd_of_box]
pub fn ppcmd_of_box(b : PpBox, pp : @lib.Pp) -> @lib.Pp {
  match b {
    PpHB => @lib.h(pp)
    PpHOVB(n) => @lib.hov(n, pp)
    PpHVB(n) => @lib.hv(n, pp)
    PpVB(n) => @lib.v(n, pp)
  }
}

///|
/// [ppcmd_of_cut]
pub fn ppcmd_of_cut(c : PpCut) -> @lib.Pp {
  match c {
    PpFnl => @lib.fnl()
    PpBrk(n1, n2) => @lib.brk(n1, n2)
  }
}

///|
/// [pattern_quote_style]
#derive(Eq, Debug)
pub(all) enum PatternQuoteStyle {
  QuotedPattern
  NotQuotedPattern
}

///|
/// [unparsing]: the printing hunks of a symbolic notation.
#derive(Debug)
pub(all) enum Unparsing {
  UnpMetaVar(@interp.NotationEntryRelativeLevel)
  UnpBinderMetaVar(@interp.NotationEntryRelativeLevel, PatternQuoteStyle)
  UnpListMetaVar(@interp.NotationEntryRelativeLevel, @list.List[Unparsing])
  /// [UnpBinderListMetaVar (isopen, withquote, l)]: [isopen] is true if the
  /// binder is open, [withquote] if it is printed with a quote.
  UnpBinderListMetaVar(Bool, Bool, @list.List[Unparsing])
  UnpTerminal(String)
  UnpBox(PpBox, @list.List[(@lib.Loc?, Unparsing)])
  UnpCut(PpCut)
}

///|
/// [unparsing_rule]
pub type UnparsingRule = @list.List[Unparsing]

///|
/// [List.for_all2eq]: false on lists of different lengths.
fn[A] ppext_for_all2eq(
  f : (A, A) -> Bool,
  l1 : @list.List[A],
  l2 : @list.List[A],
) -> Bool {
  match (l1, l2) {
    (Empty, Empty) => true
    (More(x1, tail=r1), More(x2, tail=r2)) =>
      f(x1, x2) && ppext_for_all2eq(f, r1, r2)
    _ => false
  }
}

///|
/// [unparsing_eq]
pub fn unparsing_eq(unp1 : Unparsing, unp2 : Unparsing) -> Bool {
  match (unp1, unp2) {
    (UnpMetaVar(subentry1), UnpMetaVar(subentry2)) =>
      @interp.notation_entry_relative_level_eq(subentry1, subentry2)
    (UnpBinderMetaVar(subentry1, s1), UnpBinderMetaVar(subentry2, s2)) =>
      @interp.notation_entry_relative_level_eq(subentry1, subentry2) && s1 == s2
    (UnpListMetaVar(subentry1, l1), UnpListMetaVar(subentry2, l2)) =>
      @interp.notation_entry_relative_level_eq(subentry1, subentry2) &&
      ppext_for_all2eq(unparsing_eq, l1, l2)
    (UnpBinderListMetaVar(b1, q1, l1), UnpBinderListMetaVar(b2, q2, l2)) =>
      b1 == b2 && q1 == q2 && ppext_for_all2eq(unparsing_eq, l1, l2)
    (UnpTerminal(s1), UnpTerminal(s2)) => s1 == s2
    (UnpBox(b1, l1), UnpBox(b2, l2)) =>
      b1 == b2 &&
      ppext_for_all2eq(unparsing_eq, l1.map(x => x.1), l2.map(x => x.1))
    (UnpCut(p1), UnpCut(p2)) => p1 == p2
    _ => false
  }
}

///|
/// [notation_printing_rules]
pub(all) struct NotationPrintingRules {
  notation_printing_unparsing : UnparsingRule
  notation_printing_level : Int
}

///|
/// [generic_notation_printing_rules]
pub(all) struct GenericNotationPrintingRules {
  notation_printing_reserved : Bool
  notation_printing_rules : NotationPrintingRules
}

///|
let generic_notation_printing_rules : Ref[
  @sorted_map.SortedMap[@interp.Notation, GenericNotationPrintingRules],
] = @library.Summary::ref_(
  stage=Synterp,
  name="generic-notation-printing-rules",
  @sorted_map.SortedMap::empty(),
)

///|
let specific_notation_printing_rules : Ref[
  @sorted_map.SortedMap[
    (@interp.NotationWithOptionalScope, @interp.Notation),
    NotationPrintingRules,
  ],
] = @library.Summary::ref_(
  name="specific-notation-printing-rules",
  @sorted_map.SortedMap::empty(),
)

///|
/// [declare_generic_notation_printing_rules]
pub fn declare_generic_notation_printing_rules(
  ntn : @interp.Notation,
  rules : GenericNotationPrintingRules,
) -> Unit {
  generic_notation_printing_rules.val = generic_notation_printing_rules.val.insert(
    ntn, rules,
  )
}

///|
/// [declare_specific_notation_printing_rules]
pub fn declare_specific_notation_printing_rules(
  specific_ntn : (@interp.NotationWithOptionalScope, @interp.Notation),
  rules : NotationPrintingRules,
) -> Unit {
  specific_notation_printing_rules.val = specific_notation_printing_rules.val.insert(
    specific_ntn, rules,
  )
}

///|
/// [has_generic_notation_printing_rule]
pub fn has_generic_notation_printing_rule(ntn : @interp.Notation) -> Bool {
  match generic_notation_printing_rules.val.get(ntn) {
    Some(r) => r.notation_printing_reserved
    None => false
  }
}

///|
/// [find_generic_notation_printing_rule] ([None] for [Not_found]).
pub fn find_generic_notation_printing_rule(
  ntn : @interp.Notation,
) -> GenericNotationPrintingRules? {
  generic_notation_printing_rules.val.get(ntn)
}

///|
/// [find_specific_notation_printing_rule] ([None] for [Not_found]).
pub fn find_specific_notation_printing_rule(
  specific_ntn : (@interp.NotationWithOptionalScope, @interp.Notation),
) -> NotationPrintingRules? {
  specific_notation_printing_rules.val.get(specific_ntn)
}

///|
/// [find_notation_printing_rule]: the specific rule of the notation in its
/// scope if any, otherwise its generic rule. No rule at all ([Not_found],
/// uncaught in OCaml) is an [abort].
pub fn find_notation_printing_rule(
  which : @interp.NotationWithOptionalScope?,
  ntn : @interp.Notation,
) -> NotationPrintingRules {
  let specific = match which {
    None => None // Normally not the case
    Some(which) => find_specific_notation_printing_rule((which, ntn))
  }
  match specific {
    Some(r) => r
    None =>
      match find_generic_notation_printing_rule(ntn) {
        Some(r) => r.notation_printing_rules
        None =>
          abort(
            "Not_found: Ppextend.find_notation_printing_rule: " + ntn.ntn_key,
          )
      }
  }
}
