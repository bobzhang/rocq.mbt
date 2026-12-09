// Port of parsing/notation_gram.mli: the grammar rules of notations.
//
// Deviations: the lists of productions are [@list.List]s as in OCaml;
// [Procq.ty_pattern] is [TPattern].

///|
/// [grammar_constr_prod_item]
pub(all) enum GrammarConstrProdItem {
  GramConstrTerminal(TPattern)
  GramConstrNonTerminal(ConstrProdEntryKey)
  /// tells action rule to make a list of the n previous parsed items;
  /// concat with last parsed list when true; additionally release the p
  /// last items as if they were parsed autonomously
  GramConstrListMark(Int32, Bool, Int32)
}

///|
/// [one_notation_grammar]: grammar rules for a notation.
pub(all) struct OneNotationGrammar {
  notgram_level : @interp.Level
  notgram_needs_hack : Bool
  notgram_assoc : @gramlib.GAssoc?
  notgram_notation : @interp.Notation
  notgram_prods : @list.List[@list.List[GrammarConstrProdItem]]
  notgram_typs : @list.List[ConstrEntryKey]
}

///|
/// [notation_grammar]
pub type NotationGrammar = @list.List[OneNotationGrammar]
