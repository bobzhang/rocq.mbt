// Port of gramlib/plexing.mli: the lexer interface (`Plexing.S`) expected
// by the grammar engine.
//
// OCaml passes the lexer as a functor argument (`Grammar.GMake (L)`); here
// it is a record of functions ("dictionary passing"), stored in a
// [Grammar] value. The abstract types of the signature become type
// parameters:
//   * `K` = `L.keyword_state`
//   * `T` = `L.te` (tokens)
//   * `P` = `'c L.pattern`, with the result type `'c` erased to [Obj]
//   * `S` = `L.State.t` (lexer state, used for comments)

///|
pub(all) struct Lexer[K, T, P, S] {
  /// `tok_pattern_eq` (OCaml returns a type equality witness).
  tok_pattern_eq : (P, P) -> Bool
  /// Whether the pattern matches exactly one token (e.g. a keyword).
  tok_pattern_exact : (P) -> Bool
  /// Constructor name and optional parameter, for printing.
  tok_pattern_strings : (K, P) -> (String, String?)
  /// Build a located token stream from a character stream.
  tok_func : (Loc?, Stream[Unit, Char]) -> LStream[K, T]
  /// Match a token against a pattern, returning the semantic value.
  tok_match : (P, T) -> Obj?
  /// Text used in error messages.
  tok_text : (P) -> String
  // module State
  state_init : () -> S
  state_set : (S) -> Unit
  state_get : () -> S
  state_drop : () -> Unit
  state_get_comments : (S) -> Array[((Int32, Int32), String)]
  state_drop_comments : (S) -> S
}
