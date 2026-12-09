// Part of the port of parsing/procq.ml: combinators for rules built at run
// time.
//
// Not present upstream. OCaml builds rules of statically unknown shape (the
// [ty_rule] of vernac/egramrocq.ml, the [ty_sig] of vernac/egramml.ml) with
// GADTs whose action type grows with each symbol. MoonBit has no GADTs, and
// [Procq::rule_next] changes the action type, so a rule of dynamic length
// cannot be built with it. These combinators keep the action type fixed:
// [rule_next_with] adds a symbol whose value is fed to the action by an
// explicit application function, [rule_contramap] transforms the action
// before it is used by the rest of the rule, and [symbol_map] changes the
// type of the value of a symbol. They build the same gramlib rules and
// symbols as [Rule.next] and the symbol itself.

///|
/// [Rule.next r s] with a fixed action type: when the rule is parsed, the
/// value [v] of [s] (received first, as in camlp5, since [s] is the last
/// symbol of the rule) turns the action [a] into [app(a, v)], which is then
/// used as the action of [r].
pub fn[S, A, R, B] Procq::rule_next_with(
  r : Rule[S, A, R],
  s : Symbol[S, B],
  app : (A, B) -> A raise,
) -> Rule[S, A, R] {
  {
    rule: r.rule.next(s.sym),
    conv: (scodec, rcodec, a) => {
      Fun(o => (r.conv)(scodec, rcodec, app(a, (s.prj)(scodec, o))))
    },
  }
}

///|
/// The rule [r] with an action of type [B]: the action [b] is used as the
/// action [f(b)] of [r]. [f] is applied when the values of the symbols
/// following [r] (if any) have been received.
pub fn[S, A, B, R] Procq::rule_contramap(
  r : Rule[S, A, R],
  f : (B) -> A,
) -> Rule[S, B, R] {
  { rule: r.rule, conv: (scodec, rcodec, b) => (r.conv)(scodec, rcodec, f(b)), }
}

///|
/// The symbol [s] with its value mapped by [f] (same gramlib symbol).
pub fn[S, T, U] Procq::symbol_map(
  s : Symbol[S, T],
  f : (T) -> U,
) -> Symbol[S, U] {
  { sym: s.sym, prj: (scodec, o) => f((s.prj)(scodec, o)), }
}
