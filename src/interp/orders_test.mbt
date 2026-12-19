///|
/// NotationSet/NotationMap are ordered by [notation_compare]
/// ([String.compare] on the keys), SpecificNotationSet by
/// [specific_notation_compare].
test "orders: notation sets in notation_compare order" {
  let ntn = (k : String) => {
    ({ ntn_entry: InConstrEntry, ntn_key: k, } : @interp.Notation)
  }
  let s : @interp.NotationSet = @sorted_set.SortedSet([
    ntn("b"),
    ntn("_ + _"),
    ntn("ab"),
    ntn("Zb"),
  ])
  assert_eq(s.to_array().map(n => n.ntn_key), ["Zb", "_ + _", "ab", "b"])
  let sp : @interp.SpecificNotationSet = @sorted_set.SortedSet([
    (NotationInScope("a"), ntn("x")),
    (NotationInScope("Zb"), ntn("x")),
    (LastLonelyNotation, ntn("y")),
  ])
  assert_eq(sp.to_array().map(p => p.0), [
    LastLonelyNotation,
    NotationInScope("Zb"),
    NotationInScope("a"),
  ])
}
