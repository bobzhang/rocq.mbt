// Port of parsing/pcoq.ml: deprecated alias for [Procq] ([include Procq]).
// The values of [Procq] are functions of the namespace type [Procq] (and
// top-level entries), so the alias is a type alias: [Pcoq::entry_make] is
// [Procq::entry_make].

///|
/// Deprecated alias for [Procq].
#deprecated("(9.0) Use Procq")
pub type Pcoq = Procq
