// PLACEHOLDER (to be replaced by the port of plugins/ltac2/tac2syn.ml)

///|
/// [tacsyn] = [Tac2syn.TacSyn.t]
pub struct TacSyn {
  priv dummy : Unit
}

///|
pub impl @clib.VoCodec for TacSyn with vo_encode(_, _) {
  abort("Tac2syn: notation syntax is never stored")
}

///|
pub impl @clib.VoCodec for TacSyn with vo_decode(_) {
  raise @clib.VoDecodeError("Tac2syn: notation syntax is never stored")
}
