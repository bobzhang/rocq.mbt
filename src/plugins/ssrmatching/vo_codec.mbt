// Not in upstream: the encoder/decoder of [cpattern] for compiled libraries
// (see PORTING.md, "Compiled libraries (.vo): VoCodec instead of Marshal").
// Upstream marshals the record as is; the [interpretation] field is only
// set by [interp_ssrterm] (Tacinterp's interpretation of the argument),
// so the raw and globalized cpatterns stored in libraries (in Ltac
// definitions and tactic notations) have [interpretation = None]. Writing
// an interpreted cpattern aborts (an interpretation signature holds
// closures and is never stored upstream either).

///|
pub impl @clib.VoCodec for Cpattern with fn vo_encode(self, w) {
  @clib.vo_encode(self.kind, w)
  @clib.vo_encode(self.pattern, w)
  match self.interpretation {
    None => ()
    Some(_) =>
      abort(
        "ssrmatching: an interpreted cpattern cannot be written to a compiled library",
      )
  }
}

///|
pub impl @clib.VoCodec for Cpattern with fn vo_decode(r) {
  let kind = @clib.vo_decode(r)
  let pattern = @clib.vo_decode(r)
  { kind, pattern, interpretation: None, }
}
