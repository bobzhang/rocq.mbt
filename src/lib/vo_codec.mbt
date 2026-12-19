// Encoders and decoders of src/lib types written in compiled libraries
// that are not generated (src/clib/vo_codec.mbt; generated ones are in
// vo_codec_gen.mbt): a [DAst] is written forced (as OCaml's marshalling of
// a forced lazy value; a delayed one is forced first).

///|
pub impl[A : @clib.VoCodec] @clib.VoCodec for DAst[A] with fn vo_encode(self, w) {
  @clib.vo_encode(self.get(), w)
  @clib.vo_encode(self.loc, w)
}

///|
pub impl[A : @clib.VoCodec] @clib.VoCodec for DAst[A] with fn vo_decode(r) {
  let v : A = @clib.vo_decode(r)
  let loc : Loc? = @clib.vo_decode(r)
  DAst::make(v, loc?)
}
