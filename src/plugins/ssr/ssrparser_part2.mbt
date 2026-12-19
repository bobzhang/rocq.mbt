// Port of plugins/ssr/ssrparser.mlg, continued: the helpers of the code
// blocks of ssrparser.mlg that are not upstream definitions.
//
// - The encoders/decoders of the values that the ARGUMENT EXTENDs and the
//   library object "SsrGrammar" store in compiled libraries (see
//   PORTING.md, "Compiled libraries (.vo): VoCodec instead of Marshal"),
//   for the types that cannot use the generated ones (vo_codec_gen.mbt):
//   [ast_closure_term], [ast_glob_env] and [tactic_grammar_obj].
// - OCaml's [int_of_string] and [Names.Id.of_string], used by the code
//   blocks.
//
// Deviations:
// - Upstream marshals an [ast_closure_term] as is. Its [interp_env] is only
//   set by [interp_ast_closure_term] (the interpretation of the argument by
//   Tacinterp), so the raw and globalized terms stored in libraries (in
//   Ltac definitions and tactic notations) have [interp_env = None];
//   writing an interpreted term aborts (an interpretation signature holds
//   closures and is never stored upstream either).
// - Its [glob_env] (set by [glob_ast_closure_term]) holds the [extra]
//   store and the [intern_sign] of the globalization signature. The store
//   is extensible (upstream only Ltac2 sets a field of it); writing a
//   non-empty store aborts, as does writing a non-empty
//   [notation_variable_status] (only set while interning a notation, never
//   in a tactic's signature).
// - [Pptactic.pp_tactic] has no encoder in the ltac package (orphan rule):
//   the encoder of [TacticGrammarObj] writes its fields.
// - [int_of_string] accepts what [NumTok.Signed.to_string] produces for an
//   integer (optional sign, decimal digits or a [0x]/[0X] prefix and
//   hexadecimal digits, underscores) and raises [Failure("int_of_string")]
//   otherwise or on overflow (32-bit [Int]s instead of OCaml's 63-bit
//   ones).

///|
pub impl @clib.VoCodec for AstGlobEnv with fn vo_encode(self, w) {
  @clib.vo_encode(self.ast_ltacvars, w)
  if !self.ast_extra.is_empty() {
    abort(
      "ssreflect: a term globalized with a non-empty store cannot be written to a compiled library",
    )
  }
  let sign = self.ast_intern_sign
  @clib.vo_encode(sign.intern_ids, w)
  @clib.vo_encode(sign.intern_univs.qbinders, w)
  @clib.vo_encode(sign.intern_univs.ubinders, w)
  if !sign.notation_variable_status.is_empty() {
    abort(
      "ssreflect: a term globalized in a notation cannot be written to a compiled library",
    )
  }
}

///|
pub impl @clib.VoCodec for AstGlobEnv with fn vo_decode(r) {
  let ast_ltacvars = @clib.vo_decode(r)
  let intern_ids = @clib.vo_decode(r)
  let qbinders = @clib.vo_decode(r)
  let ubinders = @clib.vo_decode(r)
  {
    ast_ltacvars,
    ast_extra: @interp.Store::empty(),
    ast_intern_sign: {
      intern_ids,
      intern_univs: { qbinders, ubinders, },
      notation_variable_status: @sorted_map.SortedMap::empty(),
    },
  }
}

///|
pub impl @clib.VoCodec for AstClosureTerm with fn vo_encode(self, w) {
  @clib.vo_encode(self.body, w)
  @clib.vo_encode(self.glob_env, w)
  match self.interp_env {
    None => ()
    Some(_) =>
      abort(
        "ssreflect: an interpreted term cannot be written to a compiled library",
      )
  }
  @clib.vo_encode(self.annotation, w)
}

///|
pub impl @clib.VoCodec for AstClosureTerm with fn vo_decode(r) {
  let body = @clib.vo_decode(r)
  let glob_env = @clib.vo_decode(r)
  let annotation = @clib.vo_decode(r)
  { body, glob_env, interp_env: None, annotation, }
}

///|
pub impl @clib.VoCodec for TacticGrammarObj with fn vo_encode(self, w) {
  let TacticGrammarObj((key, body, parule)) = self
  @clib.vo_encode(key, w)
  @clib.vo_encode(body, w)
  @clib.vo_encode(parule.pptac_level, w)
  @clib.vo_encode(parule.pptac_prods, w)
}

///|
pub impl @clib.VoCodec for TacticGrammarObj with fn vo_decode(r) {
  let key = @clib.vo_decode(r)
  let body = @clib.vo_decode(r)
  let pptac_level = @clib.vo_decode(r)
  let pptac_prods = @clib.vo_decode(r)
  TacticGrammarObj((key, body, { pptac_level, pptac_prods, }))
}

///|
/// OCaml's [int_of_string] on the integers printed by
/// [NumTok.Signed.to_string] (see the header).
fn ssrparser_int_of_string(s : String) -> Int32 raise {
  let fail_ = () => Failure("int_of_string")
  let chars = s.to_array()
  let n = chars.length()
  let mut i = 0
  let mut neg = false
  if i < n && (chars[i] == '-' || chars[i] == '+') {
    neg = chars[i] == '-'
    i = i + 1
  }
  let mut base = 10
  if i + 1 < n &&
    chars[i] == '0' &&
    (chars[i + 1] == 'x' || chars[i + 1] == 'X') {
    base = 16
    i = i + 2
  }
  if i >= n {
    raise fail_()
  }
  // accumulate negatively, as OCaml does, to accept the minimum integer
  let mut acc : Int64 = 0L
  let limit : Int64 = -2147483648L
  let mut digits = 0
  while i < n {
    let c = chars[i]
    let d = if c >= '0' && c <= '9' {
      c.to_int() - '0'.to_int()
    } else if base == 16 && c >= 'a' && c <= 'f' {
      c.to_int() - 'a'.to_int() + 10
    } else if base == 16 && c >= 'A' && c <= 'F' {
      c.to_int() - 'A'.to_int() + 10
    } else if c == '_' && digits > 0 {
      -1
    } else {
      raise fail_()
    }
    if d >= 0 {
      acc = acc * base.to_int64() - d.to_int64()
      if acc < limit {
        raise fail_()
      }
      digits = digits + 1
    }
    i = i + 1
  }
  if digits == 0 {
    raise fail_()
  }
  if neg {
    acc.to_int()
  } else if acc == limit {
    raise fail_()
  } else {
    (-acc).to_int()
  }
}

///|
/// [Names.Id.of_string]: checks that the string is a valid identifier
/// ([Id.check_valid ~strict:true]).
fn ssrparser_id_of_string(s : String) -> String raise @lib.UserError {
  match @clib.Unicode::ident_refutation(s) {
    Some((_, x)) => @lib.user_err(@lib.str(x))
    None => s
  }
}
