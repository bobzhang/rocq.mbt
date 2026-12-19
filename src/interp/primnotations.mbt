// Port of interp/primNotations.ml (part 1): interpretation of primitive
// tokens (numbers and strings) through registered (un)interpreters and
// through Number / String Notation objects. Part 2
// (primnotations_part2.mbt) contains the [Numbers] and [Strings]
// submodules.
//
// Deviations:
// * Renamed constructors (clashes with MoonBit builtin type names or with
//   other constructors of the package): [target_kind] is
//   TargetInt | TargetUInt | TargetZ | TargetInt63 | TargetFloat64 |
//   TargetNumber; [string_target_kind] is ListByte | ByteTarget | PString;
//   [option_kind] is OptDirect | OptOption | OptError.
// * [prim_token_notation_error] is [PrimTokenNotationErrorKind]; the
//   exception [PrimTokenNotationError] is the suberror
//   [PrimTokenNotationError(String, Env, EvarMap, PrimTokenNotationErrorKind)]
//   (same convention as [PretypeError] in src/pretyping). It is raised with
//   [Loc::raise_with_loc] (so it may be wrapped in [@lib.LocatedError]).
// * [prim_token_uid] ([private string]) is the struct [PrimTokenUid] with a
//   private field ([PrimTokenUid::to_string] is the coercion to string).
// * [Z.t] (Zarith) is [@bigint.BigInt]; [Uint63.t] is [Int64],
//   [Float64.t] is [Double], [Pstring.t] is [Bytes] (as in the kernel).
// * OCaml strings are byte strings; MoonBit strings are UTF-16. The string
//   of a [String] prim token is encoded to UTF-8 bytes before being
//   converted to a [list byte] / [byte] / primitive string, and the bytes
//   produced by a string uninterpretation are decoded from UTF-8; a decoding
//   failure gives [None], which is what [Unicode.is_utf8] does in OCaml's
//   [mkString].
// * [?loc] arguments of interpreters are [@lib.Loc?] arguments:
//   ['a prim_token_interpreter] is [(@lib.Loc?, A) -> GlobConstr raise].
//   Uninterpreters are [(GlobConstr) -> A? raise] (glob terms have no
//   phantom parameter in the port, so [any_glob_constr] is [GlobConstr]).
// * [?allow_overwrite] is the optional argument [allow_overwrite~] (last).
// * The (un)interpreter tables are [Map]s (not synchronized, as in OCaml);
//   [Hashtbl.add] shadowing is a replacement (only the last binding is ever
//   looked up). Closure equality ([==]) is [physical_equal].
// * [Not_found] raised by [do_interp] (unknown uid, token of the wrong kind,
//   [Strings] types not registered as inductives) is [@library.NotFound],
//   caught by Notation; [do_uninterp] catches it as in OCaml.
// * [NotAValidPrimToken] is the private suberror [PrimNotAValidPrimToken].
//   [uninterp] catches [Type_errors.TypeError] and [PretypeError] (also when
//   wrapped in [@lib.LocatedError]) and [NotAValidPrimToken], as in OCaml.
// * [token_kind] is specialised to [PrimTokenValue] arguments, stored in
//   arrays ([Constr.decompose_app] instead of [decompose_app_list]).
// * [Environ.QConstruct/QInd/QConstant/QGlobRef.equal] are [==] (the
//   canonical equality).
// * [Z.to_int64] raising [Overflow] in [int63_of_pos_bigint] is [abort].
// * Glob terms are built with the private [prim_gmk] ([DAst.make ?loc]),
//   whose argument type makes the [GlobConstrR]/[GlobRef] constructors
//   resolve.
// * Float parsing, string encoding and warning printers of the [Numbers] /
//   [Strings] submodules: see primnotations_part2.mbt.

// Types ----------------------------------------------------------------------

///|
/// [rawnum]
pub type Rawnum = Signed

///|
/// [prim_token_uid]: the unique id string used to refer to a particular
/// registered interpreter/uninterpreter of number or string notation.
#derive(Eq, Compare, Hash, Debug)
struct PrimTokenUid {
  uid : String
}

///|
/// [(uid :> string)]
pub fn PrimTokenUid::to_string(self : PrimTokenUid) -> String {
  self.uid
}

///|
/// ['a prim_token_interpreter]
pub type PrimTokenInterpreter[A] = (@lib.Loc?, A) -> @pretyping.GlobConstr raise

///|
/// ['a prim_token_uninterpreter]
pub type PrimTokenUninterpreter[A] = (@pretyping.GlobConstr) -> A? raise

///|
/// ['a prim_token_interpretation]
pub type PrimTokenInterpretation[A] = (
  PrimTokenInterpreter[A],
  PrimTokenUninterpreter[A],
)

///|
/// [prim_token_notation_error]
#derive(Debug)
pub(all) enum PrimTokenNotationErrorKind {
  UnexpectedTerm(@kernel.Constr)
  UnexpectedNonOptionTerm(@kernel.Constr)
}

///|
/// [exception PrimTokenNotationError of string * Environ.env * Evd.evar_map
/// * prim_token_notation_error]
pub(all) suberror PrimTokenNotationError {
  PrimTokenNotationError(
    String,
    @kernel.Env,
    @engine.EvarMap,
    PrimTokenNotationErrorKind,
  )
}

///|
/// [numnot_option]
#derive(Eq, Debug)
pub(all) enum NumnotOption {
  Nop
  Warning(UnsignedNat)
  Abstract(UnsignedNat)
}

///|
/// [int_ty]
#derive(Eq, Debug)
pub(all) struct IntTy {
  dec_uint : @kernel.Inductive
  dec_int : @kernel.Inductive
  hex_uint : @kernel.Inductive
  hex_int : @kernel.Inductive
  uint : @kernel.Inductive
  int : @kernel.Inductive
}

///|
/// [z_pos_ty]
#derive(Eq, Debug)
pub(all) struct ZPosTy {
  z_ty : @kernel.Inductive
  pos_ty : @kernel.Inductive
}

///|
/// [number_ty]
#derive(Eq, Debug)
pub(all) struct NumberTy {
  int : IntTy
  decimal : @kernel.Inductive
  hexadecimal : @kernel.Inductive
  number : @kernel.Inductive
}

///|
/// [pos_neg_int63_ty]
#derive(Eq, Debug)
pub(all) struct PosNegInt63Ty {
  pos_neg_int63_ty : @kernel.Inductive
}

///|
/// [target_kind]
#derive(Eq, Debug)
pub(all) enum TargetKind {
  /// Corelib.Init.Number.int + uint
  TargetInt(IntTy)
  /// Corelib.Init.Number.uint
  TargetUInt(IntTy)
  /// Corelib.Numbers.BinNums.Z and positive
  TargetZ(ZPosTy)
  /// Corelib.Numbers.Cyclic.Int63.PrimInt63.pos_neg_int63
  TargetInt63(PosNegInt63Ty)
  /// Corelib.Floats.PrimFloat.float
  TargetFloat64
  /// Corelib.Init.Number.number + uint + int
  TargetNumber(NumberTy)
}

///|
/// [string_target_kind]
#derive(Eq, Debug)
pub(all) enum StringTargetKind {
  ListByte
  ByteTarget
  PString
}

///|
/// [option_kind]
#derive(Eq, Debug)
pub(all) enum OptionKind {
  OptDirect
  OptOption
  OptError
}

///|
/// ['target conversion_kind]
pub type ConversionKind[T] = (T, OptionKind)

///|
/// [to_post_arg]: a postprocessing translation [to_post] can be done after
/// execution of the [to_ty] interpreter. The reverse translation is
/// performed before the [of_ty] uninterpreter.
///
/// [to_post] is an array of [n] lists [l_i] of tuples [(f, t, args)]. When
/// the head symbol of the translated term matches one of the [f] in the
/// list [l_0] it is replaced by [t] and its arguments are translated
/// acording to [args] where [ToPostCopy] means that the argument is kept
/// unchanged and [ToPostAs k] means that the argument is recursively
/// translated according to [l_k]. [ToPostHole] introduces an additional
/// implicit argument hole (in the reverse translation, the corresponding
/// argument is removed). [ToPostCheck r] behaves as [ToPostCopy] except in
/// the reverse translation which fails if the copied term is not [r]. When
/// [n] is null, no translation is performed.
#derive(Eq, Debug)
pub(all) enum ToPostArg {
  ToPostCopy
  ToPostAs(Int32)
  ToPostHole(String)
  ToPostCheck(@kernel.Constr)
}

///|
/// [('target, 'warning) prim_token_notation_obj]
#derive(Eq, Debug)
pub(all) struct PrimTokenNotationObj[T, W] {
  to_kind : (T, OptionKind)
  to_ty : @kernel.GlobRef
  to_post : Array[
    @list.List[(@kernel.GlobRef, @kernel.GlobRef, @list.List[ToPostArg])],
  ]
  of_kind : (T, OptionKind)
  of_ty : @kernel.GlobRef
  /// for warnings / error messages
  ty_name : @library.Qualid
  warning : W
}

///|
/// [number_notation_obj]
pub type NumberNotationObj = PrimTokenNotationObj[TargetKind, NumnotOption]

///|
/// [string_notation_obj]
pub type StringNotationObj = PrimTokenNotationObj[StringTargetKind, Unit]

///|
/// [prim_token_interp_info]
#derive(Eq, Debug)
pub(all) enum PrimTokenInterpInfo {
  Uid(PrimTokenUid)
  NumberNotation(NumberNotationObj)
  StringNotation(StringNotationObj)
}

// Building terms ---------------------------------------------------------------

///|
/// [(env, sigmaref)]
priv struct PrimEsig {
  env : @kernel.Env
  sigma : Ref[@engine.EvarMap]
}

///|
/// [mkRef]
fn prim_mk_ref(esig : PrimEsig, r : @kernel.GlobRef) -> @kernel.Constr raise {
  let (sigma, c) = esig.sigma.val.fresh_global(esig.env, r)
  esig.sigma.val = sigma
  c
}

///|
/// [mkConstruct]
fn prim_mk_construct(
  esig : PrimEsig,
  ind : @kernel.Inductive,
  idx : Int32,
) -> @kernel.Constr raise {
  prim_mk_ref(esig, ConstructRef({ ind, idx, }))
}

///|
/// [mkInd]
fn prim_mk_ind(esig : PrimEsig, i : @kernel.Inductive) -> @kernel.Constr raise {
  prim_mk_ref(esig, IndRef(i))
}

///|
/// [DAst.make ?loc g] on glob terms (fixes the type of [g], so that the
/// constructors of [@pretyping.GlobConstrR] and [@kernel.GlobRef] resolve).
fn prim_gmk(
  loc : @lib.Loc?,
  g : @pretyping.GlobConstrR,
) -> @pretyping.GlobConstr {
  @lib.DAst::make(loc?, g)
}

// InnerPrimToken -------------------------------------------------------------

///|
/// [InnerPrimToken.interpreter]
priv enum PrimInterpreter {
  RawNumInterp(PrimTokenInterpreter[Rawnum])
  BigNumInterp(PrimTokenInterpreter[@bigint.BigInt])
  StringInterp(PrimTokenInterpreter[String])
}

///|
/// [InnerPrimToken.interp_eq]
fn prim_interp_eq(f : PrimInterpreter, f_ : PrimInterpreter) -> Bool {
  match (f, f_) {
    (RawNumInterp(f), RawNumInterp(f_)) => physical_equal(f, f_)
    (BigNumInterp(f), BigNumInterp(f_)) => physical_equal(f, f_)
    (StringInterp(f), StringInterp(f_)) => physical_equal(f, f_)
    _ => false
  }
}

///|
/// [InnerPrimToken.do_interp]
fn prim_inner_do_interp(
  loc : @lib.Loc?,
  interp : PrimInterpreter,
  primtok : PrimToken,
) -> @pretyping.GlobConstr raise {
  match (primtok, interp) {
    (Number(n), RawNumInterp(interp)) => interp(loc, n)
    (Number(n), BigNumInterp(interp)) =>
      match signed_to_bigint(n) {
        Some(n) => interp(loc, n)
        None => raise @library.NotFound
      }
    (String(s), StringInterp(interp)) => interp(loc, s)
    (Number(_) | String(_), RawNumInterp(_) | BigNumInterp(_) | StringInterp(_)) =>
      raise @library.NotFound
  }
}

///|
/// [InnerPrimToken.uninterpreter]
priv enum PrimUninterpreter {
  RawNumUninterp(PrimTokenUninterpreter[Rawnum])
  BigNumUninterp(PrimTokenUninterpreter[@bigint.BigInt])
  StringUninterp(PrimTokenUninterpreter[String])
}

///|
/// [InnerPrimToken.uninterp_eq]
fn prim_uninterp_eq(f : PrimUninterpreter, f_ : PrimUninterpreter) -> Bool {
  match (f, f_) {
    (RawNumUninterp(f), RawNumUninterp(f_)) => physical_equal(f, f_)
    (BigNumUninterp(f), BigNumUninterp(f_)) => physical_equal(f, f_)
    (StringUninterp(f), StringUninterp(f_)) => physical_equal(f, f_)
    _ => false
  }
}

///|
/// [InnerPrimToken.mkNumber]
fn prim_mk_number(n : @bigint.BigInt) -> PrimToken {
  Number(signed_of_bigint(CDec, n))
}

///|
/// [InnerPrimToken.mkString]. A MoonBit [String] is always a valid
/// Unicode string, so the [Unicode.is_utf8] test of OCaml is performed where
/// bytes are turned into a string (see [prim_strings_uninterp]).
fn prim_mk_string(s : String?) -> PrimToken? {
  match s {
    None => None
    Some(s) => Some(PrimToken::String(s))
  }
}

///|
/// [InnerPrimToken.do_uninterp]
fn prim_inner_do_uninterp(
  uninterp : PrimUninterpreter,
  g : @pretyping.GlobConstr,
) -> PrimToken? raise {
  match uninterp {
    RawNumUninterp(u) =>
      match u(g) {
        Some((s, n)) => Some(Number((s, n)))
        None => None
      }
    BigNumUninterp(u) =>
      match u(g) {
        Some(n) => Some(prim_mk_number(n))
        None => None
      }
    StringUninterp(u) => prim_mk_string(u(g))
  }
}

///|
/// The following two tables of (un)interpreters will *not* be
/// synchronized. But their indexes will be checked to be unique. These
/// tables contain primitive token interpreters which are registered in
/// plugins, such as string and ascii syntax. It is essential that only
/// plugins add to these tables, and that vernacular commands do not.
let prim_token_interpreters : Map[String, PrimInterpreter] = Map([])

///|
let prim_token_uninterpreters : Map[String, PrimUninterpreter] = Map([])

// TokenValue -----------------------------------------------------------------

///|
/// [TokenValue.t]: a term guaranteed to be in strong normal form.
priv struct PrimTokenValue {
  c : @kernel.Constr
}

///|
/// [PrimTokenValue token_kind]
priv enum PrimTokenKind {
  TVar(String, Array[PrimTokenValue])
  TSort(@kernel.Sort)
  TConst(@kernel.Constant, Array[PrimTokenValue])
  TInd(@kernel.Inductive, Array[PrimTokenValue])
  TConstruct(@kernel.Constructor, Array[PrimTokenValue])
  TInt(Int64)
  TFloat(Double)
  TString(Bytes)
  TArray(Array[PrimTokenValue], PrimTokenValue, PrimTokenValue)
  TOther
}

///|
/// [TokenValue.kind]
fn PrimTokenValue::kind(self : PrimTokenValue) -> PrimTokenKind {
  let (hd, args) = @kernel.decompose_app(self.c)
  let args = args.map(c => PrimTokenValue::{ c, })
  match hd {
    Var(id) => TVar(id, args)
    Sort(s) => TSort(s)
    Const(c, _) => TConst(c, args)
    Ind(ind, _) => TInd(ind, args)
    Construct(c, _) => TConstruct(c, args)
    Int(i) => TInt(i)
    Float(f) => TFloat(f)
    String(s) => TString(s)
    Array(_, t, u, v) =>
      TArray(t.map(c => PrimTokenValue::{ c, }), { c: u, }, { c: v, })
    Rel(_)
    | Meta(_)
    | Evar(_)
    | Cast(_)
    | Prod(_)
    | Lambda(_)
    | LetIn(_)
    | App(_)
    | Proj(_)
    | Case(_)
    | Fix(_)
    | CoFix(_) => TOther
  }
}

///|
/// [TokenValue.make]
fn PrimTokenValue::make(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Judgment,
) -> PrimTokenValue raise {
  let flags = env.typing_flags()
  if flags.enable_VM {
    // Don't share the subterms, they are going to be reified away
    // immediately
    let flags : @pretyping.VmFlags = {
      vm_normalize_params: true,
      vm_share_values: false,
    }
    let c_ = @pretyping.cbv_vm(flags~, env, sigma, c.uj_val, c.uj_type)
    { c: c_, }
  } else {
    let c_ = @pretyping.compute(env, sigma, c.uj_val)
    { c: c_, }
  }
}

///|
/// [TokenValue.repr]
fn PrimTokenValue::repr(self : PrimTokenValue) -> @kernel.Constr {
  self.c
}

// PrimTokenNotation: code shared between Number notation and String notation

///|
/// [type_judgment]
fn prim_type_judgment(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Judgment) raise {
  let (sigma, t) = @pretyping.type_of(env, sigma, c)
  (sigma, { uj_val: c, uj_type: t, })
}

///|
/// [eval_constr_app]: reduction.
///
/// The constr [c] below isn't necessarily well-typed, since we built it via
/// an [mkApp] of a conversion function on a term that starts with the right
/// constructor but might be partially applied.
///
/// At least [c] is known to be evar-free, since it comes from our own ad-hoc
/// [constr_of_glob] or from conversions such as [rocqint_of_rawnum].
///
/// It is important to fully normalize the term, *including inductive
/// parameters of constructors*.
fn prim_eval_constr_app(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c1 : @kernel.Judgment,
  c2 : @kernel.Judgment,
) -> PrimTokenValue raise {
  let (sigma, j) = @pretyping.judge_of_apply(env, sigma, c1, [c2])
  PrimTokenValue::make(env, sigma, j)
}

///|
/// [exception NotAValidPrimToken]
priv suberror PrimNotAValidPrimToken

///|
/// [constr_of_globref ?allow_constant env sigma r]
fn prim_constr_of_globref(
  allow_constant~ : Bool = true,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  r : @kernel.GlobRef,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  match r {
    ConstructRef(c) => {
      let (sigma, (c, u)) = sigma.fresh_constructor_instance(env, c)
      (sigma, Construct(c, u))
    }
    IndRef(c) => {
      let (sigma, (c, u)) = sigma.fresh_inductive_instance(env, c)
      (sigma, Ind(c, u))
    }
    ConstRef(c) if allow_constant || env.is_primitive_type(c) => {
      let (sigma, (c, u)) = sigma.fresh_constant_instance(env, c)
      (sigma, Const(c, u))
    }
    _ => raise PrimNotAValidPrimToken
  }
}

///|
/// [check_glob g c]: checks that glob [g] is equal to constr [c] and returns
/// [g] as a constr (with fresh universe instances) or raises
/// [NotAValidPrimToken].
fn prim_check_glob(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  g : @pretyping.GlobConstr,
  c : @kernel.Constr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  match (g.get(), c) {
    (GRef(ConstructRef(c) as g, _), Construct(c_, _)) if c == c_ =>
      prim_constr_of_globref(env, sigma, g)
    (GRef(IndRef(c) as g, _), Ind(c_, _)) if c == c_ =>
      prim_constr_of_globref(env, sigma, g)
    (GRef(ConstRef(c) as g, _), Const(c_, _)) if c == c_ =>
      prim_constr_of_globref(env, sigma, g)
    (GApp(gc, gcl), App(gc_, gc_a)) => {
      let (sigma, c) = prim_check_glob(env, sigma, gc, gc_)
      let gcl = gcl.to_array()
      // [List.fold_left2_map] checks the common prefix first and only then
      // fails ([Invalid_argument], here [NotAValidPrimToken]) on a length
      // mismatch.
      let n = if gcl.length() < gc_a.length() {
        gcl.length()
      } else {
        gc_a.length()
      }
      let mut sigma = sigma
      let cl = []
      for i in 0..<n {
        let (sigma_, c) = prim_check_glob(env, sigma, gcl[i], gc_a[i])
        sigma = sigma_
        cl.push(c)
      }
      guard gcl.length() == gc_a.length() else { raise PrimNotAValidPrimToken }
      (sigma, @kernel.mk_app(c, cl))
    }
    (GInt(i), Int(i_)) if @kernel.uint63_equal(i, i_) => (sigma, Int(i))
    (GFloat(f), Float(f_)) if @kernel.float64_equal(f, f_) => (sigma, Float(f))
    (GString(s), String(s_)) if @kernel.pstring_equal(s, s_) =>
      (sigma, String(s))
    (GArray(_, t, def, ty), Array(_, t_, def_, ty_)) => {
      let (sigma, u) = sigma.fresh_array_instance(env)
      let (sigma, def) = prim_check_glob(env, sigma, def, def_)
      guard t.length() == t_.length() else { raise PrimNotAValidPrimToken }
      let mut sigma = sigma
      let tl = []
      for i, g in t {
        let (sigma_, c) = prim_check_glob(env, sigma, g, t_[i])
        sigma = sigma_
        tl.push(c)
      }
      let (sigma, ty) = prim_check_glob(env, sigma, ty, ty_)
      (sigma, Array(u, tl, def, ty))
    }
    (GSort(s), Sort(s_)) => {
      let (sigma, s) = @pretyping.fresh_glob_sort_in_quality(sigma, s)
      let s_ = @engine.ESorts::make(s_)
      if !@engine.ESorts::equal(sigma, s, s_) {
        raise PrimNotAValidPrimToken
      }
      (sigma, Sort(s))
    }
    _ => raise PrimNotAValidPrimToken
  }
}

///|
/// [List.find_opt (fun (_,r',_) -> QGlobRef.equal env r r') post]
fn prim_find_post_target(
  post : @list.List[(@kernel.GlobRef, @kernel.GlobRef, @list.List[ToPostArg])],
  r : @kernel.GlobRef,
) -> (@kernel.GlobRef, @kernel.GlobRef, @list.List[ToPostArg])? {
  post.find(p => p.1 == r)
}

///|
/// [aux] of [constr_of_glob]
fn prim_constr_of_glob_post_args(
  to_post : Array[
    @list.List[(@kernel.GlobRef, @kernel.GlobRef, @list.List[ToPostArg])],
  ],
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  a : ArrayView[ToPostArg],
  gcl : ArrayView[@pretyping.GlobConstr],
) -> (@engine.EvarMap, @list.List[@kernel.Constr]) raise {
  match (a, gcl) {
    ([], []) => (sigma, @list.List([]))
    ([ToPostCopy, .. a], [gc, .. gcl]) => {
      let (sigma, c) = prim_constr_of_glob_rec(
        [],
        @list.List([]),
        env,
        sigma,
        gc,
      )
      let (sigma, cl) = prim_constr_of_glob_post_args(
        to_post, env, sigma, a, gcl,
      )
      (sigma, cl.prepend(c))
    }
    ([ToPostCheck(r), .. a], [gc, .. gcl]) => {
      let (sigma, c) = prim_check_glob(env, sigma, gc, r)
      let (sigma, cl) = prim_constr_of_glob_post_args(
        to_post, env, sigma, a, gcl,
      )
      (sigma, cl.prepend(c))
    }
    ([ToPostAs(i), .. a], [gc, .. gcl]) => {
      let (sigma, c) = prim_constr_of_glob_rec(
        to_post,
        to_post[i],
        env,
        sigma,
        gc,
      )
      let (sigma, cl) = prim_constr_of_glob_post_args(
        to_post, env, sigma, a, gcl,
      )
      (sigma, cl.prepend(c))
    }
    ([ToPostHole(_), .. post], [_, .. gcl]) =>
      prim_constr_of_glob_post_args(to_post, env, sigma, post, gcl)
    ([], [_, ..]) | ([_, ..], []) => raise PrimNotAValidPrimToken
  }
}

///|
/// [constr_of_glob to_post post env sigma g] (the recursive function).
/// Not as upstream, which recurses into every argument: the last argument
/// of an application without post-processing (the [n] of [S n]) is
/// followed by a loop, so that deep values do not exhaust a small stack (a
/// browser's); the steps are the same, in the same order.
fn prim_constr_of_glob_rec(
  to_post : Array[
    @list.List[(@kernel.GlobRef, @kernel.GlobRef, @list.List[ToPostArg])],
  ],
  post : @list.List[(@kernel.GlobRef, @kernel.GlobRef, @list.List[ToPostArg])],
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  g : @pretyping.GlobConstr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let spine : Array[(@kernel.Constr, Array[@kernel.Constr])] = []
  let (sigma, leaf) = for g = g, sigma = sigma {
    match g.get() {
      GApp(gc, gcl) if !gcl.is_empty() &&
        (match gc.get() {
          GRef(r, _) => prim_find_post_target(post, r) is None
          _ => true
        }) => {
        let (sigma, c) = prim_constr_of_glob_rec(to_post, post, env, sigma, gc)
        let gcl = gcl.to_array()
        let mut sigma = sigma
        let cl = []
        for g in gcl[:gcl.length() - 1] {
          let (sigma_, c) = prim_constr_of_glob_rec(
            to_post, post, env, sigma, g,
          )
          sigma = sigma_
          cl.push(c)
        }
        spine.push((c, cl))
        continue gcl[gcl.length() - 1], sigma
      }
      _ => break prim_constr_of_glob_node(to_post, post, env, sigma, g)
    }
  }
  let mut c = leaf
  for i = spine.length() - 1; i >= 0; i = i - 1 {
    let (hd, cl) = spine[i]
    cl.push(c)
    c = @kernel.mk_app(hd, cl)
  }
  (sigma, c)
}

///|
/// A step of [constr_of_glob] (see [prim_constr_of_glob_rec]).
fn prim_constr_of_glob_node(
  to_post : Array[
    @list.List[(@kernel.GlobRef, @kernel.GlobRef, @list.List[ToPostArg])],
  ],
  post : @list.List[(@kernel.GlobRef, @kernel.GlobRef, @list.List[ToPostArg])],
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  g : @pretyping.GlobConstr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  match g.get() {
    GRef(r, _) => {
      let o = prim_find_post_target(post, r)
      match o {
        None => prim_constr_of_globref(allow_constant=false, env, sigma, r)
        Some((r, _, a)) => {
          // [g] is not a GApp so check that [post] does not expect any
          // actual argument (i.e., [a] contains only ToPostHole since they
          // mean "ignore arg")
          if a.any(x => !(x is ToPostHole(_))) {
            raise PrimNotAValidPrimToken
          }
          prim_constr_of_globref(env, sigma, r)
        }
      }
    }
    GApp(gc, gcl) => {
      let o = match gc.get() {
        GRef(r, _) => prim_find_post_target(post, r)
        _ => None
      }
      match o {
        None => {
          let (sigma, c) = prim_constr_of_glob_rec(
            to_post, post, env, sigma, gc,
          )
          let mut sigma = sigma
          let cl = []
          for g in gcl {
            let (sigma_, c) = prim_constr_of_glob_rec(
              to_post, post, env, sigma, g,
            )
            sigma = sigma_
            cl.push(c)
          }
          (sigma, @kernel.mk_app(c, cl))
        }
        Some((r, _, a)) => {
          let (sigma, c) = prim_constr_of_globref(env, sigma, r)
          let (sigma, cl) = prim_constr_of_glob_post_args(
            to_post,
            env,
            sigma,
            a.to_array()[:],
            gcl.to_array()[:],
          )
          (sigma, @kernel.mk_app(c, cl.to_array()))
        }
      }
    }
    GInt(i) => (sigma, Int(i))
    GFloat(f) => (sigma, Float(f))
    GString(s) => (sigma, String(s))
    GArray(_, t, def, ty) => {
      let (sigma, u_) = sigma.fresh_array_instance(env)
      let (sigma, def_) = prim_constr_of_glob_rec(
        to_post, post, env, sigma, def,
      )
      let mut sigma = sigma
      let t_ = []
      for g in t {
        let (sigma_, c) = prim_constr_of_glob_rec(to_post, post, env, sigma, g)
        sigma = sigma_
        t_.push(c)
      }
      let (sigma, ty_) = prim_constr_of_glob_rec(to_post, post, env, sigma, ty)
      (sigma, Array(u_, t_, def_, ty_))
    }
    GSort(gs) => {
      let (sigma, c) = @pretyping.fresh_glob_sort_in_quality(sigma, gs)
      (sigma, Sort(c))
    }
    _ => raise PrimNotAValidPrimToken
  }
}

///|
/// [constr_of_glob to_post env sigma (AnyGlobConstr g)]
fn prim_constr_of_glob(
  to_post : Array[
    @list.List[(@kernel.GlobRef, @kernel.GlobRef, @list.List[ToPostArg])],
  ],
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  g : @pretyping.GlobConstr,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let post = if to_post.length() == 0 { @list.List([]) } else { to_post[0] }
  prim_constr_of_glob_rec(to_post, post, env, sigma, g)
}

///|
/// [glob_of_constr token_kind ?loc env sigma c] (the recursive function).
fn prim_glob_of_constr_rec(
  token_kind : String,
  loc : @lib.Loc?,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @pretyping.GlobConstr raise {
  match c {
    App(c, ca) => {
      let c = prim_glob_of_constr_rec(token_kind, loc, env, sigma, c)
      let cel = []
      for x in ca {
        cel.push(prim_glob_of_constr_rec(token_kind, loc, env, sigma, x))
      }
      prim_gmk(loc, GApp(c, @list.List(cel)))
    }
    Construct(c, _) => prim_gmk(loc, GRef(ConstructRef(c), None))
    Const(c, _) => prim_gmk(loc, GRef(ConstRef(c), None))
    Ind(ind, _) => prim_gmk(loc, GRef(IndRef(ind), None))
    Var(id) => prim_gmk(loc, GRef(VarRef(id), None))
    Int(i) => prim_gmk(loc, GInt(i))
    Float(f) => prim_gmk(loc, GFloat(f))
    String(s) => prim_gmk(loc, GString(s))
    Array(_, t, def, ty) => {
      let def_ = prim_glob_of_constr_rec(token_kind, loc, env, sigma, def)
      let t_ = []
      for x in t {
        t_.push(prim_glob_of_constr_rec(token_kind, loc, env, sigma, x))
      }
      let ty_ = prim_glob_of_constr_rec(token_kind, loc, env, sigma, ty)
      prim_gmk(loc, GArray(None, t_, def_, ty_))
    }
    Sort(SProp) => prim_gmk(loc, GSort(@pretyping.glob_sprop_sort))
    Sort(Prop) => prim_gmk(loc, GSort(@pretyping.glob_prop_sort))
    Sort(Set) => prim_gmk(loc, GSort(@pretyping.glob_set_sort))
    Sort(Type(_)) => prim_gmk(loc, GSort(@pretyping.glob_type_sort))
    _ =>
      @lib.Loc::raise_with_loc(
        PrimTokenNotationError(token_kind, env, sigma, UnexpectedTerm(c)),
        loc?,
      )
  }
}

///|
/// [mkGApp ?loc hd args] (local to primNotations: no application node for
/// an empty argument list).
fn prim_mk_gapp(
  loc : @lib.Loc?,
  hd : @pretyping.GlobConstr,
  args : @list.List[@pretyping.GlobConstr],
) -> @pretyping.GlobConstr {
  match args {
    Empty => hd
    More(_) => @pretyping.mk_gapp(loc?, hd, args)
  }
}

///|
/// [glob_of_token token_kind ?loc env sigma c] (the recursive function).
/// Not as upstream, which recurses into every argument: the last argument
/// of an application (the [n] of [S n]) is followed by a loop, the heads
/// and the other arguments being kept in [spine] and the applications
/// rebuilt afterwards, so that deep values (unary numbers, lists) do not
/// exhaust a small stack (a browser's). The arguments are still converted
/// from left to right.
fn prim_glob_of_token_rec(
  token_kind : String,
  loc : @lib.Loc?,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : PrimTokenValue,
) -> @pretyping.GlobConstr raise {
  let spine : Array[(@pretyping.GlobConstr, Array[@pretyping.GlobConstr])] = []
  let leaf = for c = c {
    let (hd, l) = match c.kind() {
      TConstruct(c, l) => (prim_gmk(loc, GRef(ConstructRef(c), None)), l)
      TConst(c, l) => (prim_gmk(loc, GRef(ConstRef(c), None)), l)
      TInd(ind, l) => (prim_gmk(loc, GRef(IndRef(ind), None)), l)
      TVar(id, l) => (prim_gmk(loc, GRef(VarRef(id), None)), l)
      _ => break prim_glob_of_token_leaf(token_kind, loc, env, sigma, c)
    }
    let ce = hd
    if l.is_empty() {
      break ce
    }
    let args = []
    for x in l[:l.length() - 1] {
      args.push(prim_glob_of_token_rec(token_kind, loc, env, sigma, x))
    }
    spine.push((ce, args))
    continue l[l.length() - 1]
  }
  let mut g = leaf
  for k = spine.length() - 1; k >= 0; k = k - 1 {
    let (ce, args) = spine[k]
    args.push(g)
    g = prim_mk_gapp(loc, ce, @list.List(args))
  }
  g
}

///|
/// The cases of [glob_of_token] other than applications.
fn prim_glob_of_token_leaf(
  token_kind : String,
  loc : @lib.Loc?,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : PrimTokenValue,
) -> @pretyping.GlobConstr raise {
  match c.kind() {
    TInt(i) => prim_gmk(loc, GInt(i))
    TFloat(f) => prim_gmk(loc, GFloat(f))
    TString(s) => prim_gmk(loc, GString(s))
    TArray(t, def, ty) => {
      let def_ = prim_glob_of_token_rec(token_kind, loc, env, sigma, def)
      let t_ = []
      for x in t {
        t_.push(prim_glob_of_token_rec(token_kind, loc, env, sigma, x))
      }
      let ty_ = prim_glob_of_token_rec(token_kind, loc, env, sigma, ty)
      prim_gmk(loc, GArray(None, t_, def_, ty_))
    }
    TSort(SProp) => prim_gmk(loc, GSort(@pretyping.glob_sprop_sort))
    TSort(Prop) => prim_gmk(loc, GSort(@pretyping.glob_prop_sort))
    TSort(Set) => prim_gmk(loc, GSort(@pretyping.glob_set_sort))
    TSort(Type(_) | VSort(_)) => prim_gmk(loc, GSort(@pretyping.glob_type_sort))
    TSort(GSort(q, _)) => {
      let q = @pretyping.GlobQuality::GQuality(QGlobal(q))
      prim_gmk(loc, GSort((Some(q), @pretyping.glob_rigid_univ())))
    }
    TConstruct(_) | TConst(_) | TInd(_) | TVar(_) | TOther => {
      let c = c.repr()
      @lib.Loc::raise_with_loc(
        PrimTokenNotationError(token_kind, env, sigma, UnexpectedTerm(c)),
        loc?,
      )
    }
  }
}

///|
/// [no_such_prim_token uninterpreted_token_kind ?loc ?errmsg ty]
fn[T] prim_no_such_prim_token(
  uninterpreted_token_kind : String,
  loc? : @lib.Loc,
  errmsg? : @lib.Pp,
  ty : @library.Qualid,
) -> T raise @lib.UserError {
  @lib.user_err(
    loc?,
    @lib.str(
      "Cannot interpret this " +
      uninterpreted_token_kind +
      " as a value of type ",
    ) +
    @library.pr_qualid(ty) +
    @lib.pr_opt(errmsg => @lib.surround(errmsg), errmsg),
  )
}

///|
/// [postprocess env token_kind ?loc ty to_post post g]
fn prim_postprocess(
  env : @kernel.Env,
  token_kind : String,
  loc : @lib.Loc?,
  ty : @library.Qualid,
  to_post : Array[
    @list.List[(@kernel.GlobRef, @kernel.GlobRef, @list.List[ToPostArg])],
  ],
  post : @list.List[(@kernel.GlobRef, @kernel.GlobRef, @list.List[ToPostArg])],
  g : @pretyping.GlobConstr,
) -> @pretyping.GlobConstr raise {
  ignore(env)
  let (g_, gl) = match g.get() {
    GApp(g, gl) => (g, gl)
    _ => (g, @list.List([]))
  }
  let o = match g_.get() {
    GRef(r, None) => post.find(p => p.0 == r)
    _ => None
  }
  match o {
    None => g
    Some((_, r, a)) => {
      let a = a.to_array()
      let gl = gl.to_array()
      let res = []
      let mut n = 1
      let mut i = 0
      let mut j = 0
      while i < a.length() || j < gl.length() {
        match (a.get(i), gl.get(j)) {
          (Some(ToPostHole(id)), _) => {
            let e = @engine.GlobEvarKind::GImplicitArg(r, (n, id), true)
            res.push(prim_gmk(loc, GHole(e)))
            i = i + 1
          }
          (Some(ToPostCopy | ToPostCheck(_)), Some(g)) => {
            res.push(g)
            i = i + 1
            j = j + 1
          }
          (Some(ToPostAs(c)), Some(g)) => {
            res.push(
              prim_postprocess(env, token_kind, loc, ty, to_post, to_post[c], g),
            )
            i = i + 1
            j = j + 1
          }
          _ => prim_no_such_prim_token(token_kind, loc?, ty)
        }
        n = n + 1
      }
      let g = prim_gmk(loc, GRef(r, None))
      prim_gmk(loc, GApp(g, @list.List(res)))
    }
  }
}

///|
/// [glob_of_constr token_kind ty ?loc env sigma to_post c]
fn prim_glob_of_constr(
  token_kind : String,
  ty : @library.Qualid,
  loc : @lib.Loc?,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  to_post : Array[
    @list.List[(@kernel.GlobRef, @kernel.GlobRef, @list.List[ToPostArg])],
  ],
  c : @kernel.Constr,
) -> @pretyping.GlobConstr raise {
  let g = prim_glob_of_constr_rec(token_kind, loc, env, sigma, c)
  if to_post.length() == 0 {
    g
  } else {
    prim_postprocess(env, token_kind, loc, ty, to_post, to_post[0], g)
  }
}

///|
/// [glob_of_token token_kind ty ?loc env sigma to_post c]
fn prim_glob_of_token(
  token_kind : String,
  ty : @library.Qualid,
  loc : @lib.Loc?,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  to_post : Array[
    @list.List[(@kernel.GlobRef, @kernel.GlobRef, @list.List[ToPostArg])],
  ],
  c : PrimTokenValue,
) -> @pretyping.GlobConstr raise {
  let g = prim_glob_of_token_rec(token_kind, loc, env, sigma, c)
  if to_post.length() == 0 {
    g
  } else {
    prim_postprocess(env, token_kind, loc, ty, to_post, to_post[0], g)
  }
}

///|
/// [interp_option]
fn prim_interp_option(
  uninterpreted_token_kind : String,
  token_kind : String,
  ty : @library.Qualid,
  loc : @lib.Loc?,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  to_post : Array[
    @list.List[(@kernel.GlobRef, @kernel.GlobRef, @list.List[ToPostArg])],
  ],
  c : PrimTokenValue,
) -> @pretyping.GlobConstr raise {
  match c.kind() {
    TConstruct(_, [_, c]) =>
      prim_glob_of_token(token_kind, ty, loc, env, sigma, to_post, c)
    TConstruct(_, [_]) =>
      prim_no_such_prim_token(uninterpreted_token_kind, loc?, ty)
    _ => {
      let c = c.repr()
      @lib.Loc::raise_with_loc(
        PrimTokenNotationError(
          token_kind,
          env,
          sigma,
          UnexpectedNonOptionTerm(c),
        ),
        loc?,
      )
    }
  }
}

///|
/// [interp_error]
fn prim_interp_error(
  uninterpreted_token_kind : String,
  token_kind : String,
  ty : @library.Qualid,
  loc : @lib.Loc?,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  to_post : Array[
    @list.List[(@kernel.GlobRef, @kernel.GlobRef, @list.List[ToPostArg])],
  ],
  c : PrimTokenValue,
) -> @pretyping.GlobConstr raise {
  match c.kind() {
    TConstruct({ idx: 1, .. }, [_, _, c]) =>
      prim_glob_of_token(token_kind, ty, loc, env, sigma, to_post, c)
    TConstruct({ idx: 2, .. }, [_, _, msg]) => {
      let errmsg = @engine.Internal::print_constr_env(env, sigma, msg.repr())
      prim_no_such_prim_token(uninterpreted_token_kind, loc?, errmsg~, ty)
    }
    _ => {
      let c = c.repr()
      @lib.Loc::raise_with_loc(
        PrimTokenNotationError(
          token_kind,
          env,
          sigma,
          UnexpectedNonOptionTerm(c),
        ),
        loc?,
      )
    }
  }
}

///|
/// [uninterp_option]
fn prim_uninterp_option(c : PrimTokenValue) -> PrimTokenValue raise {
  match c.kind() {
    TConstruct(_, [_, x]) => x
    _ => raise PrimNotAValidPrimToken
  }
}

///|
/// [uninterp_error]
fn prim_uninterp_error(c : PrimTokenValue) -> PrimTokenValue raise {
  match c.kind() {
    TConstruct({ idx: 1, .. }, [_, _, x]) => x
    _ => raise PrimNotAValidPrimToken
  }
}

///|
/// [Type_errors.TypeError _ | Pretype_errors.PretypeError _] (possibly with
/// a location attached).
fn prim_is_type_or_pretype_error(e : Error) -> Bool {
  match e {
    @kernel.TypeError(_) | @pretyping.PretypeError(_) => true
    @lib.LocatedError(_, e) => prim_is_type_or_pretype_error(e)
    _ => false
  }
}

///|
/// [PrimTokenNotation.uninterp to_raw o n]
fn[T, W, R] prim_uninterp(
  to_raw : ((T, PrimTokenValue)) -> R raise,
  o : PrimTokenNotationObj[T, W],
  n : @pretyping.GlobConstr,
) -> R? raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  let (sigma, of_ty) = sigma.fresh_global(env, o.of_ty)
  try {
    let (sigma, n) = prim_constr_of_glob(o.to_post, env, sigma, n)
    let (sigma, of_ty) = prim_type_judgment(env, sigma, of_ty)
    let (sigma, n) = prim_type_judgment(env, sigma, n)
    let c = prim_eval_constr_app(env, sigma, of_ty, n)
    let c = match o.of_kind.1 {
      OptDirect => c
      OptOption => prim_uninterp_option(c)
      OptError => prim_uninterp_error(c)
    }
    Some(to_raw((o.of_kind.0, c)))
  } catch {
    // cf. eval_constr_app
    e if prim_is_type_or_pretype_error(e) => None
    // all other functions except NumTok.Signed.of_bigint
    PrimNotAValidPrimToken => None
    e => raise e
  }
}

// Registration -----------------------------------------------------------------

///|
/// [hashtbl_check_and_set]
fn[V] prim_hashtbl_check_and_set(
  allow_overwrite : Bool,
  uid : String,
  f : V,
  h : Map[String, V],
  eq : (V, V) -> Bool,
) -> Unit raise @lib.UserError {
  match h.get(uid) {
    None => h.set(uid, f)
    Some(_) if allow_overwrite => h.set(uid, f)
    Some(g) if eq(f, g) => ()
    _ =>
      @lib.user_err(
        @lib.str("Unique identifier ") +
        @lib.str(uid) +
        @lib.str(
          " already used to register a number or string (un)interpreter.",
        ),
      )
  }
}

///|
/// [register_gen_interpretation]
fn prim_register_gen_interpretation(
  allow_overwrite : Bool,
  uid : String,
  interp : PrimInterpreter,
  uninterp : PrimUninterpreter,
) -> PrimTokenUid raise @lib.UserError {
  prim_hashtbl_check_and_set(
    allow_overwrite, uid, interp, prim_token_interpreters, prim_interp_eq,
  )
  prim_hashtbl_check_and_set(
    allow_overwrite, uid, uninterp, prim_token_uninterpreters, prim_uninterp_eq,
  )
  { uid, }
}

///|
/// [register_rawnumeral_interpretation ?allow_overwrite uid (interp, uninterp)]
pub fn register_rawnumeral_interpretation(
  uid : String,
  interp : PrimTokenInterpretation[Rawnum],
  allow_overwrite~ : Bool = false,
) -> PrimTokenUid raise @lib.UserError {
  prim_register_gen_interpretation(
    allow_overwrite,
    uid,
    RawNumInterp(interp.0),
    RawNumUninterp(interp.1),
  )
}

///|
/// [register_bignumeral_interpretation ?allow_overwrite uid (interp, uninterp)]
pub fn register_bignumeral_interpretation(
  uid : String,
  interp : PrimTokenInterpretation[@bigint.BigInt],
  allow_overwrite~ : Bool = false,
) -> PrimTokenUid raise @lib.UserError {
  prim_register_gen_interpretation(
    allow_overwrite,
    uid,
    BigNumInterp(interp.0),
    BigNumUninterp(interp.1),
  )
}

///|
/// [register_string_interpretation ?allow_overwrite uid (interp, uninterp)]
pub fn register_string_interpretation(
  uid : String,
  interp : PrimTokenInterpretation[String],
  allow_overwrite~ : Bool = false,
) -> PrimTokenUid raise @lib.UserError {
  prim_register_gen_interpretation(
    allow_overwrite,
    uid,
    StringInterp(interp.0),
    StringUninterp(interp.1),
  )
}

///|
/// [subst_obj] of [subst_prim_token_interp_info]
fn[T, W] prim_subst_obj(
  subst : @kernel.Substitution,
  o : PrimTokenNotationObj[T, W],
) -> PrimTokenNotationObj[T, W] {
  let subst_ref = r => @library.subst_global_reference(subst, r)
  let subst_arg = (a : ToPostArg) => {
    match a {
      ToPostCheck(c) => ToPostCheck(@kernel.subst_mps(subst, c))
      ToPostCopy | ToPostAs(_) | ToPostHole(_) => a
    }
  }
  let subst_post = (
    p : (@kernel.GlobRef, @kernel.GlobRef, @list.List[ToPostArg]),
  ) => {
    let (f, t, args) = p
    (subst_ref(f), subst_ref(t), args.map(subst_arg))
  }
  {
    ..o,
    to_ty: subst_ref(o.to_ty),
    of_ty: subst_ref(o.of_ty),
    to_post: o.to_post.map(l => l.map(subst_post)),
  }
}

///|
/// [subst_prim_token_interp_info]
pub fn subst_prim_token_interp_info(
  subst : @kernel.Substitution,
  info : PrimTokenInterpInfo,
) -> PrimTokenInterpInfo {
  match info {
    Uid(_) => info
    NumberNotation(o) => NumberNotation(prim_subst_obj(subst, o))
    StringNotation(o) => StringNotation(prim_subst_obj(subst, o))
  }
}

///|
/// [do_interp ?loc info p]. Raises [@library.NotFound] when no
/// interpreter applies (unknown uid, token of the wrong kind).
pub fn do_interp(
  loc? : @lib.Loc,
  info : PrimTokenInterpInfo,
  p : PrimToken,
) -> @pretyping.GlobConstr raise {
  let interp = match info {
    Uid(uid) =>
      match prim_token_interpreters.get(uid.uid) {
        Some(i) => i
        None => raise @library.NotFound
      }
    NumberNotation(o) =>
      RawNumInterp((loc, n) => prim_numbers_interp(o, loc, n))
    StringNotation(o) =>
      StringInterp((loc, s) => prim_strings_interp(o, loc, s))
  }
  prim_inner_do_interp(loc, interp, p)
}

///|
/// [do_uninterp ~print_float info c]
pub fn do_uninterp(
  print_float~ : Bool,
  info : PrimTokenInterpInfo,
  c : @pretyping.GlobConstr,
) -> PrimToken? raise {
  try {
    let uninterp = match info {
      Uid(uid) =>
        match prim_token_uninterpreters.get(uid.uid) {
          Some(u) => u
          None => raise @library.NotFound
        }
      NumberNotation(o) =>
        RawNumUninterp(g => prim_numbers_uninterp(print_float, o, g))
      StringNotation(o) => StringUninterp(g => prim_strings_uninterp(o, g))
    }
    prim_inner_do_uninterp(uninterp, c)
  } catch {
    @library.NotFound => None
    e => raise e
  }
}

///|
/// [can_interp]
pub fn can_interp(uid : PrimTokenInterpInfo, n : PrimToken) -> Bool {
  match (n, uid) {
    (Number(_), NumberNotation(_)) => true
    (_, NumberNotation(_)) => false
    (String(_), StringNotation(_)) => true
    (_, StringNotation(_)) => false
    (_, Uid(uid)) => {
      let interp = prim_token_interpreters.get(uid.uid)
      match (n, interp) {
        (Number(_), Some(RawNumInterp(_) | BigNumInterp(_))) => true
        (String(_), Some(StringInterp(_))) => true
        _ => false
      }
    }
  }
}

///|
/// [int63_of_pos_bigint]: conversion from bigint to int63
/// ([Uint63.of_int64 (Z.to_int64 i)]).
pub fn int63_of_pos_bigint(i : @bigint.BigInt) -> Int64 {
  guard i.compare_int64(-0x8000000000000000L) >= 0 &&
    i.compare_int64(0x7FFFFFFFFFFFFFFFL) <= 0 else {
    abort("Z.to_int64: overflow")
  }
  @kernel.uint63_of_int64(i.to_int64())
}
