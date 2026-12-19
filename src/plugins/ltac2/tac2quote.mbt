// Port of plugins/ltac2/tac2quote.ml: syntactic quoting of expressions.
//
// Contrarily to Tac2ffi, which lives on the semantic level, this module
// manipulates pure syntax of Ltac2. Its main purpose is to write notations.
//
// MoonBit names of the public items (the names exported by Tac2ffi are
// prefixed with [quote_]):
// * [Tac2quote.constructor] is [quote_constructor], [thunk] is
//   [quote_thunk], [of_int] is [quote_of_int], [of_pair] is [quote_of_pair],
//   [of_tuple] is [quote_of_tuple], [of_ident] is [quote_of_ident],
//   [of_constr] is [quote_of_constr], [of_preterm] is [quote_of_preterm],
//   [of_list] is [quote_of_list], [of_reference] is [quote_of_reference];
//   the other functions keep their names ([of_anti], [of_variable],
//   [of_open_constr], [array_literal], [of_bindings], [of_intro_pattern],
//   [of_intro_patterns], [of_clause], [of_destruction_arg],
//   [of_induction_clause], [of_conversion], [of_orient], [of_rewriting],
//   [of_occurrences], [of_hintdb], [of_move_location], [of_module],
//   [of_hyp], [of_exact_hyp], [of_exact_var], [of_dispatch],
//   [of_strategy_flag], [of_pose], [of_assertion], [of_constr_matching],
//   [of_goal_matching], [of_format]), as do the witnesses [wit_pattern],
//   [wit_module], [wit_constr], [wit_open_constr], [wit_preterm];
//   [wit_ident] and [wit_reference] are [quote_wit_ident] and
//   [quote_wit_reference] (g_ltac2.mlg uses Stdarg's [wit_ident] and
//   [wit_reference] unqualified, as package-level aliases).
// * The submodule [Refs] is the prefix [refs_]: [Refs.t_unit] is
//   [refs_t_unit], [Refs.v_unit] is [refs_v_unit], [Refs.c_nil] is
//   [refs_c_nil], ..., [Refs.control_prefix] is [refs_control_prefix]. Its
//   items not exported by the .mli ([prefix_gen], [pattern_prefix],
//   [kername], [std_core], [rocq_core], ...) are private ([t2quote_*]).
//
// Deviations:
// * [('a, 'b) Arg.tag] is [ArgTag[A, B]] (tac2dyn.mbt); [CTacExt (wit, x)]
//   is [CTacExt(wit.inj_raw(x))]. [Pattern.uninstantiated_pattern] is
//   [@pretyping.UninstantiatedPattern], [Glob_term.glob_constr]
//   [@pretyping.GlobConstr], [Libnames.qualid] [@library.Qualid], the
//   quotation types are tac2qexpr.mbt's [Q*] types.
// * Functions that may raise a user error ([of_variable] and all the
//   quoters of syntax that may contain antiquotations, [check_pattern_id],
//   [make_red_flag], [of_format], the [Notation.find_scope] of
//   [of_open_constr_expected_istype]) raise. The higher-order quoters that
//   do not fail by themselves ([quote_of_pair], [quote_of_list],
//   [of_option]) are error-polymorphic in their callbacks ([raise?]).
// * OCaml's right-to-left evaluation of list literals and of the arguments
//   of an application is kept where two computations may raise (e.g.
//   [quote_of_list] quotes the tail before the head, [of_hyp_location] the
//   occurrences before the identifier).
// * [exception InvalidFormat] is the private suberror [T2quoteInvalidFormat].
//   [parse_format] scans the characters of the string (OCaml scans its
//   bytes; '%' and the format letters are ASCII, so the result is the same).
// * [Id.Map.bindings] (whose order is crucial) is [@kernel.id_map_bindings].

// Generic arguments ---------------------------------------------------------

///|
/// [wit_pattern]
pub let wit_pattern : ArgTag[
  @interp.ConstrExpr,
  @pretyping.UninstantiatedPattern,
] = ArgTag::create("pattern")

///|
/// [wit_reference]
pub let quote_wit_reference : ArgTag[QReference, @kernel.GlobRef] = ArgTag::create(
  "reference",
)

///|
/// [wit_module]
pub let wit_module : ArgTag[@library.Qualid, @kernel.ModPath] = ArgTag::create(
  "module",
)

///|
/// [wit_ident]
pub let quote_wit_ident : ArgTag[String, String] = ArgTag::create("ident")

///|
/// [wit_constr]
pub let wit_constr : ArgTag[@interp.ConstrExpr, @pretyping.GlobConstr] = ArgTag::create(
  "constr",
)

///|
/// [wit_open_constr]
pub let wit_open_constr : ArgTag[@interp.ConstrExpr, @pretyping.GlobConstr] = ArgTag::create(
  "open_constr",
)

///|
/// [wit_preterm]
pub let wit_preterm : ArgTag[
  @interp.ConstrExpr,
  (@sorted_set.SortedSet[String], @pretyping.GlobConstr),
] = ArgTag::create("preterm")

// Refs ----------------------------------------------------------------------

///|
/// [Refs.prefix_gen n]
fn t2quote_prefix_gen(n : String) -> @kernel.ModPath {
  MPfile(@kernel.DirPath::make(["Ltac2", n]))
}

///|
/// [Refs.control_prefix]
pub let refs_control_prefix : @kernel.ModPath = t2quote_prefix_gen("Control")

///|
/// [Refs.pattern_prefix]
let t2quote_pattern_prefix : @kernel.ModPath = t2quote_prefix_gen("Pattern")

///|
/// [Refs.array_prefix]
let t2quote_array_prefix : @kernel.ModPath = t2quote_prefix_gen("Array")

///|
/// [Refs.constr_prefix]
let t2quote_constr_prefix : @kernel.ModPath = t2quote_prefix_gen("Constr")

///|
/// [Refs.format_prefix]
let t2quote_format_prefix : @kernel.ModPath = MPdot(
  t2quote_prefix_gen("Message"),
  "Format",
)

///|
/// [Refs.kername prefix n]
fn t2quote_kername(prefix : @kernel.ModPath, n : String) -> @kernel.KerName {
  @kernel.KerName::make(prefix, n)
}

///|
/// [Refs.std_core n]
fn t2quote_std_core(n : String) -> @kernel.KerName {
  t2quote_kername(std_prefix, n)
}

///|
/// [Refs.rocq_core n]
fn t2quote_rocq_core(n : String) -> @kernel.KerName {
  t2quote_kername(rocq_prefix, n)
}

///|
/// [Refs.control_core n]
fn t2quote_control_core(n : String) -> @kernel.KerName {
  t2quote_kername(refs_control_prefix, n)
}

///|
/// [Refs.pattern_core n]
fn t2quote_pattern_core(n : String) -> @kernel.KerName {
  t2quote_kername(t2quote_pattern_prefix, n)
}

///|
/// [Refs.t_unit]
pub let refs_t_unit : @kernel.KerName = t2quote_rocq_core("unit")

///|
/// [Refs.v_unit]
pub let refs_v_unit : Valexpr = of_unit(())

///|
/// [Refs.t_int]
pub let refs_t_int : @kernel.KerName = t2quote_rocq_core("int")

///|
/// [Refs.t_string]
pub let refs_t_string : @kernel.KerName = t2quote_rocq_core("string")

///|
/// [Refs.t_array]
pub let refs_t_array : @kernel.KerName = t2quote_rocq_core("array")

///|
/// [Refs.t_list]
pub let refs_t_list : @kernel.KerName = t2quote_rocq_core("list")

///|
/// [Refs.t_constr]
pub let refs_t_constr : @kernel.KerName = t2quote_rocq_core("constr")

///|
/// [Refs.t_preterm]
pub let refs_t_preterm : @kernel.KerName = t2quote_rocq_core("preterm")

///|
/// [Refs.t_pattern]
pub let refs_t_pattern : @kernel.KerName = t2quote_rocq_core("pattern")

///|
/// [Refs.t_ident]
pub let refs_t_ident : @kernel.KerName = t2quote_rocq_core("ident")

///|
/// [Refs.t_option]
pub let refs_t_option : @kernel.KerName = t2quote_rocq_core("option")

///|
/// [Refs.t_exn]
pub let refs_t_exn : @kernel.KerName = t2quote_rocq_core("exn")

///|
/// [Refs.t_reference]
pub let refs_t_reference : @kernel.KerName = t2quote_std_core("reference")

///|
/// [Refs.t_module]
pub let refs_t_module : @kernel.KerName = t2quote_kername(
  t2quote_prefix_gen("Module"),
  "t",
)

///|
/// [Refs.c_nil]
pub let refs_c_nil : @kernel.KerName = t2quote_rocq_core("[]")

///|
/// [Refs.c_cons]
pub let refs_c_cons : @kernel.KerName = t2quote_rocq_core("::")

///|
/// [Refs.c_none]
pub let refs_c_none : @kernel.KerName = t2quote_rocq_core("None")

///|
/// [Refs.c_some]
pub let refs_c_some : @kernel.KerName = t2quote_rocq_core("Some")

///|
/// [Refs.t_bool]
pub let refs_t_bool : @kernel.KerName = t2quote_rocq_core("bool")

///|
/// [Refs.c_true]
pub let refs_c_true : @kernel.KerName = t2quote_rocq_core("true")

///|
/// [Refs.c_false]
pub let refs_c_false : @kernel.KerName = t2quote_rocq_core("false")

// Quoters -------------------------------------------------------------------

///|
/// [in_constr mods n]
fn t2quote_in_constr(mods : @list.List[String], n : String) -> @kernel.KerName {
  let mp = mods.fold(init=t2quote_constr_prefix, (mp, mod_) => MPdot(mp, mod_))
  t2quote_kername(mp, n)
}

///|
/// [global_ref ?loc kn]
fn t2quote_global_ref(loc? : @lib.Loc, kn : @kernel.KerName) -> RawTacexpr {
  @lib.CAst::make(loc?, CTacRef(AbsKn(TacConstant(kn))))
}

///|
/// [constructor ?loc kn args]
pub fn quote_constructor(
  loc? : @lib.Loc,
  kn : @kernel.KerName,
  args : @list.List[RawTacexpr],
) -> RawTacexpr {
  let cst = @lib.CAst::make(loc?, CTacCst(AbsKn(Other(kn))))
  if args.is_empty() {
    cst
  } else {
    @lib.CAst::make(loc?, CTacApp(cst, args))
  }
}

///|
/// [std_constructor ?loc name args]
fn t2quote_std_constructor(
  loc? : @lib.Loc,
  name : String,
  args : @list.List[RawTacexpr],
) -> RawTacexpr {
  quote_constructor(loc?, t2quote_std_core(name), args)
}

///|
/// [std_proj ?loc name]
fn t2quote_std_proj(name : String) -> OrRelid[@kernel.KerName] {
  AbsKn(t2quote_std_core(name))
}

///|
/// [thunk e]
pub fn quote_thunk(e : RawTacexpr) -> RawTacexpr {
  let t_unit = t2quote_rocq_core("unit")
  let loc = e.loc
  let ty = @lib.CAst::make(loc?, CTypRef(AbsKn(Other(t_unit)), @list.List([])))
  let pat = @lib.CAst::make(loc?, CPatVar(Anonymous))
  let pat = @lib.CAst::make(loc?, CPatCnv(pat, ty))
  @lib.CAst::make(loc?, CTacFun(@list.List([pat]), e))
}

///|
/// [of_pair f g {loc; v = (e1, e2)}]
pub fn[A, B] quote_of_pair(
  f : (A) -> RawTacexpr raise?,
  g : (B) -> RawTacexpr raise?,
  p : @lib.CAst[(A, B)],
) -> RawTacexpr raise? {
  let loc = p.loc
  let (e1, e2) = p.v
  let a2 = g(e2)
  let a1 = f(e1)
  @lib.CAst::make(
    loc?,
    CTacApp(
      @lib.CAst::make(loc?, CTacCst(AbsKn(Tuple(2)))),
      @list.List([a1, a2]),
    ),
  )
}

///|
/// [of_tuple ?loc el]
pub fn quote_of_tuple(
  loc? : @lib.Loc,
  el : @list.List[RawTacexpr],
) -> RawTacexpr {
  match el {
    Empty => @lib.CAst::make(loc?, CTacCst(AbsKn(Tuple(0))))
    More(e, tail=Empty) => e
    el => {
      let len = el.length()
      @lib.CAst::make(
        loc?,
        CTacApp(@lib.CAst::make(loc?, CTacCst(AbsKn(Tuple(len)))), el),
      )
    }
  }
}

///|
/// [of_string {loc; v = n}]
fn t2quote_of_string(n : @lib.CAst[String]) -> RawTacexpr {
  @lib.CAst::make(loc?=n.loc, CTacAtm(AtmStr(n.v)))
}

///|
/// [of_int {loc; v = n}]
pub fn quote_of_int(n : @lib.CAst[Int32]) -> RawTacexpr {
  @lib.CAst::make(loc?=n.loc, CTacAtm(AtmInt(n.v)))
}

///|
/// [of_option ?loc f opt]
fn[A] t2quote_of_option(
  loc? : @lib.Loc,
  f : (A) -> RawTacexpr raise?,
  opt : A?,
) -> RawTacexpr raise? {
  match opt {
    None => quote_constructor(loc?, t2quote_rocq_core("None"), @list.List([]))
    Some(e) =>
      quote_constructor(loc?, t2quote_rocq_core("Some"), @list.List([f(e)]))
  }
}

///|
/// [inj_wit ?loc wit x]
fn[A, B] t2quote_inj_wit(
  loc? : @lib.Loc,
  wit : ArgTag[A, B],
  x : A,
) -> RawTacexpr {
  @lib.CAst::make(loc?, CTacExt(wit.inj_raw(x)))
}

///|
/// [of_variable {loc; v = id}]
pub fn of_variable(id : @lib.CAst[String]) -> RawTacexpr raise {
  let loc = id.loc
  let id = id.v
  let qid = @library.qualid_of_ident(loc?, id)
  if is_constructor(qid) {
    @lib.user_err(
      loc?,
      @lib.str("Invalid identifier") +
      @lib.spc() +
      @lib.str(id) +
      @lib.spc() +
      @lib.str("classifying as an Ltac2 constructor"),
    )
  } else {
    @lib.CAst::make(loc?, CTacRef(RelId(qid)))
  }
}

///|
/// [of_anti f x]
pub fn[A] of_anti(
  f : (A) -> RawTacexpr raise,
  x : OrAnti[A],
) -> RawTacexpr raise {
  match x {
    QExpr(x) => f(x)
    QAnti(id) => of_variable(id)
  }
}

///|
/// [of_ident {loc; v = id}]
pub fn quote_of_ident(id : @lib.CAst[String]) -> RawTacexpr {
  t2quote_inj_wit(loc?=id.loc, quote_wit_ident, id.v)
}

///|
/// [quote_constr ?(delimiters = []) c]
fn t2quote_quote_constr(
  delimiters~ : @list.List[String] = @list.List([]),
  c : @interp.ConstrExpr,
) -> @interp.ConstrExpr {
  let loc = @interp.constr_loc(c)
  delimiters.fold(init=c, (c, d) => {
    @lib.CAst::make(loc?, @interp.CDelimiters(DelimUnboundedScope, d, c))
  })
}

///|
/// [of_constr ?delimiters c]
pub fn quote_of_constr(
  delimiters? : @list.List[String],
  c : @interp.ConstrExpr,
) -> RawTacexpr {
  let loc = @interp.constr_loc(c)
  let c = t2quote_quote_constr(delimiters?, c)
  t2quote_inj_wit(loc?, wit_constr, c)
}

///|
/// [of_open_constr ?delimiters c]
pub fn of_open_constr(
  delimiters? : @list.List[String],
  c : @interp.ConstrExpr,
) -> RawTacexpr {
  let loc = @interp.constr_loc(c)
  let c = t2quote_quote_constr(delimiters?, c)
  t2quote_inj_wit(loc?, wit_open_constr, c)
}

///|
/// [of_preterm ?delimiters c]
pub fn quote_of_preterm(
  delimiters? : @list.List[String],
  c : @interp.ConstrExpr,
) -> RawTacexpr {
  let loc = @interp.constr_loc(c)
  let c = t2quote_quote_constr(delimiters?, c)
  t2quote_inj_wit(loc?, wit_preterm, c)
}

///|
/// [of_open_constr_expected_istype c]
fn t2quote_of_open_constr_expected_istype(
  c : @interp.ConstrExpr,
) -> RawTacexpr raise {
  let c = t2quote_quote_constr(c)
  let loc = c.loc
  let mk = (e : RawTacexprR) => @lib.CAst::make(loc?, e)
  let c = {
    let sc = @interp.current_type_scope_names()
    let delim = []
    for sc in sc {
      match @interp.scope_delimiters(@interp.find_scope(sc)) {
        Some(d) => delim.push(d)
        None => ()
      }
    }
    // Not sure if this puts the delimiters in the correct order, usually we
    // have just "type"
    delim.fold(init=c, (c, delim) => {
      @lib.CAst::make(loc?, @interp.CDelimiters(DelimOnlyTmpScope, delim, c))
    })
  }
  let c = t2quote_inj_wit(loc?, wit_preterm, c)
  let gref = (n : @kernel.KerName) => t2quote_global_ref(loc?, n)
  mk(
    CTacApp(
      gref(t2quote_in_constr(@list.List(["Pretype"]), "pretype")),
      @list.List([
        mk(
          CTacApp(
            gref(
              t2quote_in_constr(
                @list.List(["Pretype", "Flags"]),
                "open_constr_flags_with_tc_kn",
              ),
            ),
            @list.List([quote_of_tuple(loc?, @list.List([]))]),
          ),
        ),
        gref(t2quote_in_constr(@list.List(["Pretype"]), "expected_istype")),
        c,
      ]),
    ),
  )
}

///|
/// [of_bool ?loc b]
fn t2quote_of_bool(loc? : @lib.Loc, b : Bool) -> RawTacexpr {
  let c = if b { t2quote_rocq_core("true") } else { t2quote_rocq_core("false") }
  quote_constructor(loc?, c, @list.List([]))
}

///|
/// [of_list ?loc f l]: the tail is quoted before the head (OCaml's
/// right-to-left evaluation).
pub fn[A] quote_of_list(
  loc? : @lib.Loc,
  f : (A) -> RawTacexpr raise?,
  l : @list.List[A],
) -> RawTacexpr raise? {
  match l {
    Empty => quote_constructor(t2quote_rocq_core("[]"), @list.List([]))
    More(e, tail=l) => {
      let tl = quote_of_list(loc?, f, l)
      let hd = f(e)
      quote_constructor(loc?, t2quote_rocq_core("::"), @list.List([hd, tl]))
    }
  }
}

///|
/// [array_literal ?loc a]
pub fn array_literal(loc? : @lib.Loc, a : @list.List[RawTacexpr]) -> RawTacexpr {
  if a.is_empty() {
    t2quote_global_ref(loc?, t2quote_kername(t2quote_array_prefix, "empty"))
  } else {
    let of_list_kn = t2quote_global_ref(
      loc?,
      t2quote_kername(t2quote_array_prefix, "of_list"),
    )
    @lib.CAst::make(
      loc?,
      CTacApp(of_list_kn, @list.List([quote_of_list(loc?, x => x, a)])),
    )
  }
}

///|
/// [of_qhyp {loc; v = h}]
fn t2quote_of_qhyp(h : @lib.CAst[QQuantifiedHypothesis]) -> RawTacexpr {
  let loc = h.loc
  match h.v {
    QAnonHyp(n) =>
      t2quote_std_constructor(loc?, "AnonHyp", @list.List([quote_of_int(n)]))
    QNamedHyp(id) =>
      t2quote_std_constructor(
        loc?,
        "NamedHyp",
        @list.List([quote_of_ident(id)]),
      )
  }
}

///|
/// [of_bindings {loc; v = b}]
pub fn of_bindings(b : QBindings) -> RawTacexpr raise {
  let loc = b.loc
  match b.v {
    QNoBindings => t2quote_std_constructor(loc?, "NoBindings", @list.List([]))
    QImplicitBindings(tl) =>
      t2quote_std_constructor(
        loc?,
        "ImplicitBindings",
        @list.List([quote_of_list(loc?, c => of_open_constr(c), tl)]),
      )
    QExplicitBindings(tl) => {
      let map = (
        e : @lib.CAst[
          (OrAnti[@lib.CAst[QQuantifiedHypothesis]], @interp.ConstrExpr),
        ],
      ) => {
        quote_of_pair(
          q => of_anti(x => t2quote_of_qhyp(x), q),
          c => of_open_constr(c),
          e,
        )
      }
      t2quote_std_constructor(
        loc?,
        "ExplicitBindings",
        @list.List([quote_of_list(loc?, map, tl)]),
      )
    }
  }
}

///|
/// [of_constr_with_bindings c]
fn t2quote_of_constr_with_bindings(c : QConstrWithBindings) -> RawTacexpr raise {
  let f : (@interp.ConstrExpr) -> RawTacexpr raise = c => of_open_constr(c)
  quote_of_pair(f, of_bindings, c)
}

///|
/// [of_intro_pattern {loc; v = pat}]
pub fn of_intro_pattern(pat : QIntroPattern) -> RawTacexpr raise {
  let loc = pat.loc
  match pat.v {
    QIntroForthcoming(b) =>
      t2quote_std_constructor(
        loc?,
        "IntroForthcoming",
        @list.List([t2quote_of_bool(b)]),
      )
    QIntroNaming(iname) =>
      t2quote_std_constructor(
        loc?,
        "IntroNaming",
        @list.List([t2quote_of_intro_pattern_naming(iname)]),
      )
    QIntroAction(iact) =>
      t2quote_std_constructor(
        loc?,
        "IntroAction",
        @list.List([t2quote_of_intro_pattern_action(iact)]),
      )
  }
}

///|
/// [of_intro_pattern_naming {loc; v = pat}]
fn t2quote_of_intro_pattern_naming(
  pat : QIntroPatternNaming,
) -> RawTacexpr raise {
  let loc = pat.loc
  match pat.v {
    QIntroIdentifier(id) =>
      t2quote_std_constructor(
        loc?,
        "IntroIdentifier",
        @list.List([of_anti(x => quote_of_ident(x), id)]),
      )
    QIntroFresh(id) =>
      t2quote_std_constructor(
        loc?,
        "IntroFresh",
        @list.List([of_anti(x => quote_of_ident(x), id)]),
      )
    QIntroAnonymous =>
      t2quote_std_constructor(loc?, "IntroAnonymous", @list.List([]))
  }
}

///|
/// [of_intro_pattern_action {loc; v = pat}]
fn t2quote_of_intro_pattern_action(
  pat : QIntroPatternAction,
) -> RawTacexpr raise {
  let loc = pat.loc
  match pat.v {
    QIntroWildcard =>
      t2quote_std_constructor(loc?, "IntroWildcard", @list.List([]))
    QIntroOrAndPattern(pat) =>
      t2quote_std_constructor(
        loc?,
        "IntroOrAndPattern",
        @list.List([t2quote_of_or_and_intro_pattern(pat)]),
      )
    QIntroInjection(il) =>
      t2quote_std_constructor(
        loc?,
        "IntroInjection",
        @list.List([of_intro_patterns(il)]),
      )
    QIntroApplyOn(c, i) => {
      let i = of_intro_pattern(i)
      let c = quote_thunk(of_open_constr(c))
      t2quote_std_constructor(loc?, "IntroApplyOn", @list.List([c, i]))
    }
    QIntroRewrite(b) =>
      t2quote_std_constructor(
        loc?,
        "IntroRewrite",
        @list.List([t2quote_of_bool(loc?, b)]),
      )
  }
}

///|
/// [of_or_and_intro_pattern {loc; v = pat}]
fn t2quote_of_or_and_intro_pattern(
  pat : QOrAndIntroPattern,
) -> RawTacexpr raise {
  let loc = pat.loc
  match pat.v {
    QIntroOrPattern(ill) =>
      t2quote_std_constructor(
        loc?,
        "IntroOrPattern",
        @list.List([quote_of_list(loc?, of_intro_patterns, ill)]),
      )
    QIntroAndPattern(il) =>
      t2quote_std_constructor(
        loc?,
        "IntroAndPattern",
        @list.List([of_intro_patterns(il)]),
      )
  }
}

///|
/// [of_intro_patterns {loc; v = l}]
pub fn of_intro_patterns(
  l : @lib.CAst[@list.List[QIntroPattern]],
) -> RawTacexpr raise {
  quote_of_list(loc?=l.loc, of_intro_pattern, l.v)
}

///|
/// [of_hyp_location_flag ?loc flag]
fn t2quote_of_hyp_location_flag(
  loc? : @lib.Loc,
  flag : @pretyping.HypLocationFlag,
) -> RawTacexpr {
  match flag {
    InHyp => t2quote_std_constructor(loc?, "InHyp", @list.List([]))
    InHypTypeOnly =>
      t2quote_std_constructor(loc?, "InHypTypeOnly", @list.List([]))
    InHypValueOnly =>
      t2quote_std_constructor(loc?, "InHypValueOnly", @list.List([]))
  }
}

///|
/// [of_occurrences {loc; v = occ}]
pub fn of_occurrences(occ : QOccurrences) -> RawTacexpr raise {
  let loc = occ.loc
  match occ.v {
    QAllOccurrences =>
      t2quote_std_constructor(loc?, "AllOccurrences", @list.List([]))
    QAllOccurrencesBut(occs) => {
      let map = (occ : OrAnti[@lib.CAst[Int32]]) => {
        of_anti(x => quote_of_int(x), occ)
      }
      let occs = quote_of_list(loc?, map, occs)
      t2quote_std_constructor(loc?, "AllOccurrencesBut", @list.List([occs]))
    }
    QNoOccurrences =>
      t2quote_std_constructor(loc?, "NoOccurrences", @list.List([]))
    QOnlyOccurrences(occs) => {
      let map = (occ : OrAnti[@lib.CAst[Int32]]) => {
        of_anti(x => quote_of_int(x), occ)
      }
      let occs = quote_of_list(loc?, map, occs)
      t2quote_std_constructor(loc?, "OnlyOccurrences", @list.List([occs]))
    }
  }
}

///|
/// [of_hyp_location ?loc ((occs, id), flag)]
fn t2quote_of_hyp_location(
  loc? : @lib.Loc,
  hl : QHypLocation,
) -> RawTacexpr raise {
  let ((occs, id), flag) = hl
  let f = t2quote_of_hyp_location_flag(loc?, flag)
  let o = of_occurrences(occs)
  let i = of_anti(x => quote_of_ident(x), id)
  quote_of_tuple(loc?, @list.List([i, o, f]))
}

///|
/// [of_clause {loc; v = cl}]
pub fn of_clause(cl : QClause) -> RawTacexpr raise {
  let loc = cl.loc
  let cl = cl.v
  let hyps = t2quote_of_option(
    loc?,
    l => quote_of_list(loc?, h => t2quote_of_hyp_location(h), l),
    cl.q_onhyps,
  )
  let concl = of_occurrences(cl.q_concl_occs)
  @lib.CAst::make(
    loc?,
    CTacRec(
      None,
      @list.List([
        (t2quote_std_proj("on_hyps"), hyps),
        (t2quote_std_proj("on_concl"), concl),
      ]),
    ),
  )
}

///|
/// [of_destruction_arg {loc; v = arg}]
pub fn of_destruction_arg(arg : QDestructionArg) -> RawTacexpr raise {
  let loc = arg.loc
  match arg.v {
    QElimOnConstr(c) => {
      let arg = quote_thunk(t2quote_of_constr_with_bindings(c))
      t2quote_std_constructor(loc?, "ElimOnConstr", @list.List([arg]))
    }
    QElimOnIdent(id) =>
      t2quote_std_constructor(
        loc?,
        "ElimOnIdent",
        @list.List([quote_of_ident(id)]),
      )
    QElimOnAnonHyp(n) =>
      t2quote_std_constructor(
        loc?,
        "ElimOnAnonHyp",
        @list.List([quote_of_int(n)]),
      )
  }
}

///|
/// [of_induction_clause {loc; v = cl}]
pub fn of_induction_clause(cl : QInductionClause) -> RawTacexpr raise {
  let loc = cl.loc
  let cl = cl.v
  let arg = of_destruction_arg(cl.indcl_arg)
  let eqn = t2quote_of_option(
    loc?,
    t2quote_of_intro_pattern_naming,
    cl.indcl_eqn,
  )
  let as_ = t2quote_of_option(
    loc?,
    t2quote_of_or_and_intro_pattern,
    cl.indcl_as,
  )
  let in_ = t2quote_of_option(loc?, of_clause, cl.indcl_in)
  @lib.CAst::make(
    loc?,
    CTacRec(
      None,
      @list.List([
        (t2quote_std_proj("indcl_arg"), arg),
        (t2quote_std_proj("indcl_eqn"), eqn),
        (t2quote_std_proj("indcl_as"), as_),
        (t2quote_std_proj("indcl_in"), in_),
      ]),
    ),
  )
}

///|
/// [check_pattern_id ?loc id]
fn t2quote_check_pattern_id(loc? : @lib.Loc, id : String) -> Unit raise {
  if is_constructor(@library.qualid_of_ident(id)) {
    @lib.user_err(
      loc?,
      @lib.str("Invalid pattern binding name ") + @lib.str(id),
    )
  }
}

///|
/// [pattern_vars pat]
fn t2quote_pattern_vars(
  pat : @interp.ConstrExpr,
) -> @sorted_map.SortedMap[String, @lib.Loc?] raise {
  fn aux(
    _u : Unit,
    accu : @sorted_map.SortedMap[String, @lib.Loc?],
    pat : @interp.ConstrExpr,
  ) -> @sorted_map.SortedMap[String, @lib.Loc?] raise {
    match pat.v {
      CPatVar(id) | CEvar({ v: id, .. }, Empty) => {
        let loc = pat.loc
        t2quote_check_pattern_id(loc?, id)
        accu.insert(id, loc)
      }
      _ => {
        let g : (String, Unit) -> Unit raise = (_, _) => ()
        @interp.fold_constr_expr_with_binders(g, aux, (), accu, pat)
      }
    }
  }

  aux((), @sorted_map.SortedMap::empty(), pat)
}

///|
/// [abstract_vars loc ?typ vars tac]
fn t2quote_abstract_vars(
  loc : @lib.Loc?,
  typ? : RawTypexpr,
  vars : @list.List[@lib.CAst[@kernel.Name]],
  tac : RawTacexpr,
) -> RawTacexpr raise {
  let get_name = (na : @lib.CAst[@kernel.Name]) => {
    match na.v {
      Name(id) => Some(@lib.CAst::make(loc?=na.loc, id))
      Anonymous => None
    }
  }
  let mut def = None
  for na in vars {
    if get_name(na) is Some(id) {
      def = Some(id)
      break
    }
  }
  let (na, tac) = match def {
    None => (@kernel.Name::Anonymous, tac)
    Some(id0) => {
      // Trick: in order not to shadow a variable nor to choose an arbitrary
      // name, we reuse one which is going to be shadowed by the matched
      // variables anyways.
      let mut n = 0
      let mut accu : @list.List[(RawPatexpr, RawTacexpr)] = @list.List([])
      for v in vars {
        let loc = v.loc
        match v.v {
          Anonymous => n = n + 1
          Name(_) => {
            let get = t2quote_global_ref(
              loc?,
              t2quote_kername(t2quote_array_prefix, "get"),
            )
            let a2 = quote_of_int(@lib.CAst::make(loc?, n))
            let a1 = of_variable(id0)
            let e = @lib.CAst::make(loc?, CTacApp(get, @list.List([a1, a2])))
            accu = accu.prepend((@lib.CAst::make(loc?, CPatVar(v.v)), e))
            n = n + 1
          }
        }
      }
      let tac = @lib.CAst::make(loc?, CTacLet(false, accu, tac))
      (@kernel.Name::Name(id0.v), tac)
    }
  }
  let pat = @lib.CAst::make(loc?, CPatVar(na))
  let pat = match typ {
    None => pat
    Some(typ) => {
      let t_array = t2quote_rocq_core("array")
      let typ = @lib.CAst::make(
        loc?,
        CTypRef(AbsKn(Other(t_array)), @list.List([typ])),
      )
      @lib.CAst::make(loc?, CPatCnv(pat, typ))
    }
  }
  @lib.CAst::make(loc?, CTacFun(@list.List([pat]), tac))
}

///|
/// [of_pattern p]
fn t2quote_of_pattern(p : @interp.ConstrExpr) -> RawTacexpr {
  t2quote_inj_wit(loc?=p.loc, wit_pattern, p)
}

///|
/// The names bound by the variables of a pattern, in OCaml's order of
/// [Id.Map.bindings].
fn t2quote_names_of_vars(
  vars : @sorted_map.SortedMap[String, @lib.Loc?],
) -> @list.List[@lib.CAst[@kernel.Name]] {
  @list.List(
    @kernel.id_map_bindings(vars).map(p => {
      let (id, loc) = p
      @lib.CAst::make(loc?, @kernel.Name::Name(id))
    }),
  )
}

///|
/// [of_conversion {loc; v = c}]
pub fn of_conversion(c : QConversion) -> RawTacexpr raise {
  let loc = c.loc
  match c.v {
    QConvert(c) => {
      let pat = t2quote_of_option(loc?, t2quote_of_pattern, None)
      let c = @lib.CAst::make(
        loc?,
        CTacFun(
          @list.List([@lib.CAst::make(loc?, CPatVar(Anonymous))]),
          quote_of_constr(c),
        ),
      )
      quote_of_tuple(loc?, @list.List([pat, c]))
    }
    QConvertWith(pat, c) => {
      let vars = t2quote_pattern_vars(pat)
      let pat = t2quote_of_option(loc?, t2quote_of_pattern, Some(pat))
      let c = quote_of_constr(c)
      // Order is critical here
      let vars = t2quote_names_of_vars(vars)
      let c = t2quote_abstract_vars(loc, vars, c)
      quote_of_tuple(@list.List([pat, c]))
    }
  }
}

///|
/// [of_repeat {loc; v = r}]
fn t2quote_of_repeat(r : QMulti) -> RawTacexpr {
  let loc = r.loc
  match r.v {
    QPrecisely(n) =>
      t2quote_std_constructor(loc?, "Precisely", @list.List([quote_of_int(n)]))
    QUpTo(n) =>
      t2quote_std_constructor(loc?, "UpTo", @list.List([quote_of_int(n)]))
    QRepeatStar => t2quote_std_constructor(loc?, "RepeatStar", @list.List([]))
    QRepeatPlus => t2quote_std_constructor(loc?, "RepeatPlus", @list.List([]))
  }
}

///|
/// [of_orient {loc; v = b}]
pub fn of_orient(b : QOrientation) -> RawTacexpr {
  let loc = b.loc
  let helper = (b : Bool) => {
    if b {
      t2quote_std_constructor(loc?, "LTR", @list.List([]))
    } else {
      t2quote_std_constructor(loc?, "RTL", @list.List([]))
    }
  }
  t2quote_of_option(loc?, helper, b.v)
}

///|
/// [of_rewriting {loc; v = rew}]
pub fn of_rewriting(rew : QRewriting) -> RawTacexpr raise {
  let loc = rew.loc
  let rew = rew.v
  let orient = of_orient(rew.rew_orient)
  let repeat = t2quote_of_repeat(rew.rew_repeat)
  let equatn = quote_thunk(t2quote_of_constr_with_bindings(rew.rew_equatn))
  @lib.CAst::make(
    loc?,
    CTacRec(
      None,
      @list.List([
        (t2quote_std_proj("rew_orient"), orient),
        (t2quote_std_proj("rew_repeat"), repeat),
        (t2quote_std_proj("rew_equatn"), equatn),
      ]),
    ),
  )
}

///|
/// [of_hyp ?loc id]: id ↦ 'Control.hyp @id'
pub fn of_hyp(loc? : @lib.Loc, id : @lib.CAst[String]) -> RawTacexpr {
  let hyp = t2quote_global_ref(loc?, t2quote_control_core("hyp"))
  @lib.CAst::make(loc?, CTacApp(hyp, @list.List([quote_of_ident(id)])))
}

///|
/// [of_exact_hyp ?loc id]: id ↦ 'Control.refine (fun () => Control.hyp @id')
pub fn of_exact_hyp(loc? : @lib.Loc, id : @lib.CAst[String]) -> RawTacexpr {
  let refine = t2quote_global_ref(loc?, t2quote_control_core("refine"))
  @lib.CAst::make(
    loc?,
    CTacApp(refine, @list.List([quote_thunk(of_hyp(loc?, id))])),
  )
}

///|
/// [of_exact_var ?loc id]: id ↦ 'Control.refine (fun () => Control.hyp @id')
pub fn of_exact_var(
  loc? : @lib.Loc,
  id : @lib.CAst[String],
) -> RawTacexpr raise {
  let refine = t2quote_global_ref(loc?, t2quote_control_core("refine"))
  @lib.CAst::make(
    loc?,
    CTacApp(refine, @list.List([quote_thunk(of_variable(id))])),
  )
}

///|
/// [of_dispatch tacs]
pub fn of_dispatch(tacs : QDispatch) -> RawTacexpr {
  let loc = tacs.loc
  let default = (e : RawTacexpr?) => {
    match e {
      Some(e) => quote_thunk(e)
      None => quote_thunk(@lib.CAst::make(loc?, CTacCst(AbsKn(Tuple(0)))))
    }
  }
  let map = (e : (RawTacexpr?, @list.List[RawTacexpr?])) => {
    quote_of_pair(
      default,
      l => quote_of_list(loc?, default, l),
      @lib.CAst::make(loc?, e),
    )
  }
  quote_of_pair(
    l => quote_of_list(loc?, default, l),
    r => t2quote_of_option(loc?, map, r),
    tacs,
  )
}

///|
/// [make_red_flag l]
fn t2quote_make_red_flag(
  l : @list.List[QRedFlag],
) -> @tactics.GlobRedFlag[OrAnti[QReference]] raise {
  fn add_flag(
    red : @tactics.GlobRedFlag[OrAnti[QReference]],
    l : @list.List[QRedFlag],
  ) -> @tactics.GlobRedFlag[OrAnti[QReference]] raise {
    match l {
      Empty => red
      More({ v: flag, .. }, tail=lf) => {
        let red = match flag {
          QHead => { ..red, r_strength: Head, }
          QBeta => { ..red, r_beta: true, }
          QMatch => { ..red, r_match: true, }
          QFix => { ..red, r_fix: true, }
          QCofix => { ..red, r_cofix: true, }
          QZeta => { ..red, r_zeta: true, }
          QConst({ loc, v: l, }) => {
            if red.r_delta {
              @lib.user_err(
                loc?,
                @lib.str(
                  "Cannot set both constants to unfold and constants not to unfold",
                ),
              )
            }
            { ..red, r_const: red.r_const.concat(l), }
          }
          QDeltaBut({ loc, v: l, }) => {
            if !red.r_const.is_empty() && !red.r_delta {
              @lib.user_err(
                loc?,
                @lib.str(
                  "Cannot set both constants to unfold and constants not to unfold",
                ),
              )
            }
            { ..red, r_const: red.r_const.concat(l), r_delta: true, }
          }
          QIota => { ..red, r_match: true, r_fix: true, r_cofix: true, }
        }
        add_flag(red, lf)
      }
    }
  }

  add_flag(
    {
      r_beta: false,
      r_match: false,
      r_fix: false,
      r_cofix: false,
      r_zeta: false,
      r_delta: false,
      r_const: @list.List([]),
      r_strength: Norm,
    },
    l,
  )
}

///|
/// [of_reference r]
pub fn quote_of_reference(r : OrAnti[QReference]) -> RawTacexpr raise {
  let of_ref = (ref_ : QReference) => {
    t2quote_inj_wit(loc?=ref_.loc, quote_wit_reference, ref_)
  }
  of_anti(x => of_ref(x), r)
}

///|
/// [of_module qid]
pub fn of_module(qid : @library.Qualid) -> RawTacexpr {
  t2quote_inj_wit(loc?=qid.loc, wit_module, qid)
}

///|
/// [of_strength ?loc s]
fn t2quote_of_strength(loc? : @lib.Loc, s : @tactics.Strength) -> RawTacexpr {
  let s = match s {
    Norm => t2quote_std_core("Norm")
    Head => t2quote_std_core("Head")
  }
  quote_constructor(loc?, s, @list.List([]))
}

///|
/// [of_strategy_flag {loc; v = flag}]
pub fn of_strategy_flag(flag : QStrategyFlag) -> RawTacexpr raise {
  let loc = flag.loc
  let flag = t2quote_make_red_flag(flag.v)
  let r_const = quote_of_list(loc?, quote_of_reference, flag.r_const)
  @lib.CAst::make(
    loc?,
    CTacRec(
      None,
      @list.List([
        (
          t2quote_std_proj("rStrength"),
          t2quote_of_strength(loc?, flag.r_strength),
        ),
        (t2quote_std_proj("rBeta"), t2quote_of_bool(loc?, flag.r_beta)),
        (t2quote_std_proj("rMatch"), t2quote_of_bool(loc?, flag.r_match)),
        (t2quote_std_proj("rFix"), t2quote_of_bool(loc?, flag.r_fix)),
        (t2quote_std_proj("rCofix"), t2quote_of_bool(loc?, flag.r_cofix)),
        (t2quote_std_proj("rZeta"), t2quote_of_bool(loc?, flag.r_zeta)),
        (t2quote_std_proj("rDelta"), t2quote_of_bool(loc?, flag.r_delta)),
        (t2quote_std_proj("rConst"), r_const),
      ]),
    ),
  )
}

///|
/// [of_hintdb {loc; v = hdb}]
pub fn of_hintdb(hdb : QHintdb) -> RawTacexpr raise {
  let loc = hdb.loc
  let f = (l : @list.List[OrAnti[@lib.CAst[String]]]) => {
    quote_of_list(id => of_anti(x => quote_of_ident(x), id), l)
  }
  match hdb.v {
    QHintAll => t2quote_of_option(loc?, f, None)
    QHintDbs(ids) => t2quote_of_option(loc?, f, Some(ids))
  }
}

///|
/// [extract_name ?loc oid]
fn t2quote_extract_name(loc? : @lib.Loc, oid : String?) -> @kernel.Name raise {
  match oid {
    None => Anonymous
    Some(id) => {
      t2quote_check_pattern_id(loc?, id)
      Name(id)
    }
  }
}

///|
/// [of_constr_matching {loc; v = m}]: for every branch in the matching,
/// generate a corresponding term of type
/// [(match_kind * pattern * (context -> constr array -> 'a))] where the
/// function binds the names from the pattern to the contents of the constr
/// array.
pub fn of_constr_matching(m : QConstrMatching) -> RawTacexpr raise {
  let loc = m.loc
  let map = (b : QConstrMatchBranch) => {
    let loc = b.loc
    let (p, tac) = b.v
    let ploc = p.loc
    let (knd, pat, na) = match p.v {
      QConstrMatchPattern(pat) => {
        let knd = quote_constructor(
          loc?,
          t2quote_pattern_core("MatchPattern"),
          @list.List([]),
        )
        (knd, pat, @kernel.Name::Anonymous)
      }
      QConstrMatchContext(id, pat) => {
        let na = t2quote_extract_name(loc?, id)
        let knd = quote_constructor(
          loc?,
          t2quote_pattern_core("MatchContext"),
          @list.List([]),
        )
        (knd, pat, na)
      }
    }
    let vars = t2quote_pattern_vars(pat)
    // Order of elements is crucial here!
    let vars = t2quote_names_of_vars(vars)
    // Annotate the bound array variable with constr type
    let typ = {
      let t_constr = t2quote_rocq_core("constr")
      @lib.CAst::make(loc?, CTypRef(AbsKn(Other(t_constr)), @list.List([])))
    }
    let e = t2quote_abstract_vars(loc, typ~, vars, tac)
    let e = @lib.CAst::make(
      loc?,
      CTacFun(@list.List([@lib.CAst::make(loc?, CPatVar(na))]), e),
    )
    let pat = t2quote_inj_wit(loc?=ploc, wit_pattern, pat)
    quote_of_tuple(@list.List([knd, pat, e]))
  }
  let e = quote_of_list(loc?, map, m.v)
  e
}

///|
/// [of_goal_matching {loc; v = gm}]: from the patterns and the body of the
/// branch, generate:
/// - a goal pattern: (constr_match list * constr_match)
/// - a branch function (ident array -> context array -> constr array ->
///   context -> 'a)
pub fn of_goal_matching(gm : QGoalMatching) -> RawTacexpr raise {
  let loc = gm.loc
  let mk_pat = (p : QConstrMatchPattern) => {
    let loc = p.loc
    match p.v {
      QConstrMatchPattern(pat) => {
        let knd = quote_constructor(
          loc?,
          t2quote_pattern_core("MatchPattern"),
          @list.List([]),
        )
        (@lib.CAst::make(loc?, @kernel.Name::Anonymous), pat, knd)
      }
      QConstrMatchContext(id, pat) => {
        let na = t2quote_extract_name(loc?, id)
        let knd = quote_constructor(
          loc?,
          t2quote_pattern_core("MatchContext"),
          @list.List([]),
        )
        (@lib.CAst::make(loc?, na), pat, knd)
      }
    }
  }
  let mk_gpat = (gp : QGoalMatchPattern) => {
    let loc = gp.loc
    let p = gp.v
    let concl_pat = p.q_goal_match_concl
    let hyps_pats = p.q_goal_match_hyps
    let (concl_ctx, concl_pat, concl_knd) = mk_pat(concl_pat)
    let vars = t2quote_pattern_vars(concl_pat)
    let add_all = (
      vars : @sorted_map.SortedMap[String, @lib.Loc?],
      accu : @sorted_map.SortedMap[String, @lib.Loc?],
    ) => vars.fold(init=accu, (accu, id, l) => accu.insert(id, l))
    let mut vars = vars
    let hyps_pats_ = []
    for h in hyps_pats {
      let (na, bod, pat) = h
      match bod {
        None => {
          let (ctx, pat, knd) = mk_pat(pat)
          let pvars = t2quote_pattern_vars(pat)
          vars = add_all(pvars, vars)
          hyps_pats_.push((na, None, (ctx, knd, pat)))
        }
        Some(bod) => {
          let (bctx, bpat, bknd) = mk_pat(bod)
          let (ctx, pat, knd) = mk_pat(pat)
          let bvars = t2quote_pattern_vars(bpat)
          let pvars = t2quote_pattern_vars(pat)
          let accu = add_all(bvars, vars)
          let accu = add_all(pvars, accu)
          vars = accu
          hyps_pats_.push((na, Some((bctx, bknd, bpat)), (ctx, knd, pat)))
        }
      }
    }
    let hyps_pats = @list.List(hyps_pats_)
    let concl = quote_of_tuple(
      @list.List([concl_knd, t2quote_of_pattern(concl_pat)]),
    )
    let of_hyp_pat = (
      h : (
        @vernac.Lname,
        (@lib.CAst[@kernel.Name], RawTacexpr, @interp.ConstrExpr)?,
        (@lib.CAst[@kernel.Name], RawTacexpr, @interp.ConstrExpr),
      ),
    ) => {
      let (_, bpat, (_, knd, pat)) = h
      let bpat = bpat.map(b => (b.1, b.2))
      let of_mpat = (p : (RawTacexpr, @interp.ConstrExpr)) => {
        quote_of_tuple(@list.List([p.0, t2quote_of_pattern(p.1)]))
      }
      let m = of_mpat((knd, pat))
      let o = t2quote_of_option(of_mpat, bpat)
      quote_of_tuple(@list.List([o, m]))
    }
    let r = quote_of_tuple(
      @list.List([quote_of_list(loc?, of_hyp_pat, hyps_pats), concl]),
    )
    let hyps = hyps_pats.map(h => h.0)
    let hbctx = hyps_pats.filter_map(h => h.1.map(b => b.0))
    let hctx = hyps_pats.map(h => h.2.0)
    // Order of elements is crucial here!
    let subst = t2quote_names_of_vars(vars)
    (r, hyps, hbctx, hctx, subst, concl_ctx)
  }
  let map = (b : QGoalMatchBranch) => {
    let loc = b.loc
    let (pat, tac) = b.v
    let (pat, hyps, hbctx, hctx, subst, cctx) = mk_gpat(pat)
    let tac = @lib.CAst::make(
      loc?,
      CTacFun(@list.List([@lib.CAst::make(loc?, CPatVar(cctx.v))]), tac),
    )
    let tac = t2quote_abstract_vars(loc, subst, tac)
    let tac = t2quote_abstract_vars(loc, hctx, tac)
    let tac = t2quote_abstract_vars(loc, hbctx, tac)
    let tac = t2quote_abstract_vars(loc, hyps, tac)
    quote_of_tuple(loc?, @list.List([pat, tac]))
  }
  let e = quote_of_list(loc?, map, gm.v)
  let tykn = t2quote_pattern_core("goal_matching")
  let ty = @lib.CAst::make(
    loc?,
    CTypRef(
      AbsKn(Other(tykn)),
      @list.List([@lib.CAst::make(loc?, CTypVar(Anonymous))]),
    ),
  )
  @lib.CAst::make(loc?, CTacCnv(e, ty))
}

///|
/// [of_move_location {loc; v = mv}]
pub fn of_move_location(mv : QMoveLocation) -> RawTacexpr raise {
  let loc = mv.loc
  match mv.v {
    QMoveAfter(id) =>
      t2quote_std_constructor(
        loc?,
        "MoveAfter",
        @list.List([of_anti(x => quote_of_ident(x), id)]),
      )
    QMoveBefore(id) =>
      t2quote_std_constructor(
        loc?,
        "MoveBefore",
        @list.List([of_anti(x => quote_of_ident(x), id)]),
      )
    QMoveFirst => t2quote_std_constructor(loc?, "MoveFirst", @list.List([]))
    QMoveLast => t2quote_std_constructor(loc?, "MoveLast", @list.List([]))
  }
}

///|
/// [of_pose p]
pub fn of_pose(p : QPose) -> RawTacexpr raise {
  quote_of_pair(
    id => t2quote_of_option(id => of_anti(x => quote_of_ident(x), id), id),
    c => of_open_constr(c),
    p,
  )
}

///|
/// [of_assertion {loc; v = ast}]
pub fn of_assertion(ast : QAssertion) -> RawTacexpr raise {
  let loc = ast.loc
  match ast.v {
    QAssertType(ipat, c, tac) => {
      let ipat = t2quote_of_option(of_intro_pattern, ipat)
      let c = t2quote_of_open_constr_expected_istype(c)
      let tac = t2quote_of_option(quote_thunk, tac)
      t2quote_std_constructor(loc?, "AssertType", @list.List([ipat, c, tac]))
    }
    QAssertValue(id, c) => {
      let id = of_anti(x => quote_of_ident(x), id)
      let c = quote_of_constr(c)
      t2quote_std_constructor(loc?, "AssertValue", @list.List([id, c]))
    }
  }
}

///|
/// [exception InvalidFormat]
priv suberror T2quoteInvalidFormat

///|
/// [parse_format s]
fn t2quote_parse_format(
  s : String,
) -> @list.List[Format] raise T2quoteInvalidFormat {
  let s = s.to_array()
  let len = s.length()
  let buf = StringBuilder()
  fn parse_literal(i : Int32) -> Int32 {
    if len <= i {
      i
    } else {
      match s[i] {
        '%' => i
        c => {
          buf.write_char(c)
          parse_literal(i + 1)
        }
      }
    }
  }

  fn parse(
    i : Int32,
    accu : @list.List[Format],
  ) -> @list.List[Format] raise T2quoteInvalidFormat {
    if len <= i {
      accu
    } else {
      match s[i] {
        '%' => {
          // [parse_argument (i + 1) accu]
          let i = i + 1
          if len <= i {
            raise T2quoteInvalidFormat
          } else {
            match s[i] {
              '%' => parse(i + 1, accu.prepend(FmtLiteral("%")))
              's' => parse(i + 1, accu.prepend(FmtString))
              'i' => parse(i + 1, accu.prepend(FmtInt))
              'I' => parse(i + 1, accu.prepend(FmtIdent))
              'm' => parse(i + 1, accu.prepend(FmtMessage))
              't' => parse(i + 1, accu.prepend(FmtConstr))
              'a' => parse(i + 1, accu.prepend(FmtAlpha))
              'A' => parse(i + 1, accu.prepend(FmtAlpha0))
              _ => raise T2quoteInvalidFormat
            }
          }
        }
        _ => {
          let i_ = parse_literal(i)
          if i == i_ {
            parse(i_, accu)
          } else {
            let lit = buf.to_string()
            buf.reset()
            parse(i_, accu.prepend(FmtLiteral(lit)))
          }
        }
      }
    }
  }

  parse(0, @list.List([]))
}

///|
/// [of_format accu fmt] (the inner [of_format])
fn t2quote_of_format_item(accu : RawTacexpr, fmt : Format) -> RawTacexpr {
  let app = (n : String, args : @list.List[RawTacexpr]) => {
    @lib.CAst::make(
      CTacApp(
        t2quote_global_ref(t2quote_kername(t2quote_format_prefix, n)),
        args,
      ),
    )
  }
  match fmt {
    FmtString => app("string", @list.List([accu]))
    FmtInt => app("int", @list.List([accu]))
    FmtConstr => app("constr", @list.List([accu]))
    FmtIdent => app("ident", @list.List([accu]))
    FmtLiteral(lit) => {
      let s = t2quote_of_string(@lib.CAst::make(lit))
      app("literal", @list.List([s, accu]))
    }
    FmtAlpha => app("alpha", @list.List([accu]))
    FmtAlpha0 => app("alpha0", @list.List([accu]))
    FmtMessage => app("message", @list.List([accu]))
  }
}

///|
/// [of_format {v = fmt; loc}]
pub fn of_format(fmt : @lib.CAst[String]) -> RawTacexpr raise {
  let loc = fmt.loc
  let fmt = t2quote_parse_format(fmt.v) catch {
    T2quoteInvalidFormat => @lib.user_err(loc?, @lib.str("Invalid format"))
  }
  let stop = t2quote_global_ref(t2quote_kername(t2quote_format_prefix, "stop"))
  fmt.fold(init=stop, t2quote_of_format_item)
}
