// Port of plugins/ltac/tacentries.ml (+ tacentries.mli): Ltac toplevel
// command entries (Ltac definitions, Tactic Notation, Ltac quotations,
// queries). TACTIC EXTEND, ml_tactic_extend and ARGUMENT EXTEND are in
// tacentries_part2.mbt.
//
// Deviations:
// * The functions used by coqpp-generated code are in the namespace
//   [Tacentries] (naming convention of src/coqpp/lib/gen.mbt):
//   [Tacentries.TyNil] is [Tacentries::ty_nil()], [TyIdent] is [ty_ident],
//   [TyArg] is [ty_arg], [TyML] is [ty_ml], the constructors of
//   [argument_intern] / [argument_subst] / [argument_interp] are
//   [arg_intern_fun], [arg_intern_wit], [arg_subst_fun], [arg_subst_wit],
//   [arg_interp_ret], [arg_interp_fun], [arg_interp_wit],
//   [arg_interp_simple], and the record [tactic_argument] is built by
//   [Tacentries::tactic_argument(arg_parsing=.., ..)].
// * [entry_name] (an existential [EntryName (rawwit, symbol)]) is the pair
//   of the argument type ([Genarg.unquote rawwit]) and the symbol with its
//   values injected into raw generic arguments (as [Egramml]'s
//   [GramNonTerminal], src/vernac/egramml.mbt); lists and options of them
//   are rebuilt with [Genarg::list_of_genargs] / [opt_of_genarg]. Its self
//   type is [raw_tactic_expr] (the entries [simple_tactic] and [ltac_expr]
//   extended by Tactic Notation).
// * [int_of_string] (only used to recognise the level suffix of entry names
//   such as "constr5") is [tent_int_of_string], [None] standing for
//   [Failure]; an overflowing number is [None] as well (upstream it is
//   [Failure] or out of the range of every level).
// * [gext_eq = (==)] is [physical_equal] on a private struct holding the
//   [(kn, ml, tg)] triple.
// * [Id.of_string_soft] is [tent_id_of_string_soft] (a user error for
//   fatal refutations only, as upstream); [Id.of_string] raises the user
//   error of [Unicode.ident_refutation] (fatal or not).
// * [Libobject] objects: [inTacticGrammar] / [inTacticSyntax] are
//   [tent_in_tactic_grammar] / [tent_in_tactic_syntax] (declared in
//   top-level [let]s, as the other modules of the port).
// * [KerName.Map.bindings (Tacenv.ltac_entries ())] sorted by
//   [KerName.compare] is the array of the bindings sorted by
//   [KerName::raw_compare].
// * [create_ltac_quotation] cannot raise (it runs from the initialisation
//   of plugins, through [argument_extend]): the [Failure] "Ltac quotation
//   ... already registered" aborts.
// * The registrations of the [let () = ...] blocks (locatable "Ltac",
//   grammars by name "tactic") run in [fn init].

///|
/// Namespace of the functions of [Tacentries] used by coqpp.
pub enum Tacentries {}

///|
/// [raw_argument]: an argument type as provided in Tactic notations, i.e. a
/// string like "ne_foo_list_opt" together with a separator that only makes
/// sense in the "_sep" cases.
pub type RawArgument = (String, String?)

///|
/// [argument]: a fully resolved argument type given as an AST with generic
/// arguments on the leaves.
pub type Argument = @parsing.UserSymbol[@pretyping.ArgTAny]

// Interpret entry names of the form "ne_constr_list" as entry keys --------

///|
/// [atactic n]
fn tent_atactic(n : Int32) -> @parsing.Symbol[RawTacticExpr, RawTacticExpr] {
  @parsing.Procq::symbol_nterml(ltac_expr, n.to_string())
}

///|
/// [entry_name]: the argument type and the symbol (see the header).
type TentEntryName = (
  @pretyping.ArgumentType,
  @parsing.Symbol[RawTacticExpr, @pretyping.RawGenericArgument],
)

///|
/// [EntryName (rawwit wit, symbol)]
fn[R, G, T] tent_entry_name(
  wit : @pretyping.GenargType[R, G, T],
  sym : @parsing.Symbol[RawTacticExpr, R],
) -> TentEntryName {
  let rw = @pretyping.Genarg::rawwit(wit)
  (
    @pretyping.Genarg::unquote(rw),
    @parsing.Procq::symbol_map(sym, x => @pretyping.Genarg::in_gen(rw, x)),
  )
}

///|
/// [get_tacentry n m]: quite ad-hoc.
fn tent_get_tacentry(n : Int32, m : Int32) -> TentEntryName {
  let check_lvl = (n : Int32) => m == n && m != 0 // Because tactic0 is at simple_tactic
  if check_lvl(n) {
    tent_entry_name(wit_tactic, @parsing.Procq::symbol_self())
  } else if check_lvl(n + 1) {
    tent_entry_name(wit_tactic, @parsing.Procq::symbol_next())
  } else {
    tent_entry_name(wit_tactic, tent_atactic(n))
  }
}

///|
/// [get_separator]
fn tent_get_separator(sep : String?) -> String raise {
  match sep {
    None => @lib.CErrors::user_err(@lib.str("Missing separator."))
    Some(sep) => sep
  }
}

///|
/// [check_separator ?loc]
fn tent_check_separator(loc? : @lib.Loc, sep : String?) -> Unit raise {
  match sep {
    None => ()
    Some(_) =>
      @lib.CErrors::user_err(
        loc?,
        @lib.str("Separator is only for arguments with suffix _list_sep."),
      )
  }
}

///|
/// The value of a digit in base [base], if any ([parse_digit] of OCaml's
/// runtime).
fn tent_parse_digit(c : Char, base : Int64) -> Int64? {
  let d = if c >= '0' && c <= '9' {
    c.to_int() - '0'.to_int()
  } else if c >= 'a' && c <= 'f' {
    c.to_int() - 'a'.to_int() + 10
  } else if c >= 'A' && c <= 'F' {
    c.to_int() - 'A'.to_int() + 10
  } else {
    return None
  }
  let d = d.to_int64()
  if d < base {
    Some(d)
  } else {
    None
  }
}

///|
/// OCaml's [int_of_string] ([None] for [Failure]; see the header): an
/// optional sign, an optional base prefix ([0x], [0o], [0b], [0u]), then
/// digits possibly separated by underscores.
fn tent_int_of_string(s : String) -> Int32? {
  let chars = s.to_array()
  let n = chars.length()
  let mut i = 0
  let mut neg = false
  if i < n && chars[i] == '-' {
    neg = true
    i += 1
  } else if i < n && chars[i] == '+' {
    i += 1
  }
  let mut base = 10L
  if i + 1 < n && chars[i] == '0' {
    match chars[i + 1] {
      'x' | 'X' => {
        base = 16L
        i += 2
      }
      'o' | 'O' => {
        base = 8L
        i += 2
      }
      'b' | 'B' => {
        base = 2L
        i += 2
      }
      'u' | 'U' => i += 2
      _ => ()
    }
  }
  if i >= n {
    return None
  }
  let mut res = match tent_parse_digit(chars[i], base) {
    None => return None
    Some(d) => d
  }
  i += 1
  // OCaml integers have 63 bits: larger values fail or are out of the
  // range of every level (see the header).
  let bound = 1L << 62
  while i < n {
    let c = chars[i]
    i += 1
    if c == '_' {
      continue
    }
    match tent_parse_digit(c, base) {
      None => return None
      Some(d) => {
        res = res * base + d
        if res > bound {
          return None
        }
      }
    }
  }
  let res = if neg { -res } else { res }
  if res > 0x7FFFFFFFL || res < -0x80000000L {
    None
  } else {
    Some(res.to_int())
  }
}

///|
/// [parse_entry_w_level entry min max ?loc sep s]
fn tent_parse_entry_w_level(
  entry : String,
  min : Int32,
  max : Int32,
  loc : @lib.Loc?,
  sep : String?,
  s : String,
) -> @parsing.UserSymbol[String]? raise {
  if s.has_prefix(entry) {
    let level = s.unsafe_substring(start=entry.length(), end=s.length())
    match tent_int_of_string(level) {
      None => None
      Some(level) =>
        if level < min || level > max {
          // [raise (Failure "out of range")]
          None
        } else {
          tent_check_separator(loc?, sep)
          Some(Uentryl(entry, level))
        }
    }
  } else {
    None
  }
}

///|
/// [parse_user_entry ?loc s sep]
fn tent_parse_user_entry(
  loc : @lib.Loc?,
  s : String,
  sep : String?,
) -> @parsing.UserSymbol[String] raise {
  let matches = (pre : String, suf : String, s : String) => {
    s.length() > pre.length() + suf.length() &&
    s.has_prefix(pre) &&
    s.has_suffix(suf)
  }
  let basename = (pre : String, suf : String, s : String) => {
    let plen = pre.length()
    s.unsafe_substring(start=plen, end=s.length() - suf.length())
  }
  if matches("ne_", "_list", s) {
    let entry = tent_parse_user_entry(loc, basename("ne_", "_list", s), None)
    tent_check_separator(loc?, sep)
    Ulist1(entry)
  } else if matches("ne_", "_list_sep", s) {
    let entry = tent_parse_user_entry(
      loc,
      basename("ne_", "_list_sep", s),
      None,
    )
    Ulist1sep(entry, tent_get_separator(sep))
  } else if matches("", "_list", s) {
    let entry = tent_parse_user_entry(loc, basename("", "_list", s), None)
    tent_check_separator(loc?, sep)
    Ulist0(entry)
  } else if matches("", "_list_sep", s) {
    let entry = tent_parse_user_entry(loc, basename("", "_list_sep", s), None)
    Ulist0sep(entry, tent_get_separator(sep))
  } else if matches("", "_opt", s) {
    let entry = tent_parse_user_entry(loc, basename("", "_opt", s), None)
    tent_check_separator(loc?, sep)
    Uopt(entry)
  } else {
    let parsers : Array[(String, Int32, Int32)] = [
      ("tactic", 0, 5),
      ("constr", 0, 200),
      ("open_constr", 0, 200),
      ("uconstr", 0, 200),
    ]
    for p in parsers {
      let (entry, min, max) = p
      match tent_parse_entry_w_level(entry, min, max, loc, sep, s) {
        Some(x) => return x
        None => ()
      }
    }
    tent_check_separator(loc?, sep)
    Uentry(s)
  }
}

///|
/// [interp_entry_name interp symb]
fn tent_interp_entry_name(
  interp : (String, Int32?) -> @pretyping.ArgTAny raise,
  symb : @parsing.UserSymbol[String],
) -> @parsing.UserSymbol[@pretyping.ArgTAny] raise {
  match symb {
    Ulist1(e) => Ulist1(tent_interp_entry_name(interp, e))
    Ulist1sep(e, sep) => Ulist1sep(tent_interp_entry_name(interp, e), sep)
    Ulist0(e) => Ulist0(tent_interp_entry_name(interp, e))
    Ulist0sep(e, sep) => Ulist0sep(tent_interp_entry_name(interp, e), sep)
    Uopt(e) => Uopt(tent_interp_entry_name(interp, e))
    Uentry(s) => Uentry(interp(s, None))
    Uentryl(s, n) => Uentryl(interp(s, Some(n)), n)
  }
}

// Grammar declaration for Tactic Notation (Rocq level) ---------------------

///|
/// [get_tactic_entry n]
fn tent_get_tactic_entry(
  n : Int32,
) -> (@parsing.Entry[RawTacticExpr], String?) raise {
  if n == 0 {
    (simple_tactic, None)
  } else if 1 <= n && n <= 5 {
    (ltac_expr, Some(n.to_string()))
  } else {
    @lib.CErrors::user_err(
      @lib.str("Invalid Tactic Notation level: " + n.to_string() + "."),
    )
  }
}

// State of the grammar extensions -------------------------------------------

///|
/// [tactic_grammar]
priv struct TentTacticGrammar {
  tacgram_level : Int32
  tacgram_prods : GrammarTerminals
}

///|
/// [head_is_ident tg]: declaration of the tactic grammar rule.
fn tent_head_is_ident(tg : TentTacticGrammar) -> Bool {
  match tg.tacgram_prods {
    More(TacTerm(_), tail=_) => true
    _ => false
  }
}

///|
/// The argument type of an untyped user symbol ([Rawwit typ] of
/// [prod_item_of_symbol]).
fn tent_symbol_list(
  s : TentEntryName,
  mk : (@parsing.Symbol[RawTacticExpr, @pretyping.RawGenericArgument]) -> @parsing.Symbol[
    RawTacticExpr,
    @list.List[@pretyping.RawGenericArgument],
  ] raise,
) -> TentEntryName raise {
  let (typ, e) = s
  (
    ListArgType(typ),
    @parsing.Procq::symbol_map(mk(e), xs => {
      @pretyping.Genarg::list_of_genargs(typ, xs)
    }),
  )
}

///|
/// [Procq.Symbol.tokens [Procq.TPattern (CLexer.terminal sep)]]: an empty
/// separator raises [Failure "empty token."] (a user's [Tactic Notation]).
fn tent_sep_tokens(sep : String) -> @parsing.Symbol[RawTacticExpr, Unit] raise {
  @parsing.Procq::symbol_tokens([
    @parsing.Procq::tpattern(@parsing.CLexer::terminal_exn(sep)),
  ])
}

///|
/// [prod_item_of_symbol lev symb]
fn tent_prod_item_of_symbol(
  lev : Int32,
  symb : @parsing.UserSymbol[@pretyping.ArgTAny],
) -> TentEntryName raise {
  match symb {
    Ulist1(s) =>
      tent_symbol_list(
        tent_prod_item_of_symbol(lev, s),
        e => @parsing.Procq::symbol_list1(e),
      )
    Ulist0(s) =>
      tent_symbol_list(
        tent_prod_item_of_symbol(lev, s),
        e => @parsing.Procq::symbol_list0(e),
      )
    Ulist1sep(s, sep) => {
      let r = tent_prod_item_of_symbol(lev, s)
      tent_symbol_list(r, e => {
        @parsing.Procq::symbol_list1sep(e, tent_sep_tokens(sep))
      })
    }
    Ulist0sep(s, sep) => {
      let r = tent_prod_item_of_symbol(lev, s)
      tent_symbol_list(r, e => {
        @parsing.Procq::symbol_list0sep(e, tent_sep_tokens(sep))
      })
    }
    Uopt(s) => {
      let (typ, e) = tent_prod_item_of_symbol(lev, s)
      (
        OptArgType(typ),
        @parsing.Procq::symbol_map(@parsing.Procq::symbol_opt(e), x => {
          @pretyping.Genarg::opt_of_genarg(typ, x)
        }),
      )
    }
    Uentry(arg) =>
      (
        ExtraArgType(arg),
        @parsing.Procq::symbol_nterm(@parsing.Procq::genarg_grammar_any(arg)),
      )
    Uentryl(tag, n) if tag.repr() == "tactic" => tent_get_tacentry(n, lev)
    Uentryl(tag, n) if tag.repr() == "open_constr" =>
      tent_entry_name(
        @tactics.wit_open_constr,
        @parsing.Procq::symbol_nterml(@parsing.term, n.to_string()),
      )
    Uentryl(tag, n) if tag.repr() == "uconstr" =>
      tent_entry_name(
        @tactics.wit_uconstr,
        @parsing.Procq::symbol_nterml(@parsing.term, n.to_string()),
      )
    Uentryl(tag, n) if tag.repr() == "constr" =>
      tent_entry_name(
        @tactics.wit_constr,
        @parsing.Procq::symbol_nterml(@parsing.term, n.to_string()),
      )
    Uentryl(tag, n) =>
      abort("Anomaly: Unsupported Uentryl: " + tag.repr() + n.to_string())
  }
}

///|
/// The data of the [TacticGrammar] command: [(kn, ml, tg)].
priv struct TentTacGramData {
  kn : @kernel.KerName
  ml : Bool
  tg : TentTacticGrammar
}

///|
/// [add_tactic_entry (kn, ml, tg) state]: tactic grammar extensions.
fn tent_add_tactic_entry(
  d : TentTacGramData,
  state : @parsing.GramState,
) -> (@list.List[@parsing.ExtendRule], @parsing.GramState) raise {
  let { kn, ml, tg, } = d
  let (entry, pos) = tent_get_tactic_entry(tg.tacgram_level)
  let mkact : (@lib.Loc, @list.List[@pretyping.RawGenericArgument]) -> RawTacticExpr raise = (
    loc,
    l,
  ) => {
    let map = (arg : @pretyping.RawGenericArgument) => {
      // HACK to handle especially the tactic(...) entry
      let wit = @pretyping.Genarg::rawwit(wit_tactic)
      if @pretyping.Genarg::has_type(arg, wit) && !ml {
        Tacexp(RTacexpr(@pretyping.Genarg::out_gen(wit, arg)))
      } else {
        TacGeneric(None, arg)
      }
    }
    let l = l.map(map)
    (@lib.CAst::make(loc~, TacAlias(kn, l)) : RawTacticExpr)
  }
  if tg.tacgram_level == 0 && !tent_head_is_ident(tg) {
    @lib.CErrors::user_err(
      @lib.str("Notation for simple tactic must start with an identifier."),
    )
  }
  let map = (p : GrammarTacticProdItemExpr[Argument]) => {
    match p {
      TacTerm(s) => (GramTerminal(s) : @vernac.GrammarProdItem[RawTacticExpr])
      TacNonTerm(loc, (s, _ido)) => {
        let (typ, e) = tent_prod_item_of_symbol(tg.tacgram_level, s)
        GramNonTerminal(loc, typ, e)
      }
    }
  }
  let prods = tg.tacgram_prods.map(map)
  let rules = @vernac.Egramml::make_rule(mkact, prods)
  let r = @parsing.Procq::extend_rule(
    entry,
    @parsing.Procq::reuse(pos, [rules]),
  )
  (@list.List([r]), state)
}

///|
/// [tactic_grammar]
let tent_tactic_grammar : @parsing.GrammarCommand[TentTacGramData] = @parsing.Procq::create_grammar_command(
  "TacticGrammar",
  { gext_fun: tent_add_tactic_entry, gext_eq: physical_equal, }, // FIXME
)

///|
/// [extend_tactic_grammar ~ignore_kw kn ml ntn]
fn tent_extend_tactic_grammar(
  ignore_kw~ : Bool,
  kn : @kernel.KerName,
  ml : Bool,
  ntn : TentTacticGrammar,
) -> Unit raise {
  @parsing.Procq::extend_grammar_command(ignore_kw~, tent_tactic_grammar, {
    kn,
    ml,
    tg: ntn,
  })
}

// Tactic Notation -----------------------------------------------------------

///|
/// [entry_names]
let tent_entry_names : Ref[@sorted_map.SortedMap[String, @pretyping.ArgTAny]] = Ref(
  @sorted_map.SortedMap::empty(),
)

///|
/// [register_tactic_notation_entry name wit]: register an argument under a
/// given entry name for tactic notations.
pub fn[R, G, T] register_tactic_notation_entry(
  name : String,
  wit : @pretyping.GenargType[R, G, T],
) -> Unit {
  let entry = match wit.argument_type() {
    ExtraArgType(arg) => arg
    _ => abort("Assert_failure: Tacentries.register_tactic_notation_entry")
  }
  tent_entry_names.val = tent_entry_names.val.insert(name, entry)
}

///|
/// The base tag of a witness ([match wit with ExtraArg tag -> ArgT.Any tag]).
fn[R, G, T] tent_arg_any(
  wit : @pretyping.GenargType[R, G, T],
) -> @pretyping.ArgTAny {
  @pretyping.Genarg::get_arg_tag(wit).to_any()
}

///|
/// [interp_prod_item]
fn tent_interp_prod_item(
  p : GrammarTacticProdItemExpr[RawArgument],
) -> GrammarTacticProdItemExpr[Argument] raise {
  match p {
    TacTerm(s) => TacTerm(s)
    TacNonTerm(loc, ((nt, sep), ido)) => {
      let symbol = tent_parse_user_entry(loc, nt, sep)
      let interp : (String, Int32?) -> @pretyping.ArgTAny raise = (s, n) => {
        match n {
          None =>
            match tent_entry_names.val.get(s) {
              Some(arg) => arg
              None =>
                match @pretyping.Genarg::argt_name(s) {
                  None =>
                    if s == "var" {
                      // to remove in 8.14
                      @lib.CErrors::user_err(
                        @lib.str("var is deprecated, use hyp."),
                      )
                    } else {
                      @lib.CErrors::user_err(
                        @lib.str("Unknown entry " + s + "."),
                      )
                    }
                  Some(arg) => arg
                }
            }
          Some(_) => {
            // do better one day
            guard s == "tactic" ||
              s == "constr" ||
              s == "open_constr" ||
              s == "uconstr" else {
              abort("Assert_failure: Tacentries.interp_prod_item")
            }
            if s == "tactic" {
              tent_arg_any(wit_tactic)
            } else if s == "constr" {
              tent_arg_any(@tactics.wit_constr)
            } else if s == "open_constr" {
              tent_arg_any(@tactics.wit_open_constr)
            } else if s == "uconstr" {
              tent_arg_any(@tactics.wit_uconstr)
            } else {
              abort("Assert_failure: Tacentries.interp_prod_item")
            }
          }
        }
      }
      let symbol = tent_interp_entry_name(interp, symbol)
      TacNonTerm(loc, (symbol, ido))
    }
  }
}

///|
/// [Id.of_string_soft s]
fn tent_id_of_string_soft(s : String) -> String raise {
  match @clib.Unicode::ident_refutation(s) {
    Some((true, msg)) => @lib.CErrors::user_err(@lib.str(msg))
    _ => s
  }
}

///|
/// [Id.of_string s]
fn tent_id_of_string(s : String) -> String raise {
  match @clib.Unicode::ident_refutation(s) {
    Some((_, msg)) => @lib.CErrors::user_err(@lib.str(msg))
    None => s
  }
}

///|
/// [Printf.sprintf "%08X" n] for a non-negative [n].
fn tent_hex08(n : Int32) -> String {
  let digits = "0123456789ABCDEF"
  let buf = StringBuilder()
  for i = 7; i >= 0; i = i - 1 {
    let d = (n >> (4 * i)) & 0xF
    buf.write_char(digits[d].to_int().unsafe_to_char())
  }
  buf.to_string()
}

///|
/// The counter of [make_fresh_key].
let tent_notation_counter : Ref[Int32] = @library.Summary::ref_(
  stage=Synterp,
  name="TACTIC-NOTATION-COUNTER",
  0,
)

///|
/// [make_fresh_key prods]
fn tent_make_fresh_key(prods : GrammarTerminals) -> @kernel.KerName raise {
  let id = tent_notation_counter
  let cur = {
    id.val = id.val + 1
    id.val
  }
  let map = (p : GrammarTacticProdItemExpr[Argument]) => {
    match p {
      TacTerm(s) => s
      TacNonTerm(_) => "#"
    }
  }
  let prods = prods.map(map).to_array().join("_")
  // We embed the hash of the kernel name in the label so that the
  // identifier should be mostly unique. This ensures that including two
  // modules together won't confuse the corresponding labels.
  let hash = (cur ^ @library.Lib::current_mp().hash()) & 0x7FFFFFFF
  let lbl = tent_id_of_string_soft(prods + "_" + tent_hex08(hash))
  @library.Lib::make_kn(lbl)
}

///|
/// [tactic_grammar_obj]
pub struct TacticGrammarObj {
  priv tacobj_key : @kernel.KerName
  priv tacobj_local : Bool
  priv tacobj_tacgram : TentTacticGrammar
  priv tacobj_forml : Bool
}

///|
/// [pprule pa]
fn tent_pprule(pa : TentTacticGrammar) -> PpTactic {
  { pptac_level: pa.tacgram_level, pptac_prods: pa.tacgram_prods, }
}

///|
/// [check_key key]
fn tent_check_key(key : @kernel.KerName) -> Unit raise {
  if check_alias(key) {
    @lib.CErrors::user_err(
      @lib.str(
        "Conflicting tactic notations keys. This can happen when including twice the same module.",
      ),
    )
  }
}

///|
/// [cache_tactic_notation (tobj, body)]
fn tent_cache_tactic_notation(
  o : (TacticGrammarObj, AliasTactic),
) -> Unit raise {
  let (tobj, body) = o
  let key = tobj.tacobj_key
  tent_check_key(key)
  register_alias(key, body)
}

///|
/// [load_tactic_notation i (tobj, body)]
fn tent_load_tactic_notation(
  _i : Int32,
  o : (TacticGrammarObj, AliasTactic),
) -> Unit raise {
  let (tobj, body) = o
  let key = tobj.tacobj_key
  tent_check_key(key)
  // Only add the printing and interpretation rules.
  register_alias(key, body)
}

///|
/// [subst_tactic_notation (subst, (tobj, body))]
fn tent_subst_tactic_notation(
  subst : @kernel.Substitution,
  o : (TacticGrammarObj, AliasTactic),
) -> (TacticGrammarObj, AliasTactic) {
  let (tobj, body) = o
  let alias_body = subst_tactic(subst, body.alias_body)
  let tobj = { ..tobj, tacobj_key: @kernel.subst_kn(subst, tobj.tacobj_key), }
  (tobj, { ..body, alias_body, })
}

///|
/// [ltac_notation_cat]
let tent_ltac_notation_cat : @library.Category = @library.create_category(
  "ltac.notations",
)

///|
/// [inTacticGrammar]
let tent_in_tactic_grammar : ((TacticGrammarObj, AliasTactic)) -> @library.Obj = @library.declare_object({
    ..@library.default_object("TacticGrammar"),
    // no open_function for the interp side of tactic notations
    load_function: tent_load_tactic_notation,
    cache_function: tent_cache_tactic_notation,
    subst_function: tent_subst_tactic_notation,
    classify_function: _ => Substitute,
  },
)

///|
/// [cache_tactic_syntax tobj]
fn tent_cache_tactic_syntax(tobj : TacticGrammarObj) -> Unit raise {
  let key = tobj.tacobj_key
  tent_extend_tactic_grammar(
    ignore_kw=false,
    key,
    tobj.tacobj_forml,
    tobj.tacobj_tacgram,
  )
  declare_notation_tactic_pprule(key, tent_pprule(tobj.tacobj_tacgram))
}

///|
/// [open_tactic_syntax tobj]
fn tent_open_tactic_syntax(tobj : TacticGrammarObj) -> Unit raise {
  let key = tobj.tacobj_key
  if !tobj.tacobj_local {
    tent_extend_tactic_grammar(
      ignore_kw=false,
      key,
      tobj.tacobj_forml,
      tobj.tacobj_tacgram,
    )
  }
}

///|
/// [load_tactic_syntax i tobj]
fn tent_load_tactic_syntax(i : Int32, tobj : TacticGrammarObj) -> Unit raise {
  let key = tobj.tacobj_key
  // Only add the printing and interpretation rules.
  declare_notation_tactic_pprule(key, tent_pprule(tobj.tacobj_tacgram))
  if i == 1 && !tobj.tacobj_local {
    tent_extend_tactic_grammar(
      ignore_kw=false,
      key,
      tobj.tacobj_forml,
      tobj.tacobj_tacgram,
    )
  }
}

///|
/// [subst_tactic_syntax (subst, tobj)]
fn tent_subst_tactic_syntax(
  subst : @kernel.Substitution,
  tobj : TacticGrammarObj,
) -> TacticGrammarObj {
  { ..tobj, tacobj_key: @kernel.subst_kn(subst, tobj.tacobj_key), }
}

///|
/// [inTacticSyntax]
let tent_in_tactic_syntax : (TacticGrammarObj) -> @library.Obj = @library.declare_object({
    ..@library.default_object(stage=Synterp, "TacticSyntax"),
    open_function: @library.simple_open(
      cat=tent_ltac_notation_cat,
      tent_open_tactic_syntax,
    ),
    load_function: tent_load_tactic_syntax,
    cache_function: tent_cache_tactic_syntax,
    subst_function: tent_subst_tactic_syntax,
    // why do we not Drop when local?
    classify_function: _ => Substitute,
  },
)

///|
/// [cons_production_parameter]
fn tent_cons_production_parameter(
  p : GrammarTacticProdItemExpr[Argument],
) -> String? {
  match p {
    TacTerm(_) => None
    TacNonTerm(_, (_, ido)) => ido
  }
}

///|
/// [add_glob_tactic_notation ?deprecation tacobj ids tac]
fn tent_add_glob_tactic_notation(
  deprecation? : @lib.Deprecation,
  tacobj : TacticGrammarObj,
  ids : @list.List[String],
  tac : GlobTacticExpr,
) -> Unit raise {
  let body : AliasTactic = {
    alias_args: ids,
    alias_body: tac,
    alias_deprecation: deprecation,
    alias_is_ml: None,
  }
  @library.Lib::add_leaf(tent_in_tactic_grammar((tacobj, body)))
}

///|
/// [add_glob_tactic_notation_syntax local ~level prods forml]
fn tent_add_glob_tactic_notation_syntax(
  local_ : Bool,
  level~ : Int32,
  prods : GrammarTerminals,
  forml : Bool,
) -> TacticGrammarObj raise {
  let parule = { tacgram_level: level, tacgram_prods: prods, }
  let tacobj = {
    tacobj_key: tent_make_fresh_key(prods),
    tacobj_local: local_,
    tacobj_tacgram: parule,
    tacobj_forml: forml,
  }
  @library.Lib::add_leaf(tent_in_tactic_syntax(tacobj))
  tacobj
}

///|
/// [add_tactic_notation ?deprecation obj expr]: adds a tactic notation in
/// the environment, made of the grammar productions of [obj] and returning
/// the body [expr].
pub fn add_tactic_notation(
  deprecation? : @lib.Deprecation,
  obj : TacticGrammarObj,
  expr : RawTacticExpr,
) -> Unit raise {
  let ids = @list.List(
    obj.tacobj_tacgram.tacgram_prods
    .to_array()
    .filter_map(tent_cons_production_parameter),
  )
  let tac = glob_tactic_env(
    ids,
    @library.Global::env(),
    @engine.empty_binders,
    expr,
  )
  tent_add_glob_tactic_notation(deprecation?, obj, ids, tac)
}

///|
/// [add_tactic_notation_syntax local level prods]
pub fn add_tactic_notation_syntax(
  local_ : Bool,
  level : Int32,
  prods : @list.List[GrammarTacticProdItemExpr[RawArgument]],
) -> TacticGrammarObj raise {
  let ps = []
  for p in prods {
    ps.push(tent_interp_prod_item(p))
  }
  tent_add_glob_tactic_notation_syntax(local_, level~, @list.List(ps), false)
}

// ML Tactic entries ---------------------------------------------------------

///|
/// [exception NonEmptyArgument]
priv suberror TentNonEmptyArgument

///|
/// [extend_atomic_tactic name entries]: ML tactic notations whose use can be
/// restricted to an identifier are added as true Ltac entries.
fn tent_extend_atomic_tactic(
  name : MlTacticName,
  entries : @list.List[GrammarTerminals],
) -> Unit raise {
  let map_prod = (prods : GrammarTerminals) => {
    let (hd, rem) = match prods {
      More(TacTerm(s), tail=rem) => (s, rem)
      _ => abort("Assert_failure: Tacentries.extend_atomic_tactic") // Not handled by the ML extension syntax
    }
    let empty_value = (p : GrammarTacticProdItemExpr[Argument]) => {
      match p {
        TacTerm(_) => raise TentNonEmptyArgument
        TacNonTerm(_, (symb, _)) => {
          let (_typ, e) = tent_prod_item_of_symbol(0, symb)
          let inj = (x : @pretyping.RawGenericArgument) => {
            (@lib.CAst::make(TacArg(TacGeneric(None, x))) : RawTacticExpr)
          }
          let default_ = @parsing.Procq::epsilon_value(inj, e)
          match default_ {
            None => raise TentNonEmptyArgument
            Some(def) =>
              intern_tactic_or_tacarg(
                @interp.empty_glob_sign(
                  strict=true,
                  @kernel.Env::empty(),
                  @engine.empty_binders,
                ),
                def,
              )
          }
        }
      }
    }
    try {
      let vals = []
      for p in rem {
        vals.push(empty_value(p))
      }
      Some((hd, @list.List(vals)))
    } catch {
      TentNonEmptyArgument => None
      e => raise e
    }
  }
  let es = []
  for e in entries {
    es.push(map_prod(e))
  }
  for i, args in es {
    match args {
      None => ()
      Some((id, args)) => {
        let args = args.map(a => Tacexp(GTacexpr(a)))
        let entry = { mltac_name: name, mltac_index: i, }
        let body : GlobTacticExpr = @lib.CAst::make(TacML(entry, args))
        tacenv_register_ltac(false, false, tent_id_of_string(id), body)
      }
    }
  }
}

///|
/// The data passed from the synterp to the interp phase of an ML tactic
/// notation: [(name, level, prods, for_interp)].
priv struct TentMlNotation {
  name : MlTacticName
  level : Int32
  prods : @list.List[GrammarTerminals]
  data : @list.List[(TacticGrammarObj, AliasTactic)]
}

///|
/// [synterp_add_ml_tactic_notation name ~level ?deprecation prods]
fn tent_synterp_add_ml_tactic_notation(
  name : MlTacticName,
  level~ : Int32,
  deprecation? : @lib.Deprecation,
  prods : @list.List[GrammarTerminals],
) -> TentMlNotation raise {
  let len = prods.length()
  let map = (i : Int32, prods : GrammarTerminals) => {
    let get_id = (p : GrammarTacticProdItemExpr[Argument]) => {
      match p {
        TacTerm(_) => None
        TacNonTerm(_, (_, ido)) => ido
      }
    }
    let ids = @list.List(prods.to_array().filter_map(get_id))
    let entry = { mltac_name: name, mltac_index: len - i - 1, }
    let map = (id : String) => {
      (Reference(ArgVar(@lib.CAst::make(id))) : GlobTacticArg)
    }
    let tac : GlobTacticExpr = @lib.CAst::make(TacML(entry, ids.map(map)))
    let tacobj = tent_add_glob_tactic_notation_syntax(
      false,
      level~,
      prods,
      true,
    )
    (
      tacobj,
      {
        alias_args: ids,
        alias_body: tac,
        alias_deprecation: deprecation,
        alias_is_ml: Some(entry),
      },
    )
  }
  let for_interp = []
  for i, p in prods.rev() {
    for_interp.push(map(i, p))
  }
  { name, level, prods, data: @list.List(for_interp), }
}

///|
/// [interp_add_ml_tactic_notation (name, level, prods, data)]
fn tent_interp_add_ml_tactic_notation(n : TentMlNotation) -> Unit raise {
  for o in n.data {
    @library.Lib::add_leaf(tent_in_tactic_grammar(o))
  }
  // We call [extend_atomic_tactic] only for "basic tactics" (the ones at
  // ltac_expr level 0)
  if n.level == 0 {
    tent_extend_atomic_tactic(n.name, n.prods)
  }
}

// Ltac quotations -----------------------------------------------------------

///|
/// [ltac_quotations]
let tent_ltac_quotations : Ref[@sorted_set.SortedSet[String]] = Ref(
  @sorted_set.SortedSet::empty(),
)

///|
/// [create_ltac_quotation ~plugin name f (e, l)]: adds a quotation rule to
/// Ltac, that is, Ltac grammar now accepts arguments of the form
/// ["name" ":" "(" <e> ")"], and generates an argument using [f] on the
/// entry parsed by [e].
pub fn[G] create_ltac_quotation(
  plugin~ : String,
  name : String,
  f : ((@lib.Loc?, G)) -> RawTacticArg raise,
  el : (@parsing.Entry[G], Int32?),
) -> Unit {
  let (e, l) = el
  if tent_ltac_quotations.val.contains(name) {
    abort("Failure: Ltac quotation " + name + " already registered")
  }
  tent_ltac_quotations.val = tent_ltac_quotations.val.insert(name)
  let entry : @parsing.Symbol[RawTacticArg, G] = match l {
    None => @parsing.Procq::symbol_nterm(e)
    Some(l) => @parsing.Procq::symbol_nterml(e, l.to_string())
  }
  let rule = @parsing.Procq::rule_next(
    @parsing.Procq::rule_next(
      @parsing.Procq::rule_next(
        @parsing.Procq::rule_next(
          @parsing.Procq::rule_next(
            @parsing.Procq::rule_stop(),
            @parsing.Procq::symbol_token(@parsing.CLexer::terminal(name)),
          ),
          @parsing.Procq::symbol_token(@parsing.CLexer::terminal(":")),
        ),
        @parsing.Procq::symbol_token(@parsing.CLexer::terminal("(")),
      ),
      entry,
    ),
    @parsing.Procq::symbol_token(@parsing.CLexer::terminal(")")),
  )
  let gram = [
    @parsing.Procq::production_make(rule, _ => {
      v => _ => _ => _ => loc => f((Some(loc), v))
    }),
  ]
  let plugin_uid = (plugin, "tacquot:" + name)
  @vernac.Egramml::grammar_extend(
    ignore_kw=false,
    plugin_uid~,
    tactic_value,
    @parsing.Procq::reuse(None, gram),
  )
}

// Command -------------------------------------------------------------------

///|
/// [is_defined_tac kn]
fn tent_is_defined_tac(kn : @kernel.KerName) -> Bool raise {
  try {
    ignore(interp_ltac(kn))
    true
  } catch {
    e if @lib.Loc::strip(e) is @library.NotFound => false
    e => raise e
  }
}

///|
/// [warn_unusable_identifier]
let tent_warn_unusable_identifier : @lib.WarnMsg[String] = @lib.CWarnings::create(
  name="unusable-identifier",
  category=@lib.CoreCategories::parsing(),
  id => {
    @lib.strbrk("The Ltac name") +
    @lib.spc() +
    @lib.str(id) +
    @lib.spc() +
    @lib.strbrk("may be unusable because of a conflict with a notation.")
  },
)

///|
/// [register_ltac atts defs]: adds new Ltac definitions to the environment.
pub fn register_ltac(
  atts : @vernac.VernacFlags,
  defs : @list.List[TacdefBody],
) -> Unit raise {
  match defs {
    More(TacticRedefinition(qid, body), tail=Empty) => {
      let local_ = @vernac.Attributes::parse(
        @vernac.attr_explicit_hint_locality, atts,
      )
      let local_ : @list.List[@library.Locality] = match local_ {
        Some(local_) => {
          @library.check_locality_nodischarge(local_)
          @list.List([local_])
        }
        None =>
          if @library.Lib::sections_are_opened() {
            @list.List([Local])
          } else {
            @list.List([SuperGlobal, Export])
          }
      }
      let kn = locate_tactic(qid) catch {
        e if @lib.Loc::strip(e) is @library.NotFound =>
          @lib.CErrors::user_err(
            loc?=qid.loc,
            @lib.str("There is no Ltac named ") +
            @library.pr_qualid(qid) +
            @lib.str("."),
          )
        e => raise e
      }
      let ist = make_empty_glob_sign(strict=true)
      let body = intern_tactic_or_tacarg(ist, body)
      for l in local_ {
        redefine_ltac(l, kn, body)
      }
      let name = shortest_qualid_of_tactic(kn)
      @lib.Flags::if_verbose(
        x => @lib.Feedback::msg_info(x),
        @library.pr_qualid(name) + @lib.str(" is redefined"),
      )
    }
    tacl => {
      let (local_, deprecation) = @vernac.Attributes::parse(
        @vernac.Attributes::combine(
          @vernac.attr_locality, @vernac.attr_deprecation,
        ),
        atts,
      )
      let local_ = @library.make_module_locality(local_)
      let map = (d : TacdefBody) => {
        match d {
          TacticDefinition({ loc, v: id, }, body) => {
            let kn = @library.Lib::make_kn(id)
            let id_pp = @lib.str(id)
            if tent_is_defined_tac(kn) {
              @lib.CErrors::user_err(
                loc?,
                @lib.str("There is already an Ltac named ") +
                id_pp +
                @lib.str("."),
              )
            }
            let is_shadowed = try {
              match @parsing.Procq::parse_string(tactic, id) {
                { v: TacArg(_), .. } => false
                _ => true // most probably TacAtom, i.e. a primitive tactic ident
              }
            } catch {
              e =>
                if @lib.CErrors::noncritical(e) {
                  true // prim tactics with args, e.g. "apply"
                } else {
                  raise e
                }
            }
            if is_shadowed {
              tent_warn_unusable_identifier.warn(id)
            }
            (id, body)
          }
          TacticRedefinition(_, _) =>
            @lib.CErrors::user_err(
              @lib.str("Ltac redefinitions not supported in a mutual block."),
            )
        }
      }
      let rfun = []
      for d in tacl {
        rfun.push(map(d))
      }
      let ist = make_empty_glob_sign(strict=true)
      let map = (nb : (String, RawTacticExpr)) => {
        let (name, body) = nb
        let body = intern_tactic_or_tacarg(ist, body)
        (name, body)
      }
      let defs = () => {
        // Register locally the tactic to handle recursivity. This function
        // affects the whole environment, so that we transactify it
        // afterwards.
        let iter_rec = (nb : (String, RawTacticExpr)) => {
          let (sp, kn) = @library.Lib::make_foname(nb.0)
          push_tactic(Until(1), sp, kn)
        }
        for nb in rfun {
          iter_rec(nb)
        }
        let res = []
        for nb in rfun {
          res.push(map(nb))
        }
        res
      }
      let defs = @vernac.VernacstateSystem::protect(_ => defs(), ())
      let iter = (it : (String, GlobTacticExpr)) => {
        let (id, tac) = it
        tacenv_register_ltac(false, local_, deprecation?, id, tac)
        @lib.Flags::if_verbose(
          x => @lib.Feedback::msg_info(x),
          @lib.str(id) + @lib.str(" is defined"),
        )
      }
      for d in defs {
        iter(d)
      }
    }
  }
}

// Queries -------------------------------------------------------------------

///|
/// [Name.print]
fn tent_pr_name(n : @kernel.Name) -> @lib.Pp {
  match n {
    Anonymous => @lib.str("_")
    Name(id) => @lib.str(id)
  }
}

///|
/// [pr_ltac_fun_arg n]
fn tent_pr_ltac_fun_arg(n : @kernel.Name) -> @lib.Pp {
  @lib.spc() + tent_pr_name(n)
}

///|
/// [print_ltacs ()]: display the list of ltac definitions currently
/// available.
pub fn print_ltacs() -> Unit raise {
  let entries = ltac_entries().to_array()
  entries.sort_by((e1, e2) => @kernel.KerName::raw_compare(e1.0, e2.0))
  let res = []
  for e in entries {
    let (kn, entry) = e
    let qid = Some(shortest_qualid_of_tactic(kn)) catch {
      e if @lib.Loc::strip(e) is @library.NotFound => None
      e => raise e
    }
    match qid {
      None => ()
      Some(qid) => res.push((qid, entry.tac_body))
    }
  }
  let pr_entry = (qb : (@library.Qualid, GlobTacticExpr)) => {
    let (qid, body) = qb
    let (l, _t) = match body {
      { v: TacFun((l, t)), .. } => (l, t)
      _ => (@list.List([]), body)
    }
    @lib.hov(2, @library.pr_qualid(qid) + @lib.prlist(tent_pr_ltac_fun_arg, l))
  }
  @lib.Feedback::msg_notice(
    @lib.prlist_with_sep(@lib.fnl, pr_entry, @list.List(res)),
  )
}

///|
/// [locatable_ltac]
let tent_locatable_ltac : String = "Ltac"

///|
/// [split_ltac_fun]
fn tent_split_ltac_fun(
  t : GlobTacticExpr,
) -> (@list.List[@kernel.Name], GlobTacticExpr) {
  match t {
    { v: TacFun((l, t)), .. } => (l, t)
    t => (@list.List([]), t)
  }
}

///|
/// [print_ltac_body qid tac]
fn tent_print_ltac_body(
  qid : @library.Qualid,
  tac : LtacEntry,
) -> @lib.Pp raise {
  let redefined = match tac.tac_redef {
    Empty => @lib.mt()
    mods => {
      let pr_one = (mp : @kernel.ModPath) => {
        let qid = @library.Nametab::shortest_qualid_of_module(mp) catch {
          e if @lib.Loc::strip(e) is @library.NotFound =>
            @library.Nametab::shortest_qualid_of_dir(DirOpenModule(mp)) catch {
              e if @lib.Loc::strip(e) is @library.NotFound =>
                @library.Nametab::shortest_qualid_of_dir(DirOpenModtype(mp))
              e => raise e
            }
          e => raise e
        }
        @library.pr_qualid(qid)
      }
      let redef = prlist_with_sep_r(@lib.fnl, pr_one, mods)
      @lib.fnl() + @lib.str("Redefined by:") + @lib.fnl() + redef
    }
  }
  let (l, t) = tent_split_ltac_fun(tac.tac_body)
  let body = pr_glob_tactic(@library.Global::env(), t)
  @lib.hv(
    2,
    @lib.hov(
      2,
      @lib.str("Ltac") +
      @lib.spc() +
      @library.pr_qualid(qid) +
      @lib.prlist(tent_pr_ltac_fun_arg, l) +
      @lib.spc() +
      @lib.str(":="),
    ) +
    @lib.spc() +
    body,
  ) +
  redefined
}

///|
/// [KerName.Map.find kn (Tacenv.ltac_entries ())]
fn tent_find_entry(kn : @kernel.KerName) -> LtacEntry raise @library.NotFound {
  match ltac_entries().get(kn) {
    Some(e) => e
    None => raise @library.NotFound
  }
}

///|
fn init_tacentries_1() -> Unit {
  let locate = (qid : @library.Qualid) => {
    Some((qid, locate_tactic(qid))) catch {
      e if @lib.Loc::strip(e) is @library.NotFound => None
      e => raise e
    }
  }
  let locate_all : (@library.Qualid) -> @list.List[
    (@library.Qualid, @kernel.KerName),
  ] raise = qid => locate_extended_all_tactic(qid).map(kn => (qid, kn))
  let shortest_qualid = (qk : (@library.Qualid, @kernel.KerName)) => {
    shortest_qualid_of_tactic(qk.1)
  }
  let name = (qk : (@library.Qualid, @kernel.KerName)) => {
    let path = @library.pr_path(path_of_tactic(qk.1))
    @lib.str("Ltac") + @lib.spc() + path
  }
  let print = (qk : (@library.Qualid, @kernel.KerName)) => {
    let (qid, kn) = qk
    let tac = tent_find_entry(kn)
    tent_print_ltac_body(qid, tac)
  }
  let about = name
  @vernac.register_locatable(tent_locatable_ltac, {
    locate,
    locate_all,
    shortest_qualid,
    name,
    print,
    about,
  })
}

///|
/// [print_located_tactic qid]: display the absolute name of a tactic.
pub fn print_located_tactic(qid : @library.Qualid) -> Unit raise {
  @lib.Feedback::msg_notice(
    @vernac.print_located_other(
      @library.Global::env(),
      tent_locatable_ltac,
      qid,
    ),
  )
}

///|
/// [print_ltac qid]: display the definition of a tactic.
pub fn print_ltac(qid : @library.Qualid) -> @lib.Pp raise {
  try {
    let kn = locate_tactic(qid)
    let tac = tent_find_entry(kn)
    tent_print_ltac_body(qid, tac)
  } catch {
    e if @lib.Loc::strip(e) is @library.NotFound =>
      @lib.CErrors::user_err(
        @library.pr_qualid(qid) +
        @lib.spc() +
        @lib.str("is not a user defined tactic."),
      )
    e => raise e
  }
}

// Grammar -------------------------------------------------------------------

///|
fn init_tacentries_2() -> Unit {
  let entries = @list.List([
    @parsing.Procq::entry_any(ltac_expr),
    @parsing.Procq::entry_any(simple_tactic),
    @parsing.Procq::entry_any(tactic_value),
  ])
  @parsing.Procq::register_grammars_by_name("tactic", entries)
}
