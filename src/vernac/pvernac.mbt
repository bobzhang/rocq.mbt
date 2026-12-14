// Port of vernac/pvernac.ml (and pvernac.mli): the vernacular grammar
// entries and the proof modes.
//
// Deviations:
// - [proof_mode_entry] (a GADT hiding the type of raw tactic expressions)
//   is the struct [ProofModeEntry], built with [ProofModeEntry::make]; the
//   hidden type is erased in the closure [parse_generic_tactic] (parse with
//   [tactic_expr_entry], then [Gentactic.of_raw wit_tactic_expr]).
// - The entries of [Pvernac.Vernac_] are top-level values with their OCaml
//   names ([gallina], [gallina_ext], [command], [syntax], [vernac_control],
//   [inductive_or_record_definition], [fix_definition], [noedit_mode],
//   [command_entry], [generic_tactic], [red_expr], [hint_info]), so that the
//   GLOBAL declarations of g_vernac.mlg/g_proofs.mlg refer to them, except
//   [Vernac_.main_entry] which is [vernac_main_entry] ([main_entry] is the
//   function [Pvernac.main_entry]). [Vernac_.select_command_entry] is
//   [select_command_entry]. [Unsafe.set_tactic_entry] is
//   [pvernac_unsafe_set_tactic_entry].
// - The proof-mode table (a [Hashtbl]) is a [Map]; [list_proof_modes]
//   returns a [SortedMap] (OCaml's [CString.Map]: [String.compare] order is
//   only observable through iteration, use [@clib.CString::compare] there).
// - The registrations of [Redexpr.wit_red_expr] and
//   [Gentactic.wit_generic_tactic] in [fn init].

///|
/// [Pvernac.proof_mode_entry]
pub struct ProofModeEntry {
  command_entry : @parsing.Entry[VernacExpr]
  parse_generic_tactic : (@gramlib.LStream[@parsing.KeywordState, @parsing.Tok]) -> Result[
    @tactics.RawGenericTactic,
    Unit,
  ] raise
}

///|
/// [ProofMode { command_entry; wit_tactic_expr; tactic_expr_entry }]
pub fn[R, G] ProofModeEntry::make(
  command_entry~ : @parsing.Entry[VernacExpr],
  wit_tactic_expr~ : @tactics.GentacticTag[R, G],
  tactic_expr_entry~ : @parsing.Entry[R],
) -> ProofModeEntry {
  {
    command_entry,
    parse_generic_tactic: strm => {
      match @parsing.Procq::entry_parse_token_stream(tactic_expr_entry, strm) {
        Ok(v) => Ok(@tactics.Gentactic::of_raw(wit_tactic_expr, v))
        Err(e) => Err(e)
      }
    },
  }
}

///|
/// [Pvernac.proof_mode] (abstract: a registered proof mode name).
pub type ProofMode = String

///|
let pvernac_proof_modes : Map[String, ProofModeEntry] = {}

///|
/// [Pvernac.register_proof_mode]
pub fn register_proof_mode(ename : String, e : ProofModeEntry) -> ProofMode {
  pvernac_proof_modes[ename] = e
  ename
}

///|
fn pvernac_find_proof_mode(ename : String) -> ProofModeEntry {
  match pvernac_proof_modes.get(ename) {
    Some(e) => e
    None => abort("proof mode not found: " + ename)
  }
}

///|
/// [Pvernac.lookup_proof_mode]
pub fn lookup_proof_mode(name : String) -> ProofMode? {
  if pvernac_proof_modes.contains(name) {
    Some(name)
  } else {
    None
  }
}

///|
/// [Pvernac.list_proof_modes]
pub fn list_proof_modes() -> @sorted_map.SortedMap[String, ProofModeEntry] {
  let mut m = @sorted_map.SortedMap::new()
  for k, v in pvernac_proof_modes {
    m = m.add(k, v)
  }
  m
}

///|
/// [Pvernac.proof_mode_to_string]
pub fn proof_mode_to_string(name : ProofMode) -> String {
  name
}

///|
/// [Pvernac.proof_mode_opt_name]
pub let proof_mode_opt_name : Array[String] = ["Default", "Proof", "Mode"]

///|
/// [Pvernac.Vernac_.noedit_mode]
pub let noedit_mode : @parsing.Entry[VernacExpr] = @parsing.Procq::entry_make(
  "noedit_command",
)

///|
let pvernac_noedit_tactic_expr : @parsing.Entry[@pretyping.Empty] = @parsing.Procq::entry_make(
  "noedit_tactic_expr",
)

///|
let pvernac_noedit_mode_entry : ProofModeEntry = ProofModeEntry::make(
  command_entry=noedit_mode,
  wit_tactic_expr=@tactics.Gentactic::empty(),
  tactic_expr_entry=pvernac_noedit_tactic_expr,
)

///|
let pvernac_default_proof_mode : @library.Getter[ProofMode] = @library.declare_interpreted_string_option_and_ref(
  stage=Synterp,
  key=proof_mode_opt_name,
  value=register_proof_mode("Noedit", pvernac_noedit_mode_entry),
  name => {
    match lookup_proof_mode(name) {
      Some(pm) => pm
      None => @lib.user_err(@lib.str("No proof mode named \"\{name}\"."))
    }
  },
  proof_mode_to_string,
) catch {
  e => abort("Pvernac: " + @lib.string_of_ppcmds(@lib.CErrors::print(e)))
}

///|
/// [Pvernac.get_default_proof_mode]
pub fn get_default_proof_mode() -> ProofMode {
  (pvernac_default_proof_mode.get)()
}

///|
let pvernac_command_entry_ref : Ref[ProofMode?] = Ref(None)

// The different kinds of vernacular commands

///|
/// [Vernac_.gallina]
pub let gallina : @parsing.Entry[SynpureVernacExpr] = @parsing.Procq::entry_make(
  "gallina",
)

///|
/// [Vernac_.gallina_ext]
pub let gallina_ext : @parsing.Entry[VernacExpr] = @parsing.Procq::entry_make(
  "gallina_ext",
)

///|
/// [Vernac_.command]
pub let command : @parsing.Entry[VernacExpr] = @parsing.Procq::entry_make(
  "command",
)

///|
/// [Vernac_.syntax]
pub let syntax : @parsing.Entry[VernacExpr] = @parsing.Procq::entry_make(
  "syntax_command",
)

///|
/// [Vernac_.vernac_control]
pub let vernac_control : @parsing.Entry[VernacControl] = @parsing.Procq::entry_make(
  "vernac_control",
)

///|
/// [Vernac_.inductive_or_record_definition]
pub let inductive_or_record_definition : @parsing.Entry[
  (InductiveExpr, @list.List[NotationDeclaration]),
] = @parsing.Procq::entry_make("inductive_or_record_definition")

///|
/// [Vernac_.fix_definition]
pub let fix_definition : @parsing.Entry[FixpointExpr] = @parsing.Procq::entry_make(
  "fix_definition",
)

///|
/// [Vernac_.red_expr]
pub let red_expr : @parsing.Entry[@tactics.RawRedExpr] = @parsing.Procq::entry_make(
  "red_expr",
)

///|
/// [Vernac_.hint_info]
pub let hint_info : @parsing.Entry[HintInfoExpr] = @parsing.Procq::entry_make(
  "hint_info",
)

///|
/// [Vernac_.main_entry]: the main vernac entry.
pub let vernac_main_entry : @parsing.Entry[VernacControl?] = {
  let e : @parsing.Entry[VernacControl?] = @parsing.Procq::entry_make("vernac")
  let act_vernac : (VernacControl) -> ((@lib.Loc) -> VernacControl? raise) raise = v => {
    _ => Some(v)
  }
  let act_eoi : (Unit) -> ((@lib.Loc) -> VernacControl? raise) raise = _ => {
    _ => None
  }
  let rule = [
    @parsing.Procq::production_make(
      @parsing.Procq::rule_next(
        @parsing.Procq::rule_stop(),
        @parsing.Procq::symbol_token(@parsing.Tok::peoi()),
      ),
      act_eoi,
    ),
    @parsing.Procq::production_make(
      @parsing.Procq::rule_next(
        @parsing.Procq::rule_stop(),
        @parsing.Procq::symbol_nterm(vernac_control),
      ),
      act_vernac,
    ),
  ]
  // NB ignore_kw doesn't matter, no potential keywords here
  @parsing.Procq::grammar_extend(
    e,
    @parsing.Procq::fresh(@gramlib.Position::First, [(None, None, rule)]),
    ignore_kw=true,
  )
  e
}

///|
/// [Vernac_.select_command_entry]
pub fn select_command_entry(spec : ProofMode?) -> @parsing.Entry[VernacExpr] {
  match spec {
    None => noedit_mode
    Some(ename) => pvernac_find_proof_mode(ename).command_entry
  }
}

///|
fn pvernac_parse_generic_tactic(
  strm : @gramlib.LStream[@parsing.KeywordState, @parsing.Tok],
) -> Result[@tactics.RawGenericTactic, Unit] raise {
  let mode = get_default_proof_mode()
  (pvernac_find_proof_mode(mode).parse_generic_tactic)(strm)
}

///|
/// [Vernac_.command_entry]
pub let command_entry : @parsing.Entry[VernacExpr] = @parsing.Procq::entry_of_parser(
  "command_entry",
  (_kwstate, strm) => {
    @parsing.Procq::entry_parse_token_stream(
      select_command_entry(pvernac_command_entry_ref.val),
      strm,
    )
  },
)

///|
/// [Vernac_.generic_tactic]
pub let generic_tactic : @parsing.Entry[@tactics.RawGenericTactic] = @parsing.Procq::entry_of_parser(
  "generic_tactic",
  (_kwstate, strm) => pvernac_parse_generic_tactic(strm),
)

///|
/// [Pvernac.Unsafe.set_tactic_entry]
pub fn pvernac_unsafe_set_tactic_entry(oname : ProofMode?) -> Unit {
  pvernac_command_entry_ref.val = oname
}

///|
/// [Pvernac.main_entry]: reads an optional vernac command.
pub fn main_entry(proof_mode : ProofMode?) -> @parsing.Entry[VernacControl?] {
  pvernac_unsafe_set_tactic_entry(proof_mode)
  vernac_main_entry
}

///|
fn init {
  @parsing.Procq::register_grammar(@tactics.wit_red_expr, red_expr)
  @parsing.Procq::register_grammar(@tactics.wit_generic_tactic, generic_tactic)
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(vernac_main_entry)
}
