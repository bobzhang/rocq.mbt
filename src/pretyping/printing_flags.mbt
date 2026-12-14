// Port of pretyping/printingFlags.ml: printing flags and options.
//
// Deviations:
// * All options and tables are declared at initialisation (top-level
//   [let]s). A failure to declare one (a duplicate option key) is an
//   [abort].
// * The OCaml sub-modules [Detype], [Extern], [Extern.FactorizeEqns],
//   [Extern.Records] and the type [t] are the structs [DetypeFlags],
//   [ExternFlags], [FactorizeEqnsFlags], [RecordsFlags] and
//   [PrintingFlags]; their functions are static methods.
// * The getters obtained with [declare_bool_option_and_ref] are exposed
//   as functions ([print_sort_quality ()] etc.).
// * [Nametab.pr_global_env] raising [Not_found] inside a table printer
//   (an uncaught exception in OCaml) is an [abort]: the [Goptions] printer
//   fields cannot raise (non-raising closure).
// * [Environ.QInd.canonize] is the identity.

///|
fn make_flag(key : Array[String], v : Bool) -> Ref[Bool] {
  let r = Ref(v)
  @library.declare_bool_option({
    optstage: Interp,
    optdepr: None,
    optkey: key,
    optread: () => r.val,
    optwrite: b => r.val = b,
  }) catch {
    e => abort("PrintingFlags: cannot declare option: " + @lib.string_of_ppcmds(@lib.CErrors::print(e)))
  }
  r
}

///|
fn make_getter(key : Array[String], value : Bool) -> @library.Getter[Bool] {
  @library.declare_bool_option_and_ref(key~, value~) catch {
    e => abort("PrintingFlags: cannot declare option: " + @lib.string_of_ppcmds(@lib.CErrors::print(e)))
  }
}

///|
/// detyping + extern + random stuff
pub let raw_print : Ref[Bool] = make_flag(["Printing", "All"], false)

///|
/// detyping + extern + a few extra things (eg About)
pub let print_universes : Ref[Bool] = make_flag(["Printing", "Universes"], false)

///|
let print_sort_quality_getter : @library.Getter[Bool] = make_getter(
  ["Printing", "Sort", "Qualities"],
  true,
)

///|
/// detyping
pub fn print_sort_quality() -> Bool {
  (print_sort_quality_getter.get)()
}

///|
/// detyping
pub let print_evar_arguments : Ref[Bool] = make_flag(
  ["Printing", "Existential", "Instances"],
  false,
)

///|
let print_wildcard_getter : @library.Getter[Bool] = make_getter(
  ["Printing", "Wildcard"],
  true,
)

///|
/// detyping
pub fn print_wildcard() -> Bool {
  (print_wildcard_getter.get)()
}

///|
let fast_name_generation_getter : @library.Getter[Bool] = make_getter(
  ["Fast", "Name", "Printing"],
  false,
)

///|
/// detyping
pub fn fast_name_generation() -> Bool {
  (fast_name_generation_getter.get)()
}

///|
let synthetize_type_getter : @library.Getter[Bool] = make_getter(
  ["Printing", "Synth"],
  true,
)

///|
/// detyping
pub fn synthetize_type() -> Bool {
  (synthetize_type_getter.get)()
}

///|
let print_matching_getter : @library.Getter[Bool] = make_getter(
  ["Printing", "Matching"],
  true,
)

///|
/// detyping
pub fn print_matching() -> Bool {
  (print_matching_getter.get)()
}

///|
let print_primproj_params_getter : @library.Getter[Bool] = make_getter(
  ["Printing", "Primitive", "Projection", "Parameters"],
  false,
)

///|
/// detyping
pub fn print_primproj_params() -> Bool {
  (print_primproj_params_getter.get)()
}

///|
let print_unfolded_primproj_asmatch_getter : @library.Getter[Bool] = make_getter(
  ["Printing", "Unfolded", "Projection", "As", "Match"],
  false,
)

///|
/// detyping
pub fn print_unfolded_primproj_asmatch() -> Bool {
  (print_unfolded_primproj_asmatch_getter.get)()
}

///|
let print_match_paramunivs_getter : @library.Getter[Bool] = make_getter(
  ["Printing", "Match", "All", "Subterms"],
  false,
)

///|
/// detyping
pub fn print_match_paramunivs() -> Bool {
  (print_match_paramunivs_getter.get)()
}

///|
let print_relevances_getter : @library.Getter[Bool] = make_getter(
  ["Printing", "Relevance", "Marks"],
  false,
)

///|
/// detyping
pub fn print_relevances() -> Bool {
  (print_relevances_getter.get)()
}

///|
/// detyping
pub let always_print_regular_match_style : Ref[Bool] = make_flag(
  ["Printing", "Regular", "Matches"],
  false,
)

///|
let print_factorize_match_patterns_getter : @library.Getter[Bool] = make_getter(
  ["Printing", "Factorizable", "Match", "Patterns"],
  true,
)

///|
/// detyping.ml but extern time
pub fn print_factorize_match_patterns() -> Bool {
  (print_factorize_match_patterns_getter.get)()
}

///|
/// detyping.ml but extern time
pub let print_allow_match_default_clause : Ref[Bool] = make_flag(
  ["Printing", "Allow", "Match", "Default", "Clause"],
  true,
)

///|
/// extern
pub let print_coercions : Ref[Bool] = make_flag(["Printing", "Coercions"], false)

///|
/// extern + ppconstr
pub let print_parentheses : Ref[Bool] = make_flag(
  ["Printing", "Parentheses"],
  false,
)

///|
/// constant for now, TODO expose as a new option (extern)
pub fn print_implicits_explicit_args() -> Bool {
  false
}

///|
/// extern
pub let print_implicits : Ref[Bool] = make_flag(["Printing", "Implicit"], false)

///|
/// extern
pub let print_implicits_defensive : Ref[Bool] = make_flag(
  ["Printing", "Implicit", "Defensive"],
  true,
)

///|
/// extern
pub let print_projections : Ref[Bool] = make_flag(
  ["Printing", "Projections"],
  false,
)

///|
/// extern
pub let print_no_symbol : Ref[Bool] = {
  let r = Ref(false)
  // Printing Notations uses a negated ref for convenience in
  // Himsg.explicit_flags
  @library.declare_bool_option({
    optstage: Interp,
    optdepr: None,
    optkey: ["Printing", "Notations"],
    optread: () => !r.val,
    optwrite: b => r.val = !b,
  }) catch {
    e => abort("PrintingFlags: cannot declare option: " + @lib.string_of_ppcmds(@lib.CErrors::print(e)))
  }
  r
}

///|
/// extern
pub let print_raw_literal : Ref[Bool] = make_flag(
  ["Printing", "Raw", "Literals"],
  false,
)

///|
let print_use_implicit_types_getter : @library.Getter[Bool] = make_getter(
  ["Printing", "Use", "Implicit", "Types"],
  true,
)

///|
/// extern
pub fn print_use_implicit_types() -> Bool {
  (print_use_implicit_types_getter.get)()
}

///|
let get_record_print_getter : @library.Getter[Bool] = make_getter(
  ["Printing", "Records"],
  true,
)

///|
/// extern
pub fn get_record_print() -> Bool {
  (get_record_print_getter.get)()
}

///|
let print_float_getter : @library.Getter[Bool] = make_getter(
  ["Printing", "Float"],
  true,
)

///|
/// extern
pub fn print_float() -> Bool {
  (print_float_getter.get)()
}

///|
/// extern (option handled by topfmt)
let extern_depth_ref : Ref[Int?] = Ref(None)

///|
/// [set_extern_depth d]
pub fn set_extern_depth(d : Int?) -> Unit {
  extern_depth_ref.val = d
}

///|
/// [extern_depth ()]
pub fn extern_depth() -> Int? {
  extern_depth_ref.val
}

///|
/// [encode_record env r]
fn encode_record(
  _env : @kernel.Env,
  r : @lib.CAst[@library.FullPath],
) -> @kernel.Inductive raise {
  let indsp = @library.Nametab::global_inductive(r)
  if !Structure::mem(@library.Global::env(), indsp) {
    @lib.user_err(loc?=r.loc, @lib.str("This type is not a structure type."))
  }
  indsp
}

///|
fn printing_inductive_printer(ind : @kernel.Inductive) -> @lib.Pp {
  @library.Nametab::pr_global_env(@sorted_set.SortedSet::empty(), IndRef(ind)) catch {
    _ => abort("Not_found: PrintingFlags: Nametab.pr_global_env")
  }
}

///|
/// [PrintingInductiveMake (Test)]
fn printing_inductive_make(
  field : String,
  title : String,
  member_message : (@lib.Pp, Bool) -> @lib.Pp,
) -> @library.RefConvertArg[@kernel.Inductive] {
  {
    encode: encode_record,
    subst: @kernel.subst_ind,
    check_local: (_, _) => (),
    discharge: i => i,
    printer: printing_inductive_printer,
    key: ["Printing", field],
    title,
    member_message: (x, b) => member_message(printing_inductive_printer(x), b),
  }
}

///|
/// [PrintingRecord = Goptions.MakeRefTable(PrintingRecordRecord)]
pub let printing_record : @library.Table[@kernel.Inductive] = @library.make_ref_table(
  printing_inductive_make(
    "Record",
    "Types leading to pretty-printing using record notation: ",
    (s, b) => @lib.str("Terms of ") +
      s +
      @lib.str(
        if b {
          " are printed using record notation"
        } else {
          " are not printed using record notation"
        },
      ),
  ),
)

///|
/// [PrintingConstructor = Goptions.MakeRefTable(PrintingRecordConstructor)]
pub let printing_constructor : @library.Table[@kernel.Inductive] = @library.make_ref_table(
  printing_inductive_make(
    "Constructor",
    "Types leading to pretty-printing using constructor form: ",
    (s, b) => @lib.str("Terms of ") +
      s +
      @lib.str(
        if b {
          " are printed using constructor form"
        } else {
          " are not printed using constructor form"
        },
      ),
  ),
)

///|
/// [Detype.t]
#derive(Eq, Debug)
pub(all) struct DetypeFlags {
  universes : Bool
  qualities : Bool
  relevances : Bool
  evar_instances : Bool
  wildcard : Bool
  fast_names : Bool
  synth_match_return : Bool
  matching : Bool
  primproj_params : Bool
  unfolded_primproj_as_match : Bool
  match_paramunivs : Bool
  always_regular_match_style : Bool
  // XXX is there a better word than "nonpropositional"?
  nonpropositional_letin_types : Bool
}

///|
/// [Detype.current_ignore_raw ()]
pub fn DetypeFlags::current_ignore_raw() -> DetypeFlags {
  {
    universes: print_universes.val,
    qualities: print_sort_quality(),
    relevances: print_relevances(),
    evar_instances: print_evar_arguments.val,
    wildcard: print_wildcard(),
    fast_names: fast_name_generation(),
    synth_match_return: synthetize_type(),
    matching: print_matching(),
    primproj_params: print_primproj_params(),
    unfolded_primproj_as_match: print_unfolded_primproj_asmatch(),
    match_paramunivs: print_match_paramunivs(),
    always_regular_match_style: always_print_regular_match_style.val,
    // not yet exposed (except through Printing All)
    nonpropositional_letin_types: false,
  }
}

///|
/// [Detype.make_raw flags]
pub fn DetypeFlags::make_raw(flags : DetypeFlags) -> DetypeFlags {
  {
    ..flags,
    synth_match_return: false,
    always_regular_match_style: true,
    matching: false,
    nonpropositional_letin_types: true,
  }
}

///|
/// [Detype.current ()]
pub fn DetypeFlags::current() -> DetypeFlags {
  let flags = DetypeFlags::current_ignore_raw()
  if raw_print.val {
    DetypeFlags::make_raw(flags)
  } else {
    flags
  }
}

///|
/// [Extern.FactorizeEqns.t]
#derive(Eq, Debug)
pub(all) struct FactorizeEqnsFlags {
  factorize_match_patterns : Bool
  allow_match_default_clause : Bool
}

///|
/// [Extern.FactorizeEqns.current_ignore_raw ()]
pub fn FactorizeEqnsFlags::current_ignore_raw() -> FactorizeEqnsFlags {
  {
    factorize_match_patterns: print_factorize_match_patterns(),
    allow_match_default_clause: print_allow_match_default_clause.val,
  }
}

///|
/// [Extern.FactorizeEqns.make_raw]: all flags are overridden, but for
/// forwards compat we still take the base flags.
pub fn FactorizeEqnsFlags::make_raw(
  _flags : FactorizeEqnsFlags,
) -> FactorizeEqnsFlags {
  { factorize_match_patterns: false, allow_match_default_clause: false }
}

///|
/// [Extern.FactorizeEqns.current ()]
pub fn FactorizeEqnsFlags::current() -> FactorizeEqnsFlags {
  let flags = FactorizeEqnsFlags::current_ignore_raw()
  if raw_print.val {
    FactorizeEqnsFlags::make_raw(flags)
  } else {
    flags
  }
}

///|
/// [Extern.Records.t]
#derive(Eq, Debug)
pub(all) struct RecordsFlags {
  default : Bool
  force_record : @sorted_set.SortedSet[@kernel.Inductive]
  force_constructor : @sorted_set.SortedSet[@kernel.Inductive]
}

///|
/// [Extern.Records.current_ignore_raw ()]
pub fn RecordsFlags::current_ignore_raw() -> RecordsFlags {
  {
    default: get_record_print(),
    force_record: printing_record.v(),
    force_constructor: printing_constructor.v(),
  }
}

///|
/// [Extern.Records.make_raw]
pub fn RecordsFlags::make_raw(_flags : RecordsFlags) -> RecordsFlags {
  {
    default: false,
    force_record: @sorted_set.SortedSet::empty(),
    force_constructor: @sorted_set.SortedSet::empty(),
  }
}

///|
/// [Extern.Records.current ()]
pub fn RecordsFlags::current() -> RecordsFlags {
  let flags = RecordsFlags::current_ignore_raw()
  if raw_print.val {
    RecordsFlags::make_raw(flags)
  } else {
    flags
  }
}

///|
/// [Extern.Records.use_record_syntax flags r]
pub fn RecordsFlags::use_record_syntax(
  flags : RecordsFlags,
  r : @kernel.Inductive,
) -> Bool {
  (flags.default && !flags.force_constructor.contains(r)) ||
  flags.force_record.contains(r)
}

///|
/// [Extern.t]
#derive(Eq, Debug)
pub(all) struct ExternFlags {
  use_implicit_types : Bool
  records : RecordsFlags
  implicits : Bool
  implicits_explicit_args : Bool
  implicits_defensive : Bool
  coercions : Bool
  parentheses : Bool
  notations : Bool
  raw_literals : Bool
  projections : Bool
  float : Bool
  factorize_eqns : FactorizeEqnsFlags
  depth : Int?
}

///|
/// [Extern.current_ignore_raw ()]
pub fn ExternFlags::current_ignore_raw() -> ExternFlags {
  {
    use_implicit_types: print_use_implicit_types(),
    records: RecordsFlags::current_ignore_raw(),
    implicits: print_implicits.val,
    implicits_explicit_args: print_implicits_explicit_args(),
    implicits_defensive: print_implicits_defensive.val,
    coercions: print_coercions.val,
    parentheses: print_parentheses.val,
    notations: !print_no_symbol.val,
    raw_literals: print_raw_literal.val,
    projections: print_projections.val,
    float: print_float(),
    factorize_eqns: FactorizeEqnsFlags::current_ignore_raw(),
    depth: extern_depth(),
  }
}

///|
/// [Extern.make_raw flags]
pub fn ExternFlags::make_raw(flags : ExternFlags) -> ExternFlags {
  {
    ..flags,
    records: RecordsFlags::make_raw(flags.records),
    use_implicit_types: false,
    implicits: true,
    implicits_explicit_args: false,
    coercions: true,
    raw_literals: true,
    notations: false,
    projections: false,
    factorize_eqns: FactorizeEqnsFlags::make_raw(flags.factorize_eqns),
  }
}

///|
/// [Extern.current ()]
pub fn ExternFlags::current() -> ExternFlags {
  let flags = ExternFlags::current_ignore_raw()
  if raw_print.val {
    ExternFlags::make_raw(flags)
  } else {
    flags
  }
}

///|
/// [PrintingFlags.t]
#derive(Eq, Debug)
pub(all) struct PrintingFlags {
  detype : DetypeFlags
  extern_ : ExternFlags
}

///|
/// [make_raw flags]
pub fn PrintingFlags::make_raw(flags : PrintingFlags) -> PrintingFlags {
  {
    detype: DetypeFlags::make_raw(flags.detype),
    extern_: ExternFlags::make_raw(flags.extern_),
  }
}

///|
/// [current ()]
pub fn PrintingFlags::current() -> PrintingFlags {
  { detype: DetypeFlags::current(), extern_: ExternFlags::current() }
}

///|
/// [current_ignore_raw ()]
pub fn PrintingFlags::current_ignore_raw() -> PrintingFlags {
  {
    detype: DetypeFlags::current_ignore_raw(),
    extern_: ExternFlags::current_ignore_raw(),
  }
}

///|
/// Force the declaration of every option and table at initialisation
/// (as OCaml does when the module is linked), even if a flag is never
/// read.
fn init {
  @clib.keep_alive(raw_print)
  @clib.keep_alive(print_universes)
  @clib.keep_alive(print_sort_quality_getter)
  @clib.keep_alive(print_evar_arguments)
  @clib.keep_alive(print_wildcard_getter)
  @clib.keep_alive(fast_name_generation_getter)
  @clib.keep_alive(synthetize_type_getter)
  @clib.keep_alive(print_matching_getter)
  @clib.keep_alive(print_primproj_params_getter)
  @clib.keep_alive(print_unfolded_primproj_asmatch_getter)
  @clib.keep_alive(print_match_paramunivs_getter)
  @clib.keep_alive(print_relevances_getter)
  @clib.keep_alive(always_print_regular_match_style)
  @clib.keep_alive(print_factorize_match_patterns_getter)
  @clib.keep_alive(print_allow_match_default_clause)
  @clib.keep_alive(print_coercions)
  @clib.keep_alive(print_parentheses)
  @clib.keep_alive(print_implicits)
  @clib.keep_alive(print_implicits_defensive)
  @clib.keep_alive(print_projections)
  @clib.keep_alive(print_no_symbol)
  @clib.keep_alive(print_raw_literal)
  @clib.keep_alive(print_use_implicit_types_getter)
  @clib.keep_alive(get_record_print_getter)
  @clib.keep_alive(print_float_getter)
  @clib.keep_alive(printing_record)
  @clib.keep_alive(printing_constructor)
}
