// Port of plugins/extraction/table.ml (+ table.mli), second part: the
// options, summaries and library objects of the Extraction auxiliary
// commands, and the commands themselves (the first part is table.mbt).
//
// Registrations (top-level [let]s, kept alive and run in upstream's source
// order by init_order.mbt): the summaries "ExtrBlacklist", "ExtrLang",
// "ExtrInline", "ExtrForeign", "ExtrCallback", "ExtrImplicit",
// "ExtrCustom", "ExtrCustomMatchs"; the options [Extraction Output
// Directory], [Extraction AccessOpaque], [Extraction AutoInline],
// [Extraction TypeExpand], [Extraction KeepSingleton], [Extraction Prefix],
// [Extraction Optimize] and [Extraction Flag] (the two [let () =] blocks,
// [init_table_1] and [init_table_2]), [Extraction Conservative Types],
// [Extraction File Comment], [Extraction SafeImplicits]; the library
// objects "Extraction Lang", "Extraction Inline", "Extraction Foreign",
// "Extraction Callback", "Reset Extraction Inline", "Reset Extraction
// Foreign", "Reset Extraction Callback", "Extraction Implicit",
// "Extraction Blacklist", "Reset Extraction Blacklist", "ML extractions",
// "ML extractions custom matches"; the warnings (table.mbt, and
// "deprecated-extract-callback-implicit-name" here).
//
// Deviations:
// - The getters of the options declared with [declare_*_option_and_ref]
//   are top-level [let]s holding the [@library.Getter]; the functions of
//   the interface ([access_opaque ()], [prefix ()], ...) read them. A
//   failure to declare an option at initialisation aborts.
// - [System.mkdir] is [@vernac.system_mkdir] (the [Unix.mkdir] of the
//   output file system hook of src/vernac, [@vernac.set_output_file_system],
//   installed on the real file system by src/toplevel's
//   [install_os_hooks]); [!System.output_directory] is
//   [@vernac.system_output_directory]; [Sys.getcwd ()] is the [getcwd] of
//   Loadpath's file system ([@vernac.get_file_system()]).
// - [Hook.make ()] for [type_scheme_nb_args_hook]: the hook is a private
//   cell set by [set_type_scheme_nb_args_hook] (Extraction's
//   [Hook.set type_scheme_nb_args_hook type_scheme_nb_args]); getting it
//   unset or setting it twice aborts (OCaml: [assert false]).
// - [Pp.fmt "...@ ...%s..."] (the message of
//   [deprecated_callback_noalias]) is the sequence of the literal strings
//   and the argument, with [brk(1, 0)] for [@ ].
// - [Refset'.fold] / [Refmap'.domain] / [Refmap'.find] follow the order of
//   [Global] (miniml.mbt); [Refmap'.find] raises [@clib.NotFound]
//   ([find_callback], [find_custom], [find_type_custom],
//   [find_custom_match]); [indref_of_match]'s [Not_found] is [None].
// - [extract_constant_generic]'s [error_constant ?loc:r.CAst.loc] and
//   friends use the location of the qualid.
// - [List.fold_right] (blacklist entries, inline and foreign entries)
//   processes the list from its end, as OCaml (the first [Id.of_string]
//   error raised by [add_blacklist_entries] is the one of the last
//   invalid entry).

///|
/// [blacklist_table]: Extraction Blacklist of filenames not to use while
/// extracting.
let blacklist_table : Ref[@sorted_set.SortedSet[String]] = @library.Summary::ref_(
  name="ExtrBlacklist",
  @sorted_set.SortedSet::empty(),
)

// The Extraction auxiliary commands.
//
// The objects defined below should survive an arbitrary time, so we
// register them to coq save/undo mechanism.

///|
/// [my_bool_option name value]
fn my_bool_option(name : String, value : Bool) -> @library.Getter[Bool] {
  @library.declare_bool_option_and_ref(key=["Extraction", name], value~) catch {
    e =>
      abort(
        "Table: cannot declare option: " +
        @lib.string_of_ppcmds(@lib.CErrors::print(e)),
      )
  }
}

// Extraction Output Directory

///|
/// [warn_using_current_directory]
let warn_using_current_directory : @lib.WarnMsg[String] = @lib.CWarnings::create(
  name="extraction-default-directory",
  category=@lib.CoreCategories::extraction(),
  s => {
    @lib.strbrk("Setting extraction output directory by default to \"") +
    @lib.str(s) +
    @lib.strbrk("\". Use \"") +
    @lib.str("Set Extraction Output Directory") +
    @lib.strbrk("\" or command line option \"-output-directory\" to ") +
    @lib.strbrk("set a different directory for extracted files to appear in.")
  },
)

///|
/// [output_directory_key]
let output_directory_key : Array[String] = ["Extraction", "Output", "Directory"]

///|
/// The getter of the option [Extraction Output Directory].
let tbl_output_directory : @library.Getter[String?] = @library.declare_stringopt_option_and_ref(
  stage=Interp,
  value=None,
  key=output_directory_key,
) catch {
  e =>
    abort(
      "Table: cannot declare option: " +
      @lib.string_of_ppcmds(@lib.CErrors::print(e)),
    )
}

///|
/// [output_directory ()]
pub fn output_directory() -> String raise {
  match ((tbl_output_directory.get)(), @vernac.system_output_directory.val) {
    (Some(dir), _) | (None, Some(dir)) => {
      // Ensure that the directory exists
      @vernac.system_mkdir(dir)
      dir
    }
    (None, None) => {
      let pwd = (@vernac.get_file_system().getcwd)()
      warn_using_current_directory.warn(pwd)
      // Note: in case of error in the caller of output_directory, the
      // effect of the setting will be undo
      @library.set_string_option_value(stage=Interp, output_directory_key, pwd)
      pwd
    }
  }
}

// Extraction AccessOpaque

///|
let tbl_access_opaque : @library.Getter[Bool] = my_bool_option(
  "AccessOpaque", true,
)

///|
/// [access_opaque ()]
pub fn access_opaque() -> Bool {
  (tbl_access_opaque.get)()
}

// Extraction AutoInline

///|
let tbl_auto_inline : @library.Getter[Bool] = my_bool_option(
  "AutoInline", false,
)

///|
/// [auto_inline ()]
pub fn auto_inline() -> Bool {
  (tbl_auto_inline.get)()
}

// Extraction TypeExpand

///|
let tbl_type_expand : @library.Getter[Bool] = my_bool_option("TypeExpand", true)

///|
/// [type_expand ()] (the option [Extraction TypeExpand]; [Mlutil]'s
/// [type_expand] is [mlutil_type_expand]).
pub fn type_expand() -> Bool {
  (tbl_type_expand.get)()
}

// Extraction KeepSingleton

///|
let tbl_keep_singleton : @library.Getter[Bool] = my_bool_option(
  "KeepSingleton", false,
)

///|
/// [keep_singleton ()]
pub fn keep_singleton() -> Bool {
  (tbl_keep_singleton.get)()
}

// Extraction Prefix

///|
let tbl_prefix : @library.Getter[String] = @library.declare_interpreted_string_option_and_ref(
  s => {
    if !(@clib.Unicode::is_basic_ascii(s) &&
      @clib.Unicode::ident_refutation(s) is None) {
      @lib.user_err(
        @lib.str("Extraction prefix must be a valid ASCII identifier."),
      )
    }
    tbl_capitalize_ascii(s)
  },
  x => x,
  key=["Extraction", "Prefix"],
  value="Rocq",
) catch {
  e =>
    abort(
      "Table: cannot declare option: " +
      @lib.string_of_ppcmds(@lib.CErrors::print(e)),
    )
}

///|
/// [prefix ()]
pub fn prefix() -> String {
  (tbl_prefix.get)()
}

// Extraction Optimize

///|
/// [opt_flag]
#derive(Eq, Debug)
pub(all) struct OptFlag {
  opt_kill_dum : Bool // 1
  opt_fix_fun : Bool // 2
  opt_case_iot : Bool // 4
  opt_case_idr : Bool // 8
  opt_case_idg : Bool // 16
  opt_case_cst : Bool // 32
  opt_case_fun : Bool // 64
  opt_case_app : Bool // 128
  opt_let_app : Bool // 256
  opt_lin_let : Bool // 512
  opt_lin_beta : Bool // 1024
}

///|
/// [kth_digit n k]
fn kth_digit(n : Int32, k : Int32) -> Bool {
  (n & (1 << k)) != 0
}

///|
/// [flag_of_int n]
pub fn flag_of_int(n : Int32) -> OptFlag {
  {
    opt_kill_dum: kth_digit(n, 0),
    opt_fix_fun: kth_digit(n, 1),
    opt_case_iot: kth_digit(n, 2),
    opt_case_idr: kth_digit(n, 3),
    opt_case_idg: kth_digit(n, 4),
    opt_case_cst: kth_digit(n, 5),
    opt_case_fun: kth_digit(n, 6),
    opt_case_app: kth_digit(n, 7),
    opt_let_app: kth_digit(n, 8),
    opt_lin_let: kth_digit(n, 9),
    opt_lin_beta: kth_digit(n, 10),
  }
}

///|
/// [int_flag_init]. For the moment, we allow by default everything
/// except:
/// - the type-unsafe optimization [opt_case_idg], which anyway cannot be
///   activated currently (cf [Mlutil.branch_as_fun])
/// - the linear let and beta reduction [opt_lin_let] and [opt_lin_beta]
///   (may lead to complexity blow-up, subsumed by finer reductions when
///   inlining recursors).
let int_flag_init : Int32 = 1 + 2 + 4 + 8 + 32 + 64 + 128 + 256

///|
/// [int_flag_ref]
let int_flag_ref : Ref[Int32] = Ref(int_flag_init)

///|
/// [opt_flag_ref]
let opt_flag_ref : Ref[OptFlag] = Ref(flag_of_int(int_flag_init))

///|
/// [chg_flag n]
fn chg_flag(n : Int32) -> Unit {
  int_flag_ref.val = n
  opt_flag_ref.val = flag_of_int(n)
}

///|
/// [optims ()]
pub fn optims() -> OptFlag {
  opt_flag_ref.val
}

///|
/// The first [let () = ...] of table.ml: the option [Extraction Optimize].
fn init_table_1() -> Unit {
  @library.declare_option(
    kind=@library.bool_kind,
    no_summary=true, // synchronization handled by Extraction Flag
    {
      optstage: Interp,
      optdepr: None,
      optkey: ["Extraction", "Optimize"],
      optread: () => int_flag_ref.val != 0,
      optwrite: b => chg_flag(if b { int_flag_init } else { 0 }),
    },
  ) catch {
    e =>
      abort(
        "Table: cannot declare option: " +
        @lib.string_of_ppcmds(@lib.CErrors::print(e)),
      )
  }
}

///|
/// The second [let () = ...] of table.ml: the option [Extraction Flag].
fn init_table_2() -> Unit {
  @library.declare_int_option({
    optstage: Interp,
    optdepr: None,
    optkey: ["Extraction", "Flag"],
    optread: () => Some(int_flag_ref.val),
    optwrite: x => {
      match x {
        None => chg_flag(0)
        Some(i) => chg_flag(if i > 0 { i } else { 0 })
      }
    },
  }) catch {
    e =>
      abort(
        "Table: cannot declare option: " +
        @lib.string_of_ppcmds(@lib.CErrors::print(e)),
      )
  }
}

///|
/// The getter of [Extraction Conservative Types]: this option controls
/// whether "dummy lambda" are removed when a toplevel constant is defined.
let tbl_conservative_types : @library.Getter[Bool] = @library.declare_bool_option_and_ref(
  key=["Extraction", "Conservative", "Types"],
  value=false,
) catch {
  e =>
    abort(
      "Table: cannot declare option: " +
      @lib.string_of_ppcmds(@lib.CErrors::print(e)),
    )
}

///|
/// [conservative_types ()]
pub fn conservative_types() -> Bool {
  (tbl_conservative_types.get)()
}

///|
/// The getter of [Extraction File Comment]: allows to print a comment at
/// the beginning of the output files.
let tbl_file_comment : @library.Getter[String] = @library.declare_string_option_and_ref(
  key=["Extraction", "File", "Comment"],
  value="",
) catch {
  e =>
    abort(
      "Table: cannot declare option: " +
      @lib.string_of_ppcmds(@lib.CErrors::print(e)),
    )
}

///|
/// [file_comment ()]
pub fn file_comment() -> String {
  (tbl_file_comment.get)()
}

// Extraction Lang

///|
/// [lang_ref]
let lang_ref : Ref[Lang] = @library.Summary::ref_(name="ExtrLang", Ocaml)

///|
/// [lang ()]
pub fn lang() -> Lang {
  lang_ref.val
}

///|
/// [extr_lang]
let extr_lang : (Lang) -> @library.Obj = @library.declare_object(
  @library.superglobal_object_nodischarge(
    "Extraction Lang",
    cache=l => lang_ref.val = l,
    subst=None,
  ),
)

///|
/// [extraction_language x]
pub fn extraction_language(x : Lang) -> Unit raise {
  @library.Lib::add_leaf(extr_lang(x))
}

// Extraction Inline/NoInline

///|
/// [empty_inline_table]
fn empty_inline_table() -> (
  @sorted_set.SortedSet[Global],
  @sorted_set.SortedSet[Global],
) {
  (@sorted_set.SortedSet::empty(), @sorted_set.SortedSet::empty())
}

///|
/// [inline_table]
let inline_table : Ref[
  (@sorted_set.SortedSet[Global], @sorted_set.SortedSet[Global]),
] = @library.Summary::ref_(name="ExtrInline", empty_inline_table())

///|
/// [to_inline r]
pub fn to_inline(r : Global) -> Bool {
  inline_table.val.0.contains(r)
}

// Extension for supporting foreign function call extraction.

///|
/// [empty_foreign_set]
fn empty_foreign_set() -> @sorted_set.SortedSet[Global] {
  @sorted_set.SortedSet::empty()
}

///|
/// [foreign_set]
let foreign_set : Ref[@sorted_set.SortedSet[Global]] = @library.Summary::ref_(
  name="ExtrForeign",
  empty_foreign_set(),
)

///|
/// [to_foreign r]
fn to_foreign(r : Global) -> Bool {
  foreign_set.val.contains(r)
}

// End of Extension for supporting foreign function call extraction.

// Extension for supporting callback registration extraction.

///|
/// [empty_callback_map]: a map from qualid to string opt (alias)
fn empty_callback_map() -> @sorted_map.SortedMap[Global, String] {
  @sorted_map.SortedMap::empty()
}

///|
/// [callback_map]
let callback_map : Ref[@sorted_map.SortedMap[Global, String]] = @library.Summary::ref_(
  name="ExtrCallback",
  empty_callback_map(),
)

// End of Extension for supporting callback registration extraction.

///|
/// [to_keep r]
pub fn to_keep(r : Global) -> Bool {
  inline_table.val.1.contains(r)
}

///|
/// [add_inline_entries b l]
fn add_inline_entries(b : Bool, l : @list.List[Global]) -> Unit {
  let f = (b : Bool) => {
    if b {
      (r : Global, s : @sorted_set.SortedSet[Global]) => s.insert(r)
    } else {
      (r : Global, s : @sorted_set.SortedSet[Global]) => s.remove(r)
    }
  }
  let (i, k) = inline_table.val
  let fb = f(b)
  let fnb = f(!b)
  let i = l.rev().fold(init=i, (s, r) => fb(r, s))
  let k = l.rev().fold(init=k, (s, r) => fnb(r, s))
  inline_table.val = (i, k)
}

///|
/// [add_foreign_entries l]
fn add_foreign_entries(l : @list.List[Global]) -> Unit {
  foreign_set.val = l.rev().fold(init=foreign_set.val, (s, r) => s.insert(r))
}

///|
/// [add_callback_entry alias qualid_ref]: adds the qualid_ref and alias
/// opt to the callback_map.
fn add_callback_entry(alias_ : String, qualid_ref : Global) -> Unit {
  callback_map.val = callback_map.val.insert(qualid_ref, alias_)
}

// Registration of operations for rollback.

///|
/// [subst_global s g]
fn subst_global(s : @kernel.Substitution, g : Global) -> Global {
  { glob: @library.subst_global(s, g.glob).0, inst: g.inst, }
}

///|
/// [inline_extraction]
let inline_extraction : ((Bool, @list.List[Global])) -> @library.Obj = @library.declare_object(
  @library.superglobal_object(
    "Extraction Inline",
    cache=bl => add_inline_entries(bl.0, bl.1),
    subst=Some((s, bl) => (bl.0, bl.1.map(x => subst_global(s, x)))),
    discharge=x => Some(x),
  ),
)

///|
/// [foreign_extraction]
let foreign_extraction : (@list.List[Global]) -> @library.Obj = @library.declare_object(
  @library.superglobal_object(
    "Extraction Foreign",
    cache=l => add_foreign_entries(l),
    subst=Some((s, l) => l.map(x => subst_global(s, x))),
    discharge=x => Some(x),
  ),
)

///|
/// [callback_extraction]
let callback_extraction : ((String, Global)) -> @library.Obj = @library.declare_object(
  @library.superglobal_object(
    "Extraction Callback",
    cache=ax => add_callback_entry(ax.0, ax.1),
    subst=Some((s, ax) => (ax.0, subst_global(s, ax.1))),
    discharge=x => Some(x),
  ),
)

// Grammar entries.

///|
/// [mono_global_with_alias qid]
fn mono_global_with_alias(qid : @library.Qualid) -> @list.List[Global] raise {
  let gr = @interp.global_with_alias(qid)
  let inst = @library.Global::env().universes_of_global(gr)
  InfvInst::generate(inst).map(inst => { glob: gr, inst, })
}

///|
/// [extraction_inline b l]
pub fn extraction_inline(
  b : Bool,
  l : @list.List[@library.Qualid],
) -> Unit raise {
  let refs = l.flat_map(mono_global_with_alias)
  refs.each(r => {
    match r.glob {
      ConstRef(_) => ()
      _ => error_constant(r)
    }
  })
  @library.Lib::add_leaf(inline_extraction((b, refs)))
}

// Printing part

///|
/// [print_extraction_inline ()]
pub fn print_extraction_inline() -> @lib.Pp {
  let (i, n) = inline_table.val
  let i_ = i.filter(r => r.glob is ConstRef(_))
  @lib.str("Extraction Inline:") +
  @lib.fnl() +
  i_.fold(init=@lib.mt(), (p, r) => {
    p + @lib.str("  ") + safe_pr_long_global(r) + @lib.fnl()
  }) +
  @lib.str("Extraction NoInline:") +
  @lib.fnl() +
  n.fold(init=@lib.mt(), (p, r) => {
    p + @lib.str("  ") + safe_pr_long_global(r) + @lib.fnl()
  })
}

// Reset part

///|
/// [reset_inline]
let reset_inline : (Unit) -> @library.Obj = @library.declare_object(
  @library.superglobal_object_nodischarge(
    "Reset Extraction Inline",
    cache=_ => inline_table.val = empty_inline_table(),
    subst=None,
  ),
)

///|
/// [reset_foreign]
let reset_foreign : (Unit) -> @library.Obj = @library.declare_object(
  @library.superglobal_object_nodischarge(
    "Reset Extraction Foreign",
    cache=_ => foreign_set.val = empty_foreign_set(),
    subst=None,
  ),
)

///|
/// [reset_callback]
let reset_callback : (Unit) -> @library.Obj = @library.declare_object(
  @library.superglobal_object_nodischarge(
    "Reset Extraction Callback",
    cache=_ => callback_map.val = empty_callback_map(),
    subst=None,
  ),
)

///|
/// [reset_extraction_inline ()]
pub fn reset_extraction_inline() -> Unit raise {
  @library.Lib::add_leaf(reset_inline(()))
}

///|
/// [reset_extraction_foreign ()]
pub fn reset_extraction_foreign() -> Unit raise {
  @library.Lib::add_leaf(reset_foreign(()))
}

///|
/// [reset_extraction_callback ()]
pub fn reset_extraction_callback() -> Unit raise {
  @library.Lib::add_leaf(reset_callback(()))
}

// Extraction Implicit

///|
let tbl_safe_implicit : @library.Getter[Bool] = my_bool_option(
  "SafeImplicits", true,
)

///|
/// [safe_implicit ()]
fn safe_implicit() -> Bool {
  (tbl_safe_implicit.get)()
}

///|
/// [err_or_warn_remaining_implicit k]
pub fn err_or_warn_remaining_implicit(k : KillReason) -> Unit raise {
  if safe_implicit() {
    error_remaining_implicit(k)
  } else {
    warning_remaining_implicit(k)
  }
}

///|
/// [int_or_id]
#derive(Eq, Debug)
pub(all) enum IntOrId {
  ArgInt(Int32)
  ArgId(String)
}

///|
/// [implicits_table]
let implicits_table : Ref[
  @sorted_map.SortedMap[Global, @sorted_set.SortedSet[Int32]],
] = @library.Summary::ref_(name="ExtrImplicit", @sorted_map.SortedMap::empty())

///|
/// [implicits_of_global r]
pub fn implicits_of_global(r : Global) -> @sorted_set.SortedSet[Int32] {
  match implicits_table.val.get(r) {
    Some(s) => s
    None => @sorted_set.SortedSet::empty()
  }
}

///|
/// [add_implicits r l]
fn add_implicits(r : Global, l : @list.List[IntOrId]) -> Unit raise {
  let names = argnames_of_global(r)
  let n = names.length()
  let add_arg = (s : @sorted_set.SortedSet[Int32], a : IntOrId) => {
    match a {
      ArgInt(i) =>
        if 1 <= i && i <= n {
          s.insert(i)
        } else {
          err(
            @lib.int(i) +
            @lib.str(" is not a valid argument number for ") +
            safe_pr_global(r),
          )
        }
      ArgId(id) =>
        // [List.index Name.equal (Name id) names] (1-based)
        match names.find_index(na => na == Name(id)) {
          Some(i) => s.insert(i + 1)
          None =>
            err(
              @lib.str("No argument ") +
              @lib.str(id) +
              @lib.str(" for ") +
              safe_pr_global(r),
            )
        }
    }
  }
  let ints = l.fold(init=@sorted_set.SortedSet::empty(), add_arg)
  implicits_table.val = implicits_table.val.insert(r, ints)
}

// Registration of operations for rollback.

///|
/// [implicit_extraction]
let implicit_extraction : ((Global, @list.List[IntOrId])) -> @library.Obj = @library.declare_object(
  @library.superglobal_object_nodischarge(
    "Extraction Implicit",
    cache=rl => add_implicits(rl.0, rl.1),
    subst=Some((s, rl) => (subst_global(s, rl.0), rl.1)),
  ),
)

// Grammar entries.

///|
/// [extraction_implicit r l]
pub fn extraction_implicit(
  r : @library.Qualid,
  l : @list.List[IntOrId],
) -> Unit raise {
  check_inside_section()
  let r = mono_global_with_alias(r)
  r.each(r => @library.Lib::add_leaf(implicit_extraction((r, l))))
}

///|
/// [string_of_modfile table mp]
pub fn string_of_modfile(table : Table, mp : @kernel.DirPath) -> String {
  match table.table.modfile_mps.get(mp) {
    Some(s) => s
    None => {
      let id = raw_string_of_modfile(MPfile(mp))
      let id_ = @engine.next_ident_away(id, table.table.modfile_ids)
      let s_ = id_
      table.table = {
        ..table.table,
        modfile_ids: table.table.modfile_ids.insert(id_),
        modfile_mps: table.table.modfile_mps.insert(mp, s_),
      }
      s_
    }
  }
}

///|
/// [file_of_modfile table dp]: same as [string_of_modfile], but preserves
/// the capital/uncapital 1st char ([String.mapi] replaces the first byte;
/// the first characters of both strings only differ by their ASCII case,
/// so replacing the first character is the same).
pub fn file_of_modfile(table : Table, dp : @kernel.DirPath) -> String {
  let s0 = tbl_dirpath_hd(dp)
  let s = string_of_modfile(table, dp)
  let c0 = match s0.iter().head() {
    Some(c) => c
    None => abort("file_of_modfile: index out of bounds")
  }
  let buf = StringBuilder()
  let mut first = true
  for c in s {
    buf.write_char(if first { c0 } else { c })
    first = false
  }
  buf.to_string()
}

///|
/// [add_blacklist_entries l]
fn add_blacklist_entries(l : @list.List[String]) -> Unit raise {
  blacklist_table.val = l
    .rev()
    .fold(init=blacklist_table.val, (set, s) => {
      let s = tbl_capitalize_ascii(s)
      match @clib.Unicode::ident_refutation(s) {
        // [Id.of_string]
        Some((_, msg)) => @lib.user_err(@lib.str(msg))
        None => set.insert(s)
      }
    })
}

// Registration of operations for rollback.

///|
/// [blacklist_extraction]
let blacklist_extraction : (@list.List[String]) -> @library.Obj = @library.declare_object(
  @library.superglobal_object_nodischarge(
    "Extraction Blacklist",
    cache=add_blacklist_entries,
    subst=None,
  ),
)

// Grammar entries.

///|
/// [extraction_blacklist l]
pub fn extraction_blacklist(l : @list.List[String]) -> Unit raise {
  let l = l.rev()
  @library.Lib::add_leaf(blacklist_extraction(l))
}

// Printing part

///|
/// [print_extraction_blacklist ()]
pub fn print_extraction_blacklist() -> @lib.Pp {
  @lib.prlist_with_sep(
    @lib.fnl,
    id => @lib.str(id),
    @list.List(@kernel.id_set_elements(blacklist_table.val)),
  )
}

// Reset part

///|
/// [reset_blacklist]
let reset_blacklist : (Unit) -> @library.Obj = @library.declare_object(
  @library.superglobal_object_nodischarge(
    "Reset Extraction Blacklist",
    cache=_ => blacklist_table.val = @sorted_set.SortedSet::empty(),
    subst=None,
  ),
)

///|
/// [reset_extraction_blacklist ()]
pub fn reset_extraction_blacklist() -> Unit raise {
  @library.Lib::add_leaf(reset_blacklist(()))
}

// Extract Constant/Inductive.

///|
/// [use_type_scheme_nb_args] / [type_scheme_nb_args_hook]: UGLY HACK, to
/// be defined in [extraction.ml].
let use_type_scheme_nb_args : Ref[
  ((@kernel.Env, @kernel.Constr) -> Int32 raise)?,
] = Ref(None)

///|
/// [Hook.set type_scheme_nb_args_hook f]
pub fn set_type_scheme_nb_args_hook(
  f : (@kernel.Env, @kernel.Constr) -> Int32 raise,
) -> Unit {
  match use_type_scheme_nb_args.val {
    None => use_type_scheme_nb_args.val = Some(f)
    Some(_) => abort("Hook.set: assert false (already set)")
  }
}

///|
/// [Hook.get use_type_scheme_nb_args]
fn tbl_get_type_scheme_nb_args() -> (@kernel.Env, @kernel.Constr) -> Int32 raise {
  match use_type_scheme_nb_args.val {
    Some(f) => f
    None => abort("Hook.get: assert false (type_scheme_nb_args_hook unset)")
  }
}

///|
/// [customs]
let customs : Ref[@sorted_map.SortedMap[Global, (@list.List[String], String)]] = @library.Summary::ref_(
  name="ExtrCustom",
  @sorted_map.SortedMap::empty(),
)

///|
/// [add_custom r ids s]
fn add_custom(r : Global, ids : @list.List[String], s : String) -> Unit {
  customs.val = customs.val.insert(r, (ids, s))
}

///|
/// [is_custom r]
pub fn is_custom(r : Global) -> Bool {
  customs.val.contains(r)
}

///|
/// [is_inline_custom r]
pub fn is_inline_custom(r : Global) -> Bool {
  is_custom(r) && to_inline(r)
}

///|
/// [is_foreign_custom r]
pub fn is_foreign_custom(r : Global) -> Bool {
  is_custom(r) && to_foreign(r)
}

///|
/// [find_callback r]
pub fn find_callback(r : Global) -> String raise @clib.NotFound {
  match callback_map.val.get(r) {
    Some(s) => s
    None => raise @clib.NotFound
  }
}

///|
/// [find_custom r]
pub fn find_custom(r : Global) -> String raise @clib.NotFound {
  match customs.val.get(r) {
    Some((_, s)) => s
    None => raise @clib.NotFound
  }
}

///|
/// [find_type_custom r]
pub fn find_type_custom(
  r : Global,
) -> (@list.List[String], String) raise @clib.NotFound {
  match customs.val.get(r) {
    Some(x) => x
    None => raise @clib.NotFound
  }
}

///|
/// [custom_matchs]
let custom_matchs : Ref[@sorted_map.SortedMap[Global, String]] = @library.Summary::ref_(
  name="ExtrCustomMatchs",
  @sorted_map.SortedMap::empty(),
)

///|
/// [add_custom_match r s]
fn add_custom_match(r : Global, s : String) -> Unit {
  custom_matchs.val = custom_matchs.val.insert(r, s)
}

///|
/// [indref_of_match pv] ([None] for [Not_found])
fn indref_of_match(pv : Array[MlBranch]) -> Global? {
  if pv.is_empty() {
    return None
  }
  let (_, pat, _) = pv[0]
  match pat {
    Pusual({ glob: ConstructRef(c), inst, }) =>
      Some({ glob: IndRef(c.ind), inst, })
    Pcons({ glob: ConstructRef(c), inst, }, _) =>
      Some({ glob: IndRef(c.ind), inst, })
    _ => None
  }
}

///|
/// [is_custom_match pv]
pub fn is_custom_match(pv : Array[MlBranch]) -> Bool {
  match indref_of_match(pv) {
    Some(r) => custom_matchs.val.contains(r)
    None => false
  }
}

///|
/// [find_custom_match pv]
pub fn find_custom_match(pv : Array[MlBranch]) -> String raise @clib.NotFound {
  match indref_of_match(pv) {
    Some(r) =>
      match custom_matchs.val.get(r) {
        Some(s) => s
        None => raise @clib.NotFound
      }
    None => raise @clib.NotFound
  }
}

// Printing entries

///|
/// [print_constref_extractions ref_set val_lookup_f section_str]
fn print_constref_extractions(
  ref_set : @sorted_set.SortedSet[Global],
  val_lookup_f : (Global) -> String raise @clib.NotFound,
  section_str : String,
) -> @lib.Pp raise @clib.NotFound {
  let i_ = ref_set.filter(r => r.glob is ConstRef(_))
  @lib.str(section_str) +
  @lib.fnl() +
  i_.fold(init=@lib.mt(), (p, r) => {
    p +
    @lib.str("  ") +
    safe_pr_long_global(r) +
    @lib.str(" => \"") +
    @lib.str(val_lookup_f(r)) +
    @lib.str("\"") +
    @lib.fnl()
  })
}

///|
/// [print_extraction_foreign ()]
pub fn print_extraction_foreign() -> @lib.Pp raise @clib.NotFound {
  print_constref_extractions(
    foreign_set.val,
    find_custom,
    "Extraction Foreign Constant:",
  )
}

///|
/// [print_extraction_callback ()]
pub fn print_extraction_callback() -> @lib.Pp raise @clib.NotFound {
  let keys = @sorted_set.SortedSet::from_iter(callback_map.val.keys())
  print_constref_extractions(
    keys, find_callback, "Extraction Callbacks for Constants:",
  )
}

// Registration of operations for rollback.

///|
/// [in_customs]
let in_customs : ((Global, @list.List[String], String)) -> @library.Obj = @library.declare_object(
  @library.superglobal_object_nodischarge(
    "ML extractions",
    cache=x => add_custom(x.0, x.1, x.2),
    subst=Some((s, x) => (subst_global(s, x.0), x.1, x.2)),
  ),
)

///|
/// [in_custom_matchs]
let in_custom_matchs : ((Global, String)) -> @library.Obj = @library.declare_object(
  @library.superglobal_object_nodischarge(
    "ML extractions custom matches",
    cache=x => add_custom_match(x.0, x.1),
    subst=Some((subs, x) => (subst_global(subs, x.0), x.1)),
  ),
)

// Grammar entries.

///|
/// [deprecated_callback_noalias]
let deprecated_callback_noalias : @lib.WarnMsg[String] = @lib.CWarnings::create(
  name="deprecated-extract-callback-implicit-name",
  category=@lib.Deprecation::get_generic_cat("9.4"),
  na => {
    @lib.seq([
      @lib.str("Extract Callback without an explicit alias is deprecated."),
      @lib.brk(1, 0),
      @lib.str("Make the implicit alias \""),
      @lib.str(na),
      @lib.str("\" explicit to resolve this warning."),
    ])
  },
)

///|
/// [extract_callback optstr x]
pub fn extract_callback(optstr : String?, x : @library.Qualid) -> Unit raise {
  if !(lang() is Ocaml) {
    @lib.user_err(
      @lib.str("Extract Callback is supported only for OCaml extraction."),
    )
  }
  let refs = mono_global_with_alias(x)
  match refs {
    More(qualid_ref, tail=Empty) =>
      match qualid_ref.glob {
        // Add the alias and qualid_ref to callback extraction.
        ConstRef(kn) => {
          let str = match optstr {
            Some(s) => s
            None => {
              let na = kn.label
              deprecated_callback_noalias.warn(na)
              na
            }
          }
          @library.Lib::add_leaf(callback_extraction((str, qualid_ref)))
        }
        _ => error_constant(loc?=x.loc, qualid_ref)
      }
    Empty => abort("extract_callback: assert false")
    _ =>
      @lib.user_err(
        @lib.str(
          "Extract Callback is support only for sort monomorphic constants.",
        ),
      )
  }
}

///|
/// [extract_constant_generic r ids s arity_handler (is_redef, redef_msg)
/// extr_type]
fn extract_constant_generic(
  r : @library.Qualid,
  ids : @list.List[String],
  s : String,
  arity_handler : (@kernel.Env, @kernel.Constr, Global) -> Unit raise,
  redef : ((Global) -> Bool, String),
  extr_type : (Global) -> @library.Obj,
) -> Unit raise {
  let (is_redef, redef_msg) = redef
  check_inside_section()
  let g = mono_global_with_alias(r)
  g.each(g => {
    match g.glob {
      ConstRef(kn) => {
        let env = @library.Global::env()
        // FIXME: substitute ground instance
        let (typ, _) = @kernel.type_of_global_in_context(env, ConstRef(kn))
        let typ = env.whd_all(typ)
        if env.is_arity(typ) {
          arity_handler(env, typ, g)
        }
        if is_redef(g) {
          @lib.user_err(
            @lib.str("The term ") +
            safe_pr_long_global(g) +
            @lib.str(" is already defined as ") +
            @lib.str(redef_msg) +
            @lib.str(" custom constant."),
          )
        }
        @library.Lib::add_leaf(extr_type(g))
        @library.Lib::add_leaf(in_customs((g, ids, s)))
      }
      _ => error_constant(loc?=r.loc, g)
    }
  })
}

///|
/// [extract_constant_inline inline r ids s]
pub fn extract_constant_inline(
  inline : Bool,
  r : @library.Qualid,
  ids : @list.List[String],
  s : String,
) -> Unit raise {
  let arity_handler = (env : @kernel.Env, typ : @kernel.Constr, g : Global) => {
    let nargs = tbl_get_type_scheme_nb_args()(env, typ)
    if ids.length() != nargs {
      error_axiom_scheme(loc?=r.loc, g, nargs)
    }
  }
  extract_constant_generic(
    r,
    ids,
    s,
    arity_handler,
    (is_foreign_custom, "foreign"),
    g => inline_extraction((inline, @list.List::singleton(g))),
  )
}

///|
/// [extract_constant_foreign r s]: const_name : qualid -> replacement :
/// string
pub fn extract_constant_foreign(r : @library.Qualid, s : String) -> Unit raise {
  if !(lang() is Ocaml) {
    @lib.user_err(
      @lib.str(
        "Extract Foreign Constant is supported only for OCaml extraction.",
      ),
    )
  }
  let arity_handler : (@kernel.Env, @kernel.Constr, Global) -> Unit raise = (
    _env,
    _typ,
    _g,
  ) => {
    @lib.user_err(
      @lib.str("Extract Foreign Constant is supported only for functions."),
    )
  }
  extract_constant_generic(
    r,
    @list.List([]),
    s,
    arity_handler,
    (is_inline_custom, "inline"),
    g => foreign_extraction(@list.List::singleton(g)),
  )
}

///|
/// [extract_inductive r s l optstr]
pub fn extract_inductive(
  r : @library.Qualid,
  s : String,
  l : @list.List[String],
  optstr : String?,
) -> Unit raise {
  check_inside_section()
  let g = mono_global_with_alias(r)
  g.each(g => {
    @interp.add_glob(loc?=r.loc, g.glob)
    match g.glob {
      IndRef(ip) => {
        let i = ip.idx
        let mib = @library.Global::lookup_mind(ip.mind)
        let n = mib.mind_packets[i].mind_consnames.length()
        if n != l.length() {
          error_nb_cons()
        }
        @library.Lib::add_leaf(
          inline_extraction((true, @list.List::singleton(g))),
        )
        @library.Lib::add_leaf(in_customs((g, @list.List([]), s)))
        match optstr {
          Some(s) => @library.Lib::add_leaf(in_custom_matchs((g, s)))
          None => ()
        }
        l.eachi((j, s) => {
          let g = {
            glob: ConstructRef({ ind: ip, idx: j + 1, }),
            inst: g.inst,
          }
          @library.Lib::add_leaf(
            inline_extraction((true, @list.List::singleton(g))),
          )
          @library.Lib::add_leaf(in_customs((g, @list.List([]), s)))
        })
      }
      _ => error_inductive(loc?=r.loc, g)
    }
  })
}
