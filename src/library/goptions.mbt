// Port of library/goptions.ml: customization parameters at the vernacular
// level (flags, options and tables).
//
// Design notes:
// * The GADT ['a option_kind] becomes [OptionKind[A]], a record holding the
//   runtime tag ([OptionKindTag]) and the conversions between [A] and
//   [OptionValue]. The four OCaml constructors are the values [bool_kind],
//   [int_kind], [string_kind] and [string_opt_kind].
// * The existential [AnyOpt] packs the read/write functions of an option
//   through [OptionValue].
// * The rank-2 record ['a check_and_cast] becomes a function
//   [(A, OptionKindTag) -> OptionValue]: it returns the value converted to
//   the kind of the option, which the option then projects back.
// * The [MakeTable] / [MakeStringTable] / [MakeRefTable] functors are the
//   generic functions [make_table], [make_string_table] and
//   [make_ref_table]; the element sets ([ArgSet]) are immutable sorted sets.
// * [OptionMap] is keyed by [OptionName] compared lexicographically
//   (OCaml's [List.compare String.compare]); [get_tables] returns the
//   bindings as a sorted array.

///|
/// Goptions.option_name
pub type OptionName = Array[String]

///|
/// Runtime tag of an option kind.
#derive(Eq, Debug)
pub(all) enum OptionKindTag {
  BoolKind
  IntKind
  StringKind
  StringOptKind
}

///|
/// Goptions.option_value
#derive(Eq, Debug)
pub(all) enum OptionValue {
  BoolValue(Bool)
  IntValue(Int32?)
  StringValue(String)
  StringOptValue(String?)
}

///|
/// Goptions.option_kind: the kind of an option whose values have type [A].
pub struct OptionKind[A] {
  tag : OptionKindTag
  priv inj : (A) -> OptionValue
  priv prj : (OptionValue) -> A
}

///|
/// BoolKind
pub let bool_kind : OptionKind[Bool] = {
  tag: BoolKind,
  inj: b => BoolValue(b),
  prj: v => {
    match v {
      BoolValue(b) => b
      _ => abort("Goptions: ill-kinded value")
    }
  },
}

///|
/// IntKind
pub let int_kind : OptionKind[Int32?] = {
  tag: IntKind,
  inj: n => IntValue(n),
  prj: v => {
    match v {
      IntValue(n) => n
      _ => abort("Goptions: ill-kinded value")
    }
  },
}

///|
/// StringKind
pub let string_kind : OptionKind[String] = {
  tag: StringKind,
  inj: s => StringValue(s),
  prj: v => {
    match v {
      StringValue(s) => s
      _ => abort("Goptions: ill-kinded value")
    }
  },
}

///|
/// StringOptKind
pub let string_opt_kind : OptionKind[String?] = {
  tag: StringOptKind,
  inj: s => StringOptValue(s),
  prj: v => {
    match v {
      StringOptValue(s) => s
      _ => abort("Goptions: ill-kinded value")
    }
  },
}

///|
/// Goptions.option_locality
#derive(Eq, Debug)
pub(all) enum OptionLocality {
  OptDefault
  OptLocal
  OptExport
  OptGlobal
}

///|
/// Goptions.table_value
pub(all) enum TableValue {
  StringRefValue(String)
  QualidRefValue(Qualid)
}

///|
/// Goptions.option_state: summary of an option status.
#derive(Eq, Debug)
pub(all) struct OptionState {
  opt_depr : @lib.Deprecation?
  opt_value : OptionValue
}

// ---------------------------------------------------------------------------
// 0- Common things

///|
fn nickname(table : OptionName) -> String {
  table.join(" ")
}

///|
fn[A] error_no_table(key : OptionName) -> A raise @lib.UserError {
  @lib.user_err(
    @lib.str("There is no table with this name: \"" + nickname(key) + "\"."),
  )
}

///|
fn[A] error_table_value_not_supported(
  kind~ : String,
  key : OptionName,
) -> A raise @lib.UserError {
  @lib.user_err(
    @lib.str(
      "The table \"" +
      nickname(key) +
      "\" does not support " +
      kind +
      " values.",
    ),
  )
}

///|
/// Goptions.error_undeclared_key
pub fn[A] error_undeclared_key(key : OptionName) -> A raise @lib.UserError {
  @lib.user_err(
    @lib.str(
      "There is no flag, option or table with this name: \"" +
      nickname(key) +
      "\".",
    ),
  )
}

// ---------------------------------------------------------------------------
// 1- Tables

///|
/// Goptions.table_of_A
pub(all) struct TableOfA[A] {
  add : (@kernel.Env, Locality, A) -> Unit raise
  remove : (@kernel.Env, Locality, A) -> Unit raise
  mem : (@kernel.Env, A) -> Unit raise
  print : () -> Unit
}

///|
let tables : Ref[Array[(String, TableOfA[TableValue])]] = Ref([])

///|
/// Goptions.get_table. Raises [NotFound] for an unknown table.
pub fn get_table(k : OptionName) -> TableOfA[TableValue] raise NotFound {
  let nick = nickname(k)
  for entry in tables.val {
    if entry.0 == nick {
      return entry.1
    }
  }
  raise NotFound
}

///|
fn[A] map_table_value(
  f : (A) -> TableValue,
  table : TableOfA[TableValue],
) -> TableOfA[A] {
  {
    add: (env, lcl, x) => (table.add)(env, lcl, f(x)),
    remove: (env, lcl, x) => (table.remove)(env, lcl, f(x)),
    mem: (env, x) => (table.mem)(env, f(x)),
    print: table.print,
  }
}

///|
/// Goptions.get_string_table
pub fn get_string_table(k : OptionName) -> TableOfA[String] raise NotFound {
  map_table_value(s => StringRefValue(s), get_table(k))
}

///|
/// Goptions.get_ref_table
pub fn get_ref_table(k : OptionName) -> TableOfA[Qualid] raise NotFound {
  map_table_value(r => QualidRefValue(r), get_table(k))
}

///|
let opts_cat : Category = create_category("options")

///|
/// Goptions.TableArg
pub(all) struct TableArg[T] {
  encode : (@kernel.Env, TableValue) -> T raise
  subst : (@kernel.Substitution, T) -> T
  check_local : (Locality, T) -> Unit raise
  discharge : (T) -> T
  printer : (T) -> @lib.Pp
  key : OptionName
  title : String
  member_message : (T, Bool) -> @lib.Pp
}

///|
/// The result of [MakeTable]: the table contents and its update function.
pub struct Table[T] {
  priv t : Ref[@sorted_set.SortedSet[T]]
  priv add_option : (Locality, T) -> Unit raise
  priv remove_option : (Locality, T) -> Unit raise
}

///|
/// Goptions.MakeTable: declares a table (aborts if the name is taken).
/// [elements] is [A.Set.elements] (the elements in the order of the OCaml
/// set; by default the [SortedSet] order, which is the OCaml order of
/// ordered sets of kernel objects but not of [String] sets or [HMap]s).
pub fn[T : Compare] make_table(
  a : TableArg[T],
  elements? : (@sorted_set.SortedSet[T]) -> Array[T],
) -> Table[T] {
  let nick = nickname(a.key)
  for entry in tables.val {
    if entry.0 == nick {
      abort("Anomaly: Sorry, this table name (" + nick + ") is already used.")
    }
  }
  let t : Ref[@sorted_set.SortedSet[T]] = Summary::ref_(
    stage=Interp,
    name=nick,
    @sorted_set.SortedSet::empty(),
  )
  // inGo: true = GOadd, false = GOrmv
  let cache : ((Bool, T)) -> Unit raise = fp => {
    if fp.0 {
      t.val = t.val.insert(fp.1)
    } else {
      t.val = t.val.remove(fp.1)
    }
  }
  let subst = (s : @kernel.Substitution, fp : (Bool, T)) => {
    (fp.0, (a.subst)(s, fp.1))
  }
  let in_go = declare_object(
    object_with_locality(cat=opts_cat, nick, cache~, subst=Some(subst), discharge=fp => {
      (fp.0, (a.discharge)(fp.1))
    }),
  )
  let add_option = (lcl : Locality, c : T) => {
    (a.check_local)(lcl, c)
    Lib::add_leaf(in_go((lcl, (true, c))))
  }
  let remove_option = (lcl : Locality, c : T) => {
    (a.check_local)(lcl, c)
    Lib::add_leaf(in_go((lcl, (false, c))))
  }
  let print_table = () => {
    let table = t.val
    let pp = if table.is_empty() {
      @lib.str(a.title) + @lib.str(" is empty.")
    } else {
      let elts : Array[T] = match elements {
        Some(f) => f(table)
        None => table.to_array()
      }
      @lib.str(a.title) +
      @lib.str(":") +
      @lib.spc() +
      @lib.hov(0, @lib.prvect_with_sep(@lib.spc, a.printer, elts[:])) +
      @lib.str(".")
    }
    @lib.Feedback::msg_notice(pp)
  }
  let table_of_a : TableOfA[TableValue] = {
    add: (env, lcl, x) => add_option(lcl, (a.encode)(env, x)),
    remove: (env, lcl, x) => remove_option(lcl, (a.encode)(env, x)),
    mem: (env, x) => {
      let y = (a.encode)(env, x)
      let answer = t.val.contains(y)
      @lib.Feedback::msg_info((a.member_message)(y, answer))
    },
    print: print_table,
  }
  tables.val = [(nick, table_of_a), ..tables.val]
  { t, add_option, remove_option, }
}

///|
/// MakeTable(..).v: the current contents of the table.
pub fn[T] Table::v(self : Table[T]) -> @sorted_set.SortedSet[T] {
  self.t.val
}

///|
/// MakeTable(..).active
pub fn[T : Compare] Table::active(self : Table[T], x : T) -> Bool {
  self.t.val.contains(x)
}

///|
/// MakeTable(..).set: add ([b = true]) or remove an element.
pub fn[T] Table::set(
  self : Table[T],
  lcl : Locality,
  x : T,
  b : Bool,
) -> Unit raise {
  if b {
    (self.add_option)(lcl, x)
  } else {
    (self.remove_option)(lcl, x)
  }
}

///|
/// Goptions.MakeStringTable
pub fn make_string_table(
  key~ : OptionName,
  title~ : String,
  member_message~ : (String, Bool) -> @lib.Pp,
) -> Table[String] {
  make_table({
    encode: (_, v) => {
      match v {
        StringRefValue(x) => x
        QualidRefValue(_) =>
          error_table_value_not_supported(kind="reference", key)
      }
    },
    subst: (_, x) => x,
    check_local: (_, _) => (),
    discharge: x => x,
    printer: @lib.str,
    key,
    title,
    member_message,
  }, elements=@kernel.id_set_elements) // [CString.Set.elements]
}

///|
/// Goptions.RefConvertArg
pub(all) struct RefConvertArg[T] {
  encode : (@kernel.Env, Qualid) -> T raise
  subst : (@kernel.Substitution, T) -> T
  check_local : (Locality, T) -> Unit raise
  discharge : (T) -> T
  printer : (T) -> @lib.Pp
  key : OptionName
  title : String
  member_message : (T, Bool) -> @lib.Pp
}

///|
/// Goptions.MakeRefTable ([elements] is [A.Set.elements], see
/// [make_table]).
pub fn[T : Compare] make_ref_table(
  a : RefConvertArg[T],
  elements? : (@sorted_set.SortedSet[T]) -> Array[T],
) -> Table[T] {
  make_table(elements?, {
    encode: (env, v) => {
      match v {
        QualidRefValue(qid) => (a.encode)(env, qid)
        StringRefValue(_) =>
          error_table_value_not_supported(kind="string", a.key)
      }
    },
    subst: a.subst,
    check_local: a.check_local,
    discharge: a.discharge,
    printer: a.printer,
    key: a.key,
    title: a.title,
    member_message: a.member_message,
  })
}

///|
/// Goptions.iter_table: [f] is applied to the table and each value.
pub fn iter_table(
  env : @kernel.Env,
  f : (TableOfA[TableValue], @kernel.Env, TableValue) -> Unit raise,
  key : OptionName,
  lv : Array[TableValue],
) -> Unit raise {
  let table = get_table(key) catch { NotFound => error_no_table(key) }
  for v in lv {
    f(table, env, v)
  }
}

// ---------------------------------------------------------------------------
// 2- Flags

///|
/// Keys of [OptionMap], compared lexicographically.
priv struct OptKey(Array[String])

///|
impl Eq for OptKey with fn equal(a, b) {
  a.0 == b.0
}

///|
/// [OptionOrd.compare] (library/goptions.ml:258): [List.compare String.compare].
impl Compare for OptKey with fn compare(a, b) {
  let n = if a.0.length() < b.0.length() { a.0.length() } else { b.0.length() }
  for i in 0..<n {
    let c = @clib.CString::compare(a.0[i], b.0[i])
    if c != 0 {
      return c
    }
  }
  Compare::compare(a.0.length(), b.0.length())
}

///|
priv struct AnyOpt {
  kind : OptionKindTag
  depr : @lib.Deprecation?
  stage : Stage
  read : () -> OptionValue
  write : (OptionLocality, OptionValue) -> Unit raise
}

///|
let value_tab : Ref[@sorted_map.SortedMap[OptKey, AnyOpt]] = Ref(
  @sorted_map.SortedMap::empty(),
)

///|
fn get_option(key : OptionName) -> AnyOpt raise NotFound {
  match value_tab.val.get(OptKey(key)) {
    Some(o) => o
    None => raise NotFound
  }
}

///|
fn check_key(key : OptionName) -> Unit raise @lib.UserError {
  let used = value_tab.val.contains(OptKey(key)) ||
    tables.val.iter().any(e => e.0 == nickname(key))
  if used {
    @lib.user_err(
      @lib.str("Sorry, this option name (") +
      @lib.str(nickname(key)) +
      @lib.str(") is already used."),
    )
  }
}

///|
fn declare_raw(name : OptionName, v : AnyOpt) -> Unit {
  value_tab.val = value_tab.val.insert(OptKey(name), v)
}

///|
/// Goptions.option_sig
pub(all) struct OptionSig[A] {
  optstage : Stage
  optdepr : @lib.Deprecation?
  optkey : OptionName
  optread : () -> A
  optwrite : (A) -> Unit raise
}

///|
let warn_deprecated_option : @lib.DeprecationWarning[OptionName, Unit] = @lib.Deprecation::create_warning(
  object_name="Option",
  warning_name_if_no_since="deprecated-option",
  key => @lib.str(nickname(key)),
)

///|
fn[A] option_object(
  name : String,
  stage : Stage,
  act : (A) -> Unit raise,
) -> ObjectDeclaration[
  (OptionLocality, A),
  (OptionLocality, A),
  (OptionLocality, A),
] {
  let cache_option = (lv : (OptionLocality, A)) => act(lv.1)
  let load_option = (_ : Int32, lv : (OptionLocality, A)) => {
    match lv.0 {
      OptGlobal => cache_option(lv)
      OptExport => ()
      OptLocal | OptDefault => abort("Goptions: assertion failed (load)")
    }
  }
  let open_option = (lv : (OptionLocality, A)) => {
    match lv.0 {
      OptExport => cache_option(lv)
      OptGlobal => ()
      OptLocal | OptDefault => abort("Goptions: assertion failed (open)")
    }
  }
  {
    ..default_object(name),
    object_stage: stage,
    cache_function: cache_option,
    load_function: load_option,
    open_function: simple_open(cat=opts_cat, open_option),
    subst_function: (_, o) => o,
    discharge_function: o => {
      match o.0 {
        OptLocal => None
        OptExport | OptGlobal | OptDefault => Some(o)
      }
    },
    classify_function: o => {
      match o.0 {
        OptExport | OptGlobal => Substitute
        OptLocal | OptDefault => Dispose
      }
    },
  }
}

///|
fn[A] declare_option_gen(
  preprocess : (A) -> A raise,
  kind : OptionKind[A],
  osig : OptionSig[A],
  act : (A) -> Unit raise,
) -> Unit {
  let key = osig.optkey
  let options = declare_object(option_object(nickname(key), osig.optstage, act))
  let change = (l : OptionLocality, v : A) => {
    let v = preprocess(v)
    Lib::add_leaf(options((l, v)))
  }
  let depr = osig.optdepr
  let cwrite = (l : OptionLocality, v : A) => {
    match depr {
      Some(d) =>
        warn_deprecated_option.emit(key, @lib.Deprecation::with_empty_qf(d))
      None => ()
    }
    change(l, v)
  }
  let read = osig.optread
  declare_raw(key, {
    kind: kind.tag,
    stage: osig.optstage,
    depr,
    read: () => (kind.inj)(read()),
    write: (l, v) => cwrite(l, (kind.prj)(v)),
  })
}

///|
/// Goptions.declare_option. Unless [no_summary] is set, a summary entry
/// synchronizes the option through [optread]/[optwrite].
pub fn[A] declare_option(
  preprocess~ : (A) -> A raise = x => x,
  no_summary~ : Bool = false,
  kind~ : OptionKind[A],
  osig : OptionSig[A],
) -> Unit raise @lib.UserError {
  check_key(osig.optkey)
  if !no_summary {
    let default = (osig.optread)()
    let write = osig.optwrite
    Summary::declare_summary(nickname(osig.optkey), {
      stage: osig.optstage,
      freeze_function: osig.optread,
      unfreeze_function: write,
      init_function: () => write(default),
    })
  }
  declare_option_gen(preprocess, kind, osig, osig.optwrite)
}

///|
/// Goptions.declare_append_only_option: setting the option appends
/// [sep ^ value] to the current value.
pub fn declare_append_only_option(
  preprocess~ : (String) -> String raise = x => x,
  sep~ : String,
  osig : OptionSig[String],
) -> Unit raise @lib.UserError {
  check_key(osig.optkey)
  let default = (osig.optread)()
  let write = osig.optwrite
  let read = osig.optread
  Summary::declare_summary(nickname(osig.optkey), {
    stage: osig.optstage,
    freeze_function: read,
    unfreeze_function: write,
    init_function: () => write(default),
  })
  let append = (x : String) => write(read() + sep + x)
  declare_option_gen(preprocess, string_kind, osig, append)
}

///|
/// Goptions.getter
pub(all) struct Getter[A] {
  get : () -> A
}

///|
/// Goptions.declare_interpreted_option_and_ref
pub fn[A, B] declare_interpreted_option_and_ref(
  from : (A) -> B raise,
  to : (B) -> A,
  stage~ : Stage,
  depr? : @lib.Deprecation,
  key~ : OptionName,
  kind : OptionKind[A],
  value~ : B,
) -> Getter[B] raise @lib.UserError {
  let r_opt = Ref(value)
  declare_option(kind~, {
    optstage: stage,
    optdepr: depr,
    optkey: key,
    optread: () => to(r_opt.val),
    optwrite: v => r_opt.val = from(v),
  })
  { get: () => r_opt.val, }
}

///|
/// Goptions.declare_int_option_and_ref
pub fn declare_int_option_and_ref(
  stage~ : Stage = Interp,
  depr? : @lib.Deprecation,
  key~ : OptionName,
  value~ : Int32,
) -> Getter[Int32] raise @lib.UserError {
  declare_interpreted_option_and_ref(
    (v : Int32?) => v.unwrap_or(value),
    v => Some(v),
    stage~,
    depr?,
    key~,
    int_kind,
    value~,
  )
}

///|
/// Goptions.declare_intopt_option_and_ref
pub fn declare_intopt_option_and_ref(
  stage~ : Stage = Interp,
  depr? : @lib.Deprecation,
  key~ : OptionName,
  value~ : Int32?,
) -> Getter[Int32?] raise @lib.UserError {
  declare_interpreted_option_and_ref(
    (v : Int32?) => v,
    v => v,
    stage~,
    depr?,
    key~,
    int_kind,
    value~,
  )
}

///|
/// Goptions.declare_nat_option_and_ref: setting a negative value is a user
/// error.
pub fn declare_nat_option_and_ref(
  stage~ : Stage = Interp,
  depr? : @lib.Deprecation,
  key~ : OptionName,
  value~ : Int32,
) -> Getter[Int32] raise @lib.UserError {
  guard value >= 0 else {
    abort("declare_nat_option_and_ref: assertion failed")
  }
  declare_interpreted_option_and_ref(
    (v : Int32?) => {
      let v = v.unwrap_or(value)
      if v < 0 {
        @lib.user_err(@lib.str("This option expects a non-negative value."))
      }
      v
    },
    v => Some(v),
    stage~,
    depr?,
    key~,
    int_kind,
    value~,
  )
}

///|
/// Goptions.declare_bool_option_and_ref
pub fn declare_bool_option_and_ref(
  stage~ : Stage = Interp,
  depr? : @lib.Deprecation,
  key~ : OptionName,
  value~ : Bool,
) -> Getter[Bool] raise @lib.UserError {
  declare_interpreted_option_and_ref(
    (v : Bool) => v,
    v => v,
    stage~,
    depr?,
    key~,
    bool_kind,
    value~,
  )
}

///|
/// Goptions.declare_string_option_and_ref
pub fn declare_string_option_and_ref(
  stage~ : Stage = Interp,
  depr? : @lib.Deprecation,
  key~ : OptionName,
  value~ : String,
) -> Getter[String] raise @lib.UserError {
  declare_interpreted_option_and_ref(
    (v : String?) => v.unwrap_or(value),
    v => Some(v),
    stage~,
    depr?,
    key~,
    string_opt_kind,
    value~,
  )
}

///|
/// Goptions.declare_stringopt_option_and_ref
pub fn declare_stringopt_option_and_ref(
  stage~ : Stage = Interp,
  depr? : @lib.Deprecation,
  key~ : OptionName,
  value~ : String?,
) -> Getter[String?] raise @lib.UserError {
  declare_interpreted_option_and_ref(
    (v : String?) => v,
    v => v,
    stage~,
    depr?,
    key~,
    string_opt_kind,
    value~,
  )
}

///|
/// Goptions.declare_interpreted_string_option_and_ref
pub fn[A] declare_interpreted_string_option_and_ref(
  from_string : (String) -> A raise,
  to_string : (A) -> String,
  stage~ : Stage = Interp,
  depr? : @lib.Deprecation,
  key~ : OptionName,
  value~ : A,
) -> Getter[A] raise @lib.UserError {
  declare_interpreted_option_and_ref(
    (v : String?) => {
      match v {
        None => value
        Some(s) => from_string(s)
      }
    },
    v => Some(to_string(v)),
    stage~,
    depr?,
    key~,
    string_opt_kind,
    value~,
  )
}

// ---------------------------------------------------------------------------
// 3- User accessible commands

///|
let warn_unknown_option : @lib.WarnMsg[OptionName] = @lib.CWarnings::create(
  name="unknown-option",
  key => {
    @lib.strbrk("There is no flag or option with this name: \"") +
    @lib.str(nickname(key)) +
    @lib.str("\".")
  },
)

///|
/// Goptions.get_option_value: [None] if the option is unknown.
pub fn get_option_value(key : OptionName) -> (() -> OptionValue)? {
  match value_tab.val.get(OptKey(key)) {
    Some(opt) => Some(opt.read)
    None => None
  }
}

///|
fn[A] bad_type_error(
  expected~ : String,
  got~ : String,
) -> A raise @lib.UserError {
  @lib.user_err(
    @lib.strbrk("Bad type of value for this option:") +
    @lib.spc() +
    @lib.str("expected ") +
    @lib.str(expected) +
    @lib.str(", got ") +
    @lib.str(got) +
    @lib.str("."),
  )
}

///|
fn[A] error_flag() -> A raise @lib.UserError {
  @lib.user_err(@lib.str("This is a flag. It does not take a value."))
}

///|
/// Goptions.check_and_cast: converts a value to the kind of the option.
pub type CheckAndCast[A] = (A, OptionKindTag) -> OptionValue raise

///|
/// Goptions.set_option_value: sets the option only if [stage] matches the
/// option declaration or is omitted. Unknown options only warn (when the
/// stage is [Interp] or omitted).
pub fn[A] set_option_value(
  locality~ : OptionLocality = OptDefault,
  stage? : Stage,
  check_and_cast : CheckAndCast[A],
  key : OptionName,
  v : A,
) -> Unit raise {
  match value_tab.val.get(OptKey(key)) {
    None =>
      match stage {
        None | Some(Interp) => warn_unknown_option.warn(key)
        _ => ()
      }
    Some(opt) => {
      let ok = match stage {
        None => true
        Some(s) => s == opt.stage
      }
      if ok {
        (opt.write)(locality, check_and_cast(v, opt.kind))
      }
    }
  }
}

///|
fn check_int_value(
  v : Int32?,
  k : OptionKindTag,
) -> OptionValue raise @lib.UserError {
  match k {
    BoolKind => error_flag()
    IntKind => IntValue(v)
    StringKind | StringOptKind => bad_type_error(expected="string", got="int")
  }
}

///|
fn check_bool_value(
  v : Bool,
  k : OptionKindTag,
) -> OptionValue raise @lib.UserError {
  match k {
    BoolKind => BoolValue(v)
    _ => @lib.user_err(@lib.str("This is an option. A value must be provided."))
  }
}

///|
fn check_string_value(
  v : String,
  k : OptionKindTag,
) -> OptionValue raise @lib.UserError {
  match k {
    BoolKind => error_flag()
    IntKind => bad_type_error(expected="int", got="string")
    StringKind => StringValue(v)
    StringOptKind => StringOptValue(Some(v))
  }
}

///|
fn check_unset_value(
  _ : Unit,
  k : OptionKindTag,
) -> OptionValue raise @lib.UserError {
  match k {
    BoolKind => BoolValue(false)
    IntKind => IntValue(None)
    StringOptKind => StringOptValue(None)
    StringKind =>
      @lib.user_err(
        @lib.str("This option does not support the \"Unset\" command."),
      )
  }
}

///|
/// Goptions.set_int_option_value_gen
pub fn set_int_option_value_gen(
  locality~ : OptionLocality = OptDefault,
  stage? : Stage,
  key : OptionName,
  v : Int32?,
) -> Unit raise {
  set_option_value(locality~, stage?, (x, k) => check_int_value(x, k), key, v)
}

///|
/// Goptions.set_bool_option_value_gen
pub fn set_bool_option_value_gen(
  locality~ : OptionLocality = OptDefault,
  stage? : Stage,
  key : OptionName,
  v : Bool,
) -> Unit raise {
  set_option_value(locality~, stage?, (x, k) => check_bool_value(x, k), key, v)
}

///|
/// Goptions.set_string_option_value_gen
pub fn set_string_option_value_gen(
  locality~ : OptionLocality = OptDefault,
  stage? : Stage,
  key : OptionName,
  v : String,
) -> Unit raise {
  set_option_value(
    locality~,
    stage?,
    (x, k) => check_string_value(x, k),
    key,
    v,
  )
}

///|
/// Goptions.unset_option_value_gen
pub fn unset_option_value_gen(
  locality~ : OptionLocality = OptDefault,
  stage? : Stage,
  key : OptionName,
) -> Unit raise {
  set_option_value(
    locality~,
    stage?,
    (x, k) => check_unset_value(x, k),
    key,
    (),
  )
}

///|
/// Goptions.set_int_option_value
pub fn set_int_option_value(
  stage? : Stage,
  key : OptionName,
  v : Int32?,
) -> Unit raise {
  set_int_option_value_gen(stage?, key, v)
}

///|
/// Goptions.set_bool_option_value
pub fn set_bool_option_value(
  stage? : Stage,
  key : OptionName,
  v : Bool,
) -> Unit raise {
  set_bool_option_value_gen(stage?, key, v)
}

///|
/// Goptions.set_string_option_value
pub fn set_string_option_value(
  stage? : Stage,
  key : OptionName,
  v : String,
) -> Unit raise {
  set_string_option_value_gen(stage?, key, v)
}

// Printing options/tables

///|
fn msg_option_value(v : OptionValue) -> @lib.Pp {
  match v {
    BoolValue(true) => @lib.str("on")
    BoolValue(false) => @lib.str("off")
    IntValue(Some(n)) => @lib.int(n)
    IntValue(None) => @lib.str("undefined")
    StringValue(s) => @lib.quote(@lib.str(s))
    StringOptValue(None) => @lib.str("undefined")
    StringOptValue(Some(s)) => @lib.quote(@lib.str(s))
  }
}

///|
fn pr_key(key : OptionName) -> @lib.Pp {
  @lib.prvect_with_sep(@lib.spc, @lib.str, key[:])
}

///|
/// Goptions.print_option_value. Raises [NotFound] for an unknown option.
pub fn print_option_value(key : OptionName) -> Unit raise NotFound {
  let opt = get_option(key)
  match (opt.read)() {
    BoolValue(b) =>
      @lib.Feedback::msg_notice(
        pr_key(key) + @lib.str(" is ") + @lib.str(if b { "on" } else { "off" }),
      )
    s =>
      @lib.Feedback::msg_notice(
        @lib.str("Current value of ") +
        pr_key(key) +
        @lib.str(" is ") +
        msg_option_value(s),
      )
  }
}

///|
/// Goptions.get_tables: the state of every option, sorted by key.
pub fn get_tables() -> Array[(OptionName, OptionState)] {
  let res = []
  for k, opt in value_tab.val {
    res.push((k.0, { opt_depr: opt.depr, opt_value: (opt.read)(), }))
  }
  res
}

///|
/// Goptions.print_tables
pub fn print_tables() -> @lib.Pp {
  let print_option = (
    key : OptionName,
    value : OptionValue,
    depr : @lib.Deprecation?,
  ) => {
    let msg = @lib.str("  ") +
      @lib.str(nickname(key)) +
      @lib.str(": ") +
      msg_option_value(value)
    let depr = @lib.pr_opt(
      (depr : @lib.Deprecation) => {
        @lib.hov(
          2,
          @lib.str("[DEPRECATED") +
          @lib.pr_opt(since => @lib.str("since ") + @lib.str(since), depr.since) +
          @lib.pr_opt(@lib.str, depr.note) +
          @lib.str("]"),
        )
      },
      depr,
    )
    msg + depr + @lib.fnl()
  }
  let mut opts = @lib.mt()
  for k, opt in value_tab.val {
    opts = opts + print_option(k.0, (opt.read)(), opt.depr)
  }
  // List.fold_right over [tables] (most recent first) appends from the end.
  let mut tbls = @lib.mt()
  for i = tables.val.length() - 1; i >= 0; i = i - 1 {
    tbls = tbls + @lib.str("  ") + @lib.str(tables.val[i].0) + @lib.fnl()
  }
  @lib.str("Options:") +
  @lib.fnl() +
  opts +
  @lib.str("Tables:") +
  @lib.fnl() +
  tbls +
  @lib.fnl()
}

// Compat

///|
/// Goptions.declare_int_option
pub fn declare_int_option(
  preprocess~ : (Int32?) -> Int32? raise = x => x,
  osig : OptionSig[Int32?],
) -> Unit raise @lib.UserError {
  declare_option(preprocess~, kind=int_kind, osig)
}

///|
/// Goptions.declare_bool_option
pub fn declare_bool_option(
  preprocess~ : (Bool) -> Bool raise = x => x,
  osig : OptionSig[Bool],
) -> Unit raise @lib.UserError {
  declare_option(preprocess~, kind=bool_kind, osig)
}

///|
/// Goptions.declare_string_option
pub fn declare_string_option(
  preprocess~ : (String) -> String raise = x => x,
  osig : OptionSig[String],
) -> Unit raise @lib.UserError {
  declare_option(preprocess~, kind=string_kind, osig)
}

///|
/// Goptions.declare_stringopt_option
pub fn declare_stringopt_option(
  preprocess~ : (String?) -> String? raise = x => x,
  osig : OptionSig[String?],
) -> Unit raise @lib.UserError {
  declare_option(preprocess~, kind=string_opt_kind, osig)
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(opts_cat)
  @clib.keep_alive(warn_deprecated_option)
  @clib.keep_alive(warn_unknown_option)
}
