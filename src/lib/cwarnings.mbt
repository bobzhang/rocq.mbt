// Port of lib/cWarnings.ml: the warning system (categories, statuses, flag
// strings such as "-foo,+bar").

///|
/// Status of a warning.
#derive(Eq, Debug)
pub(all) enum WarnStatus {
  Disabled
  Enabled
  AsError
}

///|
/// A warning. Each warning belongs to some categories, maybe including
/// "default".
pub struct Warning {
  wname : String
  wparents : Array[WarnCategory]
  pp : Pp
  default : WarnStatus
  /// also counts as a category
  hybrid : Bool
  mut current : WarnStatus
}

///|
/// Categories and warnings form a DAG with a common root [all] and warnings
/// as the leaves.
pub struct WarnCategory {
  name : String
  parents : Array[WarnCategory]
  warning : Warning?
}

///|
/// Result of a lookup by name.
pub(all) enum WarnElt[A] {
  There(A)
  NotThere
  OtherType
}

///|
/// Error raised by a warning whose status is [AsError]: optional location,
/// printed message and quickfixes.
pub(all) suberror WarnError {
  WarnError(Loc?, Pp, Array[Quickfix])
}

///|
/// Namespace for the functions of the [CWarnings] module.
pub enum CWarnings {}

///|
priv struct CWState {
  graph : Map[String, WarnCategory]
  /// categories to the warnings and categories they contain, transitively
  revgraph : Map[String, Array[WarnCategory]]
  mut flags : String
  mut all : WarnCategory?
  mut default_cat : WarnCategory?
  mut initialized : Bool
}

///|
let cw_state : CWState = {
  graph: Map([]),
  revgraph: Map([]),
  flags: "",
  all: None,
  default_cat: None,
  initialized: false,
}

///|
let core_category_names : Array[String] = [
  "automation", "bytecode-compiler", "coercions", "deprecated", "extraction", "filesystem",
  "fixpoints", "fragile", "funind", "implicits", "ltac", "ltac2", "native-compiler",
  "numbers", "parsing", "pedantic", "records", "rewrite-rules", "ssr", "syntax",
  "tactics", "user-warn", "vernacular", "internal",
]

///|
fn cw_init() -> Unit {
  if cw_state.initialized {
    return
  }
  cw_state.initialized = true
  let all = create_category_raw([], "all")
  cw_state.all = Some(all)
  cw_state.default_cat = Some(create_category_raw([all], "default"))
  // [warn_unknown_warnings] is created at module initialisation upstream
  // (before the core categories): "unknown-warning" is a known warning
  // even before an unknown one is enabled (e.g. "Set Warnings
  // \"+unknown-warning\"" does not warn)
  warn_unknown_warnings_msg.val = Some(make_warn_unknown_warnings())
  for name in core_category_names {
    ignore(CWarnings::create_category(name~))
  }
}

///|
fn category_of_warning(w : Warning) -> WarnCategory {
  { name: w.wname, parents: w.wparents, warning: Some(w), }
}

///|
fn is_category(x : WarnCategory) -> Bool {
  match x.warning {
    None => true
    Some(w) => w.hybrid
  }
}

///|
/// The root category.
pub fn CWarnings::all() -> WarnCategory {
  cw_init()
  cw_state.all.unwrap()
}

///|
/// Get a preexisting category by name.
pub fn CWarnings::get_category(name : String) -> WarnElt[WarnCategory] {
  cw_init()
  match cw_state.graph.get(name) {
    None => NotThere
    Some(v) => if is_category(v) { There(v) } else { OtherType }
  }
}

///|
/// Get a preexisting warning by name.
pub fn CWarnings::get_warning(name : String) -> WarnElt[Warning] {
  cw_init()
  match cw_state.graph.get(name) {
    None => NotThere
    Some(v) =>
      match v.warning {
        None => OtherType
        Some(w) => There(w)
      }
  }
}

///|
/// Current status of the warning.
pub fn CWarnings::warning_status(w : Warning) -> WarnStatus {
  w.current
}

///|
/// A message belonging to a warning, carrying data of type [A].
pub struct WarnMsg[A] {
  warning : Warning
  priv printer : Ref[((A) -> Pp)?]
  priv quickfixes : Ref[Array[(Loc?, A) -> Array[Quickfix]]]
}

///|
/// A message with data [A] in the given warning.
pub fn[A] CWarnings::create_msg(warning : Warning) -> WarnMsg[A] {
  { warning, printer: Ref(None), quickfixes: Ref([]), }
}

///|
/// Register the printer for a given message (replacing any previous one).
pub fn[A] WarnMsg::register_printer(self : WarnMsg[A], pp : (A) -> Pp) -> Unit {
  let w = self.warning
  self.printer.val = Some(x => pp(x) + spc() + str("[") + w.pp + str("]"))
}

///|
/// Register a quickfix generator, combined with the previous ones.
pub fn[A] WarnMsg::register_quickfix_gen(
  self : WarnMsg[A],
  qf : (Loc?, A) -> Array[Quickfix],
) -> Unit {
  let l = [qf]
  for f in self.quickfixes.val {
    l.push(f)
  }
  self.quickfixes.val = l
}

///|
/// Register a quickfix generator only called when a location is known.
pub fn[A] WarnMsg::register_quickfix(
  self : WarnMsg[A],
  qf : (Loc, A) -> Array[Quickfix],
) -> Unit {
  self.register_quickfix_gen((loc, v) => {
    match loc {
      None => []
      Some(loc) => qf(loc, v)
    }
  })
}

///|
fn[A] WarnMsg::print(self : WarnMsg[A], x : A) -> Pp {
  match self.printer.val {
    Some(pp) => pp(x)
    None => abort("CWarnings: no printer registered")
  }
}

///|
fn[A] WarnMsg::quickfix(
  self : WarnMsg[A],
  loc : Loc?,
  x : A,
) -> Array[Quickfix] {
  let res = []
  for f in self.quickfixes.val {
    for q in f(loc, x) {
      res.push(q)
    }
  }
  res
}

///|
/// Emit a message in its warning: nothing if disabled, a warning message
/// through [Feedback] if enabled, a [WarnError] if set as an error.
pub fn[A] WarnMsg::warn(
  self : WarnMsg[A],
  x : A,
  loc? : Loc,
) -> Unit raise WarnError {
  match self.warning.current {
    Disabled => ()
    AsError => raise WarnError(loc, self.print(x), self.quickfix(loc, x))
    Enabled =>
      Feedback::msg_warning(self.print(x), loc?, quickfix=self.quickfix(loc, x))
  }
}

///|
fn init_cwarnings() -> Unit {
  CErrors::register_handler(e => {
    match e {
      WarnError(_, pp, _) => Some(pp)
      _ => None
    }
  })
  Quickfix::register(e => {
    match e {
      WarnError(_, _, qf) => qf
      _ => []
    }
  })
}

// Flag handling

///|
pub fn CWarnings::get_flags() -> String {
  cw_state.flags
}

///|
fn iter_warnings(f : (Warning) -> Unit) -> Unit {
  for _, c in cw_state.graph {
    if c.warning is Some(w) {
      f(w)
    }
  }
}

///|
fn reset_default_warnings() -> Unit {
  iter_warnings(w => w.current = w.default)
}

///|
fn set_all_warnings_status(status : WarnStatus) -> Unit {
  iter_warnings(w => w.current = status)
}

///|
priv enum WarnFlagName {
  All
  Other(String)
}

///|
fn is_none_keyword(s : String) -> Bool {
  s == "none"
}

///|
fn parse_flag(s : String) -> (WarnStatus, WarnFlagName) raise UserError {
  if s.length() > 1 {
    let rest = s.unsafe_substring(start=1, end=s.length())
    let (status, name) = match s[0] {
      '+' => (AsError, rest)
      '-' => (Disabled, rest)
      _ => (Enabled, s)
    }
    match name {
      "all" => (status, All)
      "none" =>
        if status == Enabled {
          (Disabled, All)
        } else {
          user_err(
            str("Invalid warnings flag: \"none\" used with ") +
            str(s.unsafe_substring(start=0, end=1)),
          )
        }
      _ => (status, Other(name))
    }
  } else {
    user_err(str("Invalid warnings flag"))
  }
}

///|
fn string_of_flag(flag : (WarnStatus, WarnFlagName)) -> String {
  let name = match flag.1 {
    All => "all"
    Other(s) => s
  }
  match flag.0 {
    AsError => "+" + name
    Disabled => "-" + name
    Enabled => name
  }
}

///|
fn string_of_flags(flags : Array[(WarnStatus, WarnFlagName)]) -> String {
  flags.map(string_of_flag).join(",")
}

///|
fn set_status(name : WarnFlagName, status : WarnStatus) -> Unit {
  match name {
    All => set_all_warnings_status(status)
    Other(name) =>
      match cw_state.graph.get(name) {
        None => () // unknown warning or category
        Some(elt) => {
          if elt.warning is Some(w) {
            w.current = status
          }
          if is_category(elt) {
            let contents = cw_state.revgraph.get(name).unwrap_or([])
            for e in contents {
              if e.warning is Some(w) {
                w.current = status
              }
            }
          }
        }
      }
  }
}

///|
fn split_flags(s : String) -> Array[String] {
  let res = []
  let b = StringBuilder()
  for c in s {
    if c == ' ' || c == ',' {
      let w = b.to_string()
      if w != "" {
        res.push(w)
      }
      b.reset()
    } else {
      b.write_char(c)
    }
  }
  let w = b.to_string()
  if w != "" {
    res.push(w)
  }
  res
}

///|
/// Remove flags subsumed by a later "all" flag and reverse the list.
fn cut_before_all_rev(
  warnings : Array[(WarnStatus, WarnFlagName)],
) -> Array[(WarnStatus, WarnFlagName)] {
  let mut acc = []
  for w in warnings {
    match w.1 {
      All => acc = [w]
      Other(_) => acc.push(w)
    }
  }
  // acc is in original order; OCaml returns it reversed
  acc.rev_in_place()
  acc
}

///|
/// Remove flags subsumed by later occurrences of themselves or their
/// categories, and reverse the list. The input is the reversed list.
fn uniquize_flags_rev(
  flags : Array[(WarnStatus, WarnFlagName)],
) -> Array[(WarnStatus, WarnFlagName)] {
  let acc = []
  let visited : Map[String, Unit] = Map([])
  for flag in flags {
    match flag.1 {
      All => {
        acc.push(flag)
        break
      }
      Other(name) =>
        if !visited.contains(name) {
          match cw_state.revgraph.get(name) {
            Some(contents) =>
              for w in contents {
                visited[w.name] = ()
              }
            None => ()
          }
          acc.push(flag)
          visited[name] = ()
        }
    }
  }
  acc.rev_in_place()
  acc
}

///|
fn normalize_flags(
  warnings : Array[(WarnStatus, WarnFlagName)],
) -> Array[(WarnStatus, WarnFlagName)] {
  uniquize_flags_rev(cut_before_all_rev(warnings))
}

///|
fn flags_of_string(
  s : String,
) -> Array[(WarnStatus, WarnFlagName)] raise UserError {
  let res = []
  for f in split_flags(s) {
    res.push(parse_flag(f))
  }
  res
}

///|
/// Clean up a user provided warnings status string, removing subsumed
/// warnings.
pub fn CWarnings::normalize_flags_string(s : String) -> String raise UserError {
  cw_init()
  if is_none_keyword(s) {
    s
  } else {
    string_of_flags(normalize_flags(flags_of_string(s)))
  }
}

///|
fn parse_flags(s : String) -> String raise UserError {
  if is_none_keyword(s) {
    set_all_warnings_status(Disabled)
    "none"
  } else {
    let flags = normalize_flags(flags_of_string(s))
    for f in flags {
      set_status(f.1, f.0)
    }
    string_of_flags(flags)
  }
}

///|
/// Set the warning flags, e.g. "-foo,+bar,baz".
pub fn CWarnings::set_flags(s : String) -> Unit raise UserError {
  cw_init()
  reset_default_warnings()
  let s = parse_flags(s)
  cw_state.flags = s
}

///|
/// [with_warn("-xxx,+yyy", f, x)] calls [f(x)] after setting the warnings
/// as specified (keeping other previously set warnings), and restores the
/// current warnings afterwards.
pub fn[A, B] CWarnings::with_warn(
  warn : String,
  f : (A) -> B raise,
  x : A,
) -> B raise {
  let s = CWarnings::get_flags()
  CWarnings::set_flags(s + "," + warn)
  // [s] was accepted before, so restoring it cannot fail
  defer (CWarnings::set_flags(s) catch { _ => () })
  f(x)
}

///|
fn is_used_name(name : String) -> Bool {
  name == "none" || cw_state.graph.contains(name)
}

///|
fn check_fresh_name(name : String) -> Unit {
  if is_used_name(name) {
    abort("Anomaly: Already used warning name " + name + ".")
  }
}

///|
fn add_in_categories(v : WarnCategory, cats : Array[WarnCategory]) -> Unit {
  let visited : Map[String, Unit] = Map([])
  fn go(c : WarnCategory) -> Unit {
    if visited.contains(c.name) {
      return
    }
    visited[c.name] = ()
    match cw_state.revgraph.get(c.name) {
      None => abort("CWarnings.add_in_categories")
      Some(l) => l.push(v)
    }
    for p in c.parents {
      go(p)
    }
  }
  for c in cats {
    go(c)
  }
}

///|
fn check_cat_list(cats : Array[WarnCategory]) -> Unit {
  if cats.is_empty() || cats.iter().any(c => c.name == "default") {
    abort("CWarnings: invalid category list")
  }
}

///|
fn create_category_raw(
  from : Array[WarnCategory],
  name : String,
) -> WarnCategory {
  let v = { name, parents: from, warning: None, }
  cw_state.graph[name] = v
  cw_state.revgraph[name] = []
  add_in_categories(v, from)
  v
}

///|
/// Create a category. When [from] is not specified it defaults to [[all]].
pub fn CWarnings::create_category(
  from? : Array[WarnCategory],
  name~ : String,
) -> WarnCategory {
  cw_init()
  let from = match from {
    Some(f) => f
    None => [CWarnings::all()]
  }
  check_fresh_name(name)
  check_cat_list(from)
  create_category_raw(from, name)
}

///|
fn add_pp(name : String, pp : Pp) -> Pp {
  if ismt(pp) {
    str(name)
  } else {
    str(name) + str(",") + pp
  }
}

///|
fn make_cats_pp(
  visited : Map[String, Unit],
  suffix : Pp,
  cats : Array[WarnCategory],
) -> Pp {
  let mut pp = suffix
  for cat in cats {
    pp = make_cat_pp(visited, pp, cat)
  }
  pp
}

///|
fn make_cat_pp(
  visited : Map[String, Unit],
  suffix : Pp,
  cat : WarnCategory,
) -> Pp {
  let name = cat.name
  if visited.contains(name) {
    suffix
  } else {
    visited[name] = ()
    if name == "all" {
      suffix
    } else {
      let pp = make_cats_pp(visited, suffix, cat.parents)
      add_pp(name, pp)
    }
  }
}

///|
fn make_warning_pp(from : Array[WarnCategory], name : String) -> Pp {
  add_pp(name, make_cats_pp(Map([]), mt(), from))
}

///|
fn create_gen(
  from : Array[WarnCategory]?,
  default : WarnStatus,
  name : String,
  hybrid : Bool,
) -> (WarnCategory, Warning) {
  cw_init()
  let from = match from {
    Some(f) => f
    None => [CWarnings::all()]
  }
  check_fresh_name(name)
  check_cat_list(from)
  let from = if default != Disabled {
    [cw_state.default_cat.unwrap(), ..from]
  } else {
    from
  }
  let pp = make_warning_pp(from, name)
  let w = {
    wname: name,
    default,
    wparents: from,
    current: default,
    hybrid,
    pp,
  }
  let elt = category_of_warning(w)
  cw_state.graph[name] = elt
  if hybrid {
    cw_state.revgraph[name] = []
  }
  add_in_categories(elt, from)
  // Re-parse the flags: the new warning might have been set already.
  CWarnings::set_flags(cw_state.flags) catch {
    _ => ()
  }
  (elt, w)
}

///|
/// Create a warning. Default status is given by [default], not by using the
/// "default" category.
pub fn CWarnings::create_warning(
  from? : Array[WarnCategory],
  default~ : WarnStatus = Enabled,
  name~ : String,
) -> Warning {
  create_gen(from, default, name, false).1
}

///|
/// As [create_warning], but the warning can also be used as a category.
pub fn CWarnings::create_hybrid(
  from? : Array[WarnCategory],
  default~ : WarnStatus = Enabled,
  name~ : String,
) -> (WarnCategory, Warning) {
  create_gen(from, default, name, true)
}

///|
/// Create a message with a registered printer and optional quickfix.
pub fn[A] CWarnings::create_in(
  w : Warning,
  pp : (A) -> Pp,
  quickfix? : (Loc, A) -> Array[Quickfix],
) -> WarnMsg[A] {
  let msg = CWarnings::create_msg(w)
  msg.register_printer(pp)
  if quickfix is Some(qf) {
    msg.register_quickfix(qf)
  }
  msg
}

///|
/// Combined creation function: [name] must be fresh.
pub fn[A] CWarnings::create(
  name~ : String,
  category? : WarnCategory,
  default~ : WarnStatus = Enabled,
  quickfix? : (Loc, A) -> Array[Quickfix],
  pp : (A) -> Pp,
) -> WarnMsg[A] {
  let from = match category {
    None => None
    Some(c) => Some([c])
  }
  let w = create_gen(from, default, name, false).1
  CWarnings::create_in(w, pp, quickfix?)
}

///|
let warn_unknown_warnings_msg : Ref[WarnMsg[Array[String]]?] = Ref(None)

///|
/// For the command line -w: avoid using the warning system.
pub let override_unknown_warning : Ref[Bool] = Ref(false)

///|
fn make_warn_unknown_warnings() -> WarnMsg[Array[String]] {
  CWarnings::create(name="unknown-warning", (flags : Array[String]) => {
    str("Could not enable unknown ") +
    str(@clib.CString::plural(flags.length(), "warning")) +
    spc() +
    prvect_with_sep(spc, str, flags)
  })
}

///|
fn warn_unknown_warnings(flags : Array[String]) -> Unit raise WarnError {
  cw_init()
  let msg = warn_unknown_warnings_msg.val.unwrap()
  if !override_unknown_warning.val {
    msg.warn(flags)
  }
}

///|
/// Warn with "unknown-warning" if any unknown warnings are in the string
/// with non-disabled status.
pub fn CWarnings::check_unknown_warnings(flags : String) -> Unit raise {
  cw_init()
  let unknown = []
  for f in flags_of_string(flags) {
    match f {
      (Disabled, _) | (_, All) => ()
      (_, Other(name)) =>
        if !cw_state.graph.contains(name) {
          unknown.push(name)
        }
    }
  }
  if !unknown.is_empty() {
    warn_unknown_warnings(unknown)
  }
}

///|
/// Categories used in the core system.
pub enum CoreCategories {}

///|
fn core_cat(name : String) -> WarnCategory {
  match CWarnings::get_category(name) {
    There(c) => c
    _ => abort("CWarnings: missing core category " + name)
  }
}

///|
pub fn CoreCategories::automation() -> WarnCategory {
  core_cat("automation")
}

///|
pub fn CoreCategories::bytecode_compiler() -> WarnCategory {
  core_cat("bytecode-compiler")
}

///|
pub fn CoreCategories::coercions() -> WarnCategory {
  core_cat("coercions")
}

///|
pub fn CoreCategories::deprecated() -> WarnCategory {
  core_cat("deprecated")
}

///|
pub fn CoreCategories::extraction() -> WarnCategory {
  core_cat("extraction")
}

///|
pub fn CoreCategories::filesystem() -> WarnCategory {
  core_cat("filesystem")
}

///|
pub fn CoreCategories::fixpoints() -> WarnCategory {
  core_cat("fixpoints")
}

///|
pub fn CoreCategories::fragile() -> WarnCategory {
  core_cat("fragile")
}

///|
pub fn CoreCategories::funind() -> WarnCategory {
  core_cat("funind")
}

///|
pub fn CoreCategories::implicits() -> WarnCategory {
  core_cat("implicits")
}

///|
pub fn CoreCategories::ltac() -> WarnCategory {
  core_cat("ltac")
}

///|
pub fn CoreCategories::ltac2() -> WarnCategory {
  core_cat("ltac2")
}

///|
pub fn CoreCategories::native_compiler() -> WarnCategory {
  core_cat("native-compiler")
}

///|
pub fn CoreCategories::numbers() -> WarnCategory {
  core_cat("numbers")
}

///|
pub fn CoreCategories::parsing() -> WarnCategory {
  core_cat("parsing")
}

///|
pub fn CoreCategories::pedantic() -> WarnCategory {
  core_cat("pedantic")
}

///|
pub fn CoreCategories::records() -> WarnCategory {
  core_cat("records")
}

///|
pub fn CoreCategories::rewrite_rules() -> WarnCategory {
  core_cat("rewrite-rules")
}

///|
pub fn CoreCategories::ssr() -> WarnCategory {
  core_cat("ssr")
}

///|
pub fn CoreCategories::syntax() -> WarnCategory {
  core_cat("syntax")
}

///|
pub fn CoreCategories::tactics() -> WarnCategory {
  core_cat("tactics")
}

///|
pub fn CoreCategories::user_warn() -> WarnCategory {
  core_cat("user-warn")
}

///|
pub fn CoreCategories::vernacular() -> WarnCategory {
  core_cat("vernacular")
}

///|
pub fn CoreCategories::internal() -> WarnCategory {
  core_cat("internal")
}
