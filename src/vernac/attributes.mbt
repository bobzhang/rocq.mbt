// Port of vernac/attributes.ml (and attributes.mli): parsing of the
// attributes of commands (#[local], #[universes(polymorphic)], ...).
//
// Deviations:
// - ['a attribute] (a function [vernac_flags -> vernac_flags * 'a]) is the
//   struct [Attribute[A]] wrapping that (raising) function. The module
//   [Attributes] and its [Notations] are the namespace [Attributes::]
//   ([parse], [parse_with_extra], [parse_drop_extra], [return_], [bind]
//   (>>=), [seq] (>>), [map], [combine] (++), [unsupported_attributes],
//   [make_attribute], ...), as coqpp expects (`Attributes::parse`,
//   `Attributes::combine`, `Attributes::unsupported_attributes`).
// - The standard attributes ([Attributes.polymorphic], [locality],
//   [program], ...) are top-level values prefixed by [attr_]
//   ([attr_polymorphic], [attr_locality], ...; coqpp is run with
//   `--qualid Attributes=attr_`); the parameterised ones are functions
//   ([attr_poly(kind)], [bool_attribute(name=..)], ...).
// - ['a key_parser] is [KeyParser[A]] = [(Loc?, A?, VernacFlagValue) -> A
//   raise] (the optional [?loc] is the first, explicit, argument).
// - [Hints.hint_locality] is [@library.Locality].
// - The options "Program Mode", "Universe Polymorphism", "Polymorphic
//   Inductive Cumulativity" and "Collapse Sorts ToType" are declared at
//   initialisation (top-level [let]s); a failure to declare one aborts.

///|
/// [Attributes.vernac_flag_type]
pub(all) enum VernacFlagType {
  FlagQualid(@library.Qualid)
  FlagString(String)
}

///|
/// [Attributes.vernac_flags]
pub type VernacFlags = @list.List[VernacFlag]

///|
/// [Attributes.vernac_flag]
pub type VernacFlag = @lib.CAst[(String, VernacFlagValue)]

///|
/// [Attributes.vernac_flag_value]
pub(all) enum VernacFlagValue {
  VernacFlagEmpty
  VernacFlagLeaf(VernacFlagType)
  VernacFlagList(VernacFlags)
}

///|
fn attr_flag_type_eq(a : VernacFlagType, b : VernacFlagType) -> Bool {
  match (a, b) {
    (FlagQualid(q1), FlagQualid(q2)) =>
      @library.qualid_eq(q1, q2) && q1.loc == q2.loc
    (FlagString(s1), FlagString(s2)) => s1 == s2
    _ => false
  }
}

///|
/// Structural equality on flag values (OCaml's polymorphic [<>], used by
/// [assert_empty]).
pub fn VernacFlagValue::equal(a : VernacFlagValue, b : VernacFlagValue) -> Bool {
  match (a, b) {
    (VernacFlagEmpty, VernacFlagEmpty) => true
    (VernacFlagLeaf(x), VernacFlagLeaf(y)) => attr_flag_type_eq(x, y)
    (VernacFlagList(l1), VernacFlagList(l2)) =>
      l1.length() == l2.length() &&
      l1
      .zip(l2)
      .iter()
      .all(p => {
        let (f1, f2) = p
        f1.loc == f2.loc && f1.v.0 == f2.v.0 && f1.v.1.equal(f2.v.1)
      })
    _ => false
  }
}

///|
fn attr_pr_vernac_flag_leaf(l : VernacFlagType) -> @lib.Pp {
  match l {
    FlagString(s) => @lib.quote(@lib.str(s))
    FlagQualid(p) => @library.pr_qualid(p)
  }
}

///|
/// [pr_vernac_flag_value]
pub fn pr_vernac_flag_value(v : VernacFlagValue) -> @lib.Pp {
  match v {
    VernacFlagEmpty => @lib.mt()
    VernacFlagLeaf(l) => @lib.str("=") + attr_pr_vernac_flag_leaf(l)
    VernacFlagList(s) =>
      @lib.surround(@lib.prlist_with_sep(@lib.pr_comma, pr_vernac_flag, s))
  }
}

///|
/// [pr_vernac_flag_r]
pub fn pr_vernac_flag_r(f : (String, VernacFlagValue)) -> @lib.Pp {
  let (s, arguments) = f
  @lib.str(s) + pr_vernac_flag_value(arguments)
}

///|
/// [Attributes.pr_vernac_flag]
pub fn pr_vernac_flag(f : VernacFlag) -> @lib.Pp {
  pr_vernac_flag_r(f.v)
}

///|
let attr_warn_unsupported_attributes : @lib.WarnMsg[VernacFlags] = @lib.CWarnings::create(
  name="unsupported-attributes",
  category=@lib.CoreCategories::parsing(),
  default=AsError,
  atts => {
    let keys = atts.map(x => x.v.0).to_array()
    keys.sort_by(@clib.CString::compare)
    let uniq : Array[String] = []
    for k in keys {
      if uniq.is_empty() || uniq[uniq.length() - 1] != k {
        uniq.push(k)
      }
    }
    let conj = if uniq.length() == 1 {
      "this attribute: "
    } else {
      "these attributes: "
    }
    @lib.str("This command does not support ") +
    @lib.str(conj) +
    @lib.prlist_with_sep(() => @lib.strbrk(", "), @lib.str, @list.List(uniq)) +
    @lib.str(".")
  },
)

///|
/// [Attributes.attribute]: a parser transforming the raw flags and producing
/// a value.
pub struct Attribute[A] {
  run : (VernacFlags) -> (VernacFlags, A) raise
}

///|
/// [Attributes.key_parser]: given the location of the flag, the value
/// already parsed for this attribute (if it is set several times) and the
/// value of the flag.
pub type KeyParser[A] = (@lib.Loc?, A?, VernacFlagValue) -> A raise

///|
/// Namespace of the functions of [Attributes] and [Attributes.Notations].
pub enum Attributes {}

///|
/// [Attributes.unsupported_attributes]
pub fn Attributes::unsupported_attributes(atts : VernacFlags) -> Unit raise {
  match atts {
    Empty => ()
    _ => {
      let loc = atts.fold(init=None, (loc, att) => {
        @lib.Loc::merge_opt(loc, att.loc)
      })
      attr_warn_unsupported_attributes.warn(atts, loc?)
    }
  }
}

///|
/// [Attributes.parse_with_extra]
pub fn[A] Attributes::parse_with_extra(
  p : Attribute[A],
  atts : VernacFlags,
) -> (VernacFlags, A) raise {
  (p.run)(atts)
}

///|
/// [Attributes.parse_drop_extra]
pub fn[A] Attributes::parse_drop_extra(
  att : Attribute[A],
  atts : VernacFlags,
) -> A raise {
  Attributes::parse_with_extra(att, atts).1
}

///|
/// [Attributes.parse]
pub fn[A] Attributes::parse(p : Attribute[A], atts : VernacFlags) -> A raise {
  let (extra, v) = Attributes::parse_with_extra(p, atts)
  Attributes::unsupported_attributes(extra)
  v
}

///|
/// [Attributes.make_attribute]
pub fn[A] Attributes::make_attribute(
  x : (VernacFlags) -> (VernacFlags, A) raise,
) -> Attribute[A] {
  { run: x, }
}

///|
/// [Notations.return]
pub fn[A] Attributes::return_(x : A) -> Attribute[A] {
  { run: atts => (atts, x), }
}

///|
/// [Notations.(>>=)]
pub fn[A, B] Attributes::bind(
  att : Attribute[A],
  f : (A) -> Attribute[B] raise,
) -> Attribute[B] {
  {
    run: atts => {
      let (atts, v) = (att.run)(atts)
      (f(v).run)(atts)
    },
  }
}

///|
/// [Notations.(>>)]
pub fn[B] Attributes::seq(
  p1 : Attribute[Unit],
  p2 : Attribute[B],
) -> Attribute[B] {
  {
    run: atts => {
      let (atts, _) = (p1.run)(atts)
      (p2.run)(atts)
    },
  }
}

///|
/// [Notations.map]
pub fn[A, B] Attributes::map(
  f : (A) -> B raise,
  att : Attribute[A],
) -> Attribute[B] {
  {
    run: atts => {
      let (atts, v) = (att.run)(atts)
      (atts, f(v))
    },
  }
}

///|
/// [Notations.(++)]: combine two attributes.
pub fn[A, B] Attributes::combine(
  p1 : Attribute[A],
  p2 : Attribute[B],
) -> Attribute[(A, B)] {
  {
    run: atts => {
      let (atts, v1) = (p1.run)(atts)
      let (atts, v2) = (p2.run)(atts)
      (atts, (v1, v2))
    },
  }
}

///|
/// [Attributes.assert_empty]
pub fn assert_empty(
  loc? : @lib.Loc,
  k : String,
  v : VernacFlagValue,
) -> Unit raise {
  if !v.equal(VernacFlagEmpty) {
    @lib.user_err(
      loc?,
      @lib.str("Attribute ") +
      @lib.str(k) +
      @lib.str(" does not accept arguments"),
    )
  }
}

///|
fn[T] attr_error_twice(loc : @lib.Loc?, name~ : String) -> T raise {
  @lib.user_err(
    loc?,
    @lib.str("Attribute for ") + @lib.str(name) + @lib.str(" specified twice."),
  )
}

///|
/// [Attributes.assert_once]
pub fn[A] assert_once(loc? : @lib.Loc, name~ : String, prev : A?) -> Unit raise {
  if prev is Some(_) {
    attr_error_twice(loc, name~)
  }
}

///|
/// [Attributes.attribute_of_list]
pub fn[A] attribute_of_list(l : Array[(String, KeyParser[A])]) -> Attribute[A?] {
  {
    run: atts => {
      let extra = []
      let mut v : A? = None
      for att in atts {
        let (key, attv) = att.v
        match l.search_by(p => p.0 == key) {
          None => extra.push(att)
          Some(i) => {
            let parser = l[i].1
            v = Some(parser(att.loc, v, attv))
          }
        }
      }
      (@list.List(extra), v)
    },
  }
}

///|
/// [Attributes.single_key_parser]
pub fn[A] single_key_parser(
  name~ : String,
  key~ : String,
  v : A,
) -> KeyParser[A] {
  (loc, prev, args) => {
    assert_empty(loc?, key, args)
    assert_once(loc?, name~, prev)
    v
  }
}

///|
fn attr_pr_possible_values(values : Array[String]) -> @lib.Pp {
  @lib.str("{") +
  @lib.prlist_with_sep(@lib.pr_comma, @lib.str, @list.List(values)) +
  @lib.str("}")
}

///|
/// [Attributes.key_value_attribute ~key ?empty ~values]: parses [key=value]
/// with [value] in [values]; [empty] is the value of [qualif(key)].
pub fn[A] key_value_attribute(
  key~ : String,
  empty? : A,
  values~ : Array[(String, A)],
) -> Attribute[A?] {
  let parser : KeyParser[A] = (loc, prev, v) => {
    if prev is Some(_) {
      @lib.user_err(
        loc?,
        @lib.str("key '") + @lib.str(key) + @lib.str("' has been already set."),
      )
    }
    match v {
      VernacFlagLeaf(FlagQualid(q)) if @library.qualid_is_ident(q) => {
        let b = @library.qualid_basename(q)
        match values.search_by(p => p.0 == b) {
          None =>
            @lib.user_err(
              loc?,
              @lib.str("Invalid value '") +
              @lib.str(b) +
              @lib.str("' for key ") +
              @lib.str(key) +
              @lib.fnl() +
              @lib.str("use one of ") +
              attr_pr_possible_values(values.map(p => p.0)),
            )
          Some(i) => values[i].1
        }
      }
      VernacFlagEmpty if empty is Some(e) => e
      err =>
        @lib.user_err(
          loc?,
          @lib.str("Invalid syntax ") +
          pr_vernac_flag_r((key, err)) +
          @lib.str(", try ") +
          @lib.str(key) +
          @lib.str("=") +
          attr_pr_possible_values(values.map(p => p.0)) +
          @lib.str(" instead."),
        )
    }
  }
  attribute_of_list([(key, parser)])
}

///|
/// [Attributes.bool_attribute ~name]: [name={yes,no}], set at most once.
pub fn bool_attribute(name~ : String) -> Attribute[Bool?] {
  key_value_attribute(key=name, empty=true, values=[
    ("yes", true),
    ("no", false),
  ])
}

///|
fn attr_qualid_is_this_ident(fp : @library.Qualid, id : String) -> Bool {
  @library.qualid_is_ident(fp) && @library.qualid_basename(fp) == id
}

///|
fn attr_get_bool_value(
  loc : @lib.Loc?,
  key~ : String,
  default~ : Bool,
  v : VernacFlagValue,
) -> Bool raise {
  match v {
    VernacFlagEmpty => default
    VernacFlagLeaf(FlagQualid(q)) if attr_qualid_is_this_ident(q, "yes") => true
    VernacFlagLeaf(FlagQualid(q)) if attr_qualid_is_this_ident(q, "no") => false
    _ =>
      @lib.user_err(
        loc?,
        @lib.str("Attribute ") +
        @lib.str(key) +
        @lib.str(" only accepts boolean values."),
      )
  }
}

///|
/// [enable_attribute ~key ~default]: a two-valued boolean attribute.
fn attr_enable_attribute(
  key~ : String,
  default~ : () -> Bool,
) -> Attribute[Bool] {
  {
    run: atts => {
      let this = atts.filter(a => a.v.0 == key)
      let extra = atts.filter(a => a.v.0 != key)
      let v = match this {
        Empty => default()
        More({ v: (_, value), loc, }, tail=Empty) =>
          attr_get_bool_value(loc, key~, default=true, value)
        More(_, tail=More({ loc, .. }, ..)) =>
          // We report the location of the 2nd item
          attr_error_twice(loc, name=key)
      }
      (extra, v)
    },
  }
}

///|
/// [Attributes.qualify_attribute qual att]: treats [#[qual(atts)]] like [att]
/// treats [atts].
pub fn[A] qualify_attribute(
  qual : String,
  parser : Attribute[A],
) -> Attribute[A] {
  {
    run: atts => {
      let extra = []
      let qualified : Array[VernacFlags] = []
      for att in atts {
        let (key, attv) = att.v
        if key == qual {
          match attv {
            VernacFlagEmpty | VernacFlagLeaf(_) =>
              @lib.user_err(
                loc?=att.loc,
                @lib.str("Malformed attribute ") +
                @lib.str(qual) +
                @lib.str(": attribute list expected."),
              )
            VernacFlagList(l) => qualified.push(l)
          }
        } else {
          extra.push(att)
        }
      }
      let qualified = @list.List(qualified).flatten()
      let (rem, v) = (parser.run)(qualified)
      let rem = rem.map(r => {
        @lib.CAst::make((qual, VernacFlagList(@list.singleton(r))), loc?=r.loc)
      })
      // List.rev_append (List.rev_map f rem) (List.rev extra)
      (rem.concat(@list.List(extra)), v)
    },
  }
}

///|
/// [Attributes.program_mode_option_name]
pub let program_mode_option_name : Array[String] = ["Program", "Mode"]

///|
let attr_program_mode : Ref[Bool] = {
  let r = Ref(false)
  // The option is read by the default of the [program] attribute, which may
  // be parsed at synterp time, so it must be a synterp option.
  @library.declare_bool_option({
    optstage: Synterp,
    optdepr: None,
    optkey: program_mode_option_name,
    optread: () => r.val,
    optwrite: b => r.val = b,
  }) catch {
    e => abort("Attributes: " + @lib.string_of_ppcmds(@lib.CErrors::print(e)))
  }
  r
}

///|
/// [Attributes.program]
pub let attr_program : Attribute[Bool] = attr_enable_attribute(key="program", default=() => {
  attr_program_mode.val
})

///|
let attr_option_locality_parser : Attribute[@library.OptionLocality?] = {
  let name = "Locality"
  attribute_of_list([
    ("local", single_key_parser(name~, key="local", @library.OptLocal)),
    ("global", single_key_parser(name~, key="global", @library.OptGlobal)),
    ("export", single_key_parser(name~, key="export", @library.OptExport)),
  ])
}

///|
/// [Attributes.option_locality]
pub let attr_option_locality : Attribute[@library.OptionLocality] = Attributes::bind(
  attr_option_locality_parser,
  l => {
    match l {
      None => Attributes::return_(@library.OptDefault)
      Some(l) => Attributes::return_(l)
    }
  },
)

///|
/// [Attributes.explicit_hint_locality]
pub let attr_explicit_hint_locality : Attribute[@library.Locality?] = {
  let name = "Locality"
  attribute_of_list([
    ("local", single_key_parser(name~, key="local", @library.Locality::Local)),
    (
      "global",
      single_key_parser(name~, key="global", @library.Locality::SuperGlobal),
    ),
    (
      "export",
      single_key_parser(name~, key="export", @library.Locality::Export),
    ),
  ])
}

///|
fn attr_default_hint_locality() -> @library.Locality {
  if @library.Lib::sections_are_opened() {
    Local
  } else {
    Export
  }
}

///|
/// [Attributes.hint_locality]: default [Local] in sections, [Export]
/// otherwise.
pub let attr_hint_locality : Attribute[@library.Locality] = Attributes::bind(
  attr_explicit_hint_locality,
  v => {
    match v {
      Some(v) => Attributes::return_(v)
      None => Attributes::return_(attr_default_hint_locality())
    }
  },
)

///|
/// [Attributes.hint_locality_no_sections]
pub let attr_hint_locality_no_sections : Attribute[@library.Locality] = Attributes::bind(
  attr_explicit_hint_locality,
  v => {
    match v {
      Some(v) => {
        if !(v is Local) && @library.Lib::sections_are_opened() {
          @lib.user_err(
            @lib.str("This command does not support this locality in sections."),
          )
        }
        Attributes::return_(v)
      }
      None => Attributes::return_(attr_default_hint_locality())
    }
  },
)

///|
/// [Attributes.hint_locality_default_superglobal]
pub let attr_hint_locality_default_superglobal : Attribute[@library.Locality] = Attributes::bind(
  attr_explicit_hint_locality,
  v => {
    match v {
      Some(v) => Attributes::return_(v)
      None => Attributes::return_(@library.Locality::SuperGlobal)
    }
  },
)

///|
/// [Attributes.locality]: [Some true] when local, [Some false] when global.
pub let attr_locality : Attribute[Bool?] = {
  let name = "Locality"
  attribute_of_list([
    ("local", single_key_parser(name~, key="local", true)),
    ("global", single_key_parser(name~, key="global", false)),
  ])
}

///|
let attr_ukey : String = "universes"

///|
/// [Attributes.universe_polymorphism_option_name]
pub let universe_polymorphism_option_name : Array[String] = [
  "Universe", "Polymorphism",
]

///|
let attr_universe_polymorphism : Ref[Bool] = {
  let b = Ref(false)
  @library.declare_bool_option({
    optstage: Synterp,
    optdepr: None,
    optkey: universe_polymorphism_option_name,
    optread: () => b.val,
    optwrite: v => b.val = v,
  }) catch {
    e => abort("Attributes: " + @lib.string_of_ppcmds(@lib.CErrors::print(e)))
  }
  b
}

///|
/// [Attributes.is_universe_polymorphism]
pub fn is_universe_polymorphism() -> Bool {
  attr_universe_polymorphism.val
}

///|
/// [Attributes.polymorphic]
pub let attr_polymorphic : Attribute[Bool] = Attributes::bind(
  qualify_attribute(attr_ukey, bool_attribute(name="polymorphic")),
  b => {
    match b {
      Some(b) => Attributes::return_(b)
      None => Attributes::return_(is_universe_polymorphism())
    }
  },
)

///|
let attr_polymorphic_inductive_cumulativity : @library.Getter[Bool] = @library.declare_bool_option_and_ref(
  key=["Polymorphic", "Inductive", "Cumulativity"],
  value=false,
) catch {
  e => abort("Attributes: " + @lib.string_of_ppcmds(@lib.CErrors::print(e)))
}

///|
/// [is_polymorphic_inductive_cumulativity]
pub fn is_polymorphic_inductive_cumulativity() -> Bool {
  (attr_polymorphic_inductive_cumulativity.get)()
}

///|
let attr_collapse_sort_variables_opt : @library.Getter[Bool] = @library.declare_bool_option_and_ref(
  key=["Collapse", "Sorts", "ToType"],
  value=true,
) catch {
  e => abort("Attributes: " + @lib.string_of_ppcmds(@lib.CErrors::print(e)))
}

///|
/// [should_collapse_sort_variables]
pub fn should_collapse_sort_variables() -> Bool {
  (attr_collapse_sort_variables_opt.get)()
}

///|
/// [Attributes.collapse_sort_variables]
pub let attr_collapse_sort_variables : Attribute[Bool?] = qualify_attribute(
  attr_ukey,
  bool_attribute(name="collapse_sort_variables"),
)

///|
fn attr_cumulative(kind : @engine.ConstructionKind) -> Attribute[Bool?] {
  match kind {
    Inductive => qualify_attribute(attr_ukey, bool_attribute(name="cumulative"))
    // Not yet supported
    Assumption | Definition => Attributes::return_(None)
  }
}

///|
fn attr_poly_gen(
  default~ : () -> Bool,
  kind : @engine.ConstructionKind,
) -> Attribute[@engine.PolyFlags] {
  Attributes::bind(
    Attributes::combine(
      Attributes::combine(
        qualify_attribute(attr_ukey, bool_attribute(name="polymorphic")),
        attr_cumulative(kind),
      ),
      attr_collapse_sort_variables,
    ),
    p => {
      let ((univ_poly, cumulative), collapse_sort_variables) = p
      let univ_poly = match univ_poly {
        Some(b) => b
        None => default()
      }
      let cumulative = match cumulative {
        None =>
          if univ_poly {
            is_polymorphic_inductive_cumulativity()
          } else {
            false
          }
        Some(b) =>
          if b && !univ_poly {
            @lib.user_err(
              @lib.str(
                "Cannot set polymorphic inductive cumulativity status when not in universe polymorphism mode.",
              ),
            )
          } else {
            b
          }
      }
      let collapse_sort_variables = match collapse_sort_variables {
        None => if univ_poly { should_collapse_sort_variables() } else { true }
        Some(b) =>
          if !b && !univ_poly {
            @lib.user_err(
              @lib.str(
                "Sort metavariables must be collapsed to Type in universe monomorphic constructions.",
              ),
            )
          } else {
            b
          }
      }
      Attributes::return_(
        @engine.PolyFlags::make(
          univ_poly~,
          cumulative~,
          collapse_sort_variables~,
        ),
      )
    },
  )
}

///|
/// [Attributes.poly kind]: attributes supported by monomorphic or
/// polymorphic constructions depending on their kind.
pub fn attr_poly(
  kind : @engine.ConstructionKind,
) -> Attribute[@engine.PolyFlags] {
  attr_poly_gen(default=is_universe_polymorphism, kind)
}

///|
/// [Attributes.poly_def]
pub let attr_poly_def : Attribute[@engine.PolyFlags] = attr_poly(Definition)

///|
/// [Attributes.get_current_poly]
pub fn get_current_poly() -> @engine.PolyFlags raise @lib.UserError {
  @engine.PolyFlags::make(
    univ_poly=is_universe_polymorphism(),
    collapse_sort_variables=should_collapse_sort_variables(),
    cumulative=is_polymorphic_inductive_cumulativity(),
  )
}

///|
/// [Attributes.template]
pub let attr_template : Attribute[Bool?] = qualify_attribute(
  attr_ukey,
  bool_attribute(name="template"),
)

///|
/// [Attributes.template_poly]
pub let attr_template_poly : Attribute[(Bool?, @engine.PolyFlags)] = Attributes::bind(
  attr_template,
  template => {
    let default = () => {
      match template {
        Some(true) => false
        Some(false) | None => is_universe_polymorphism()
      }
    }
    Attributes::bind(attr_poly_gen(default~, Inductive), poly => {
      Attributes::return_((template, poly))
    })
  },
)

///|
/// [Attributes.unfold_fix]
pub let attr_unfold_fix : Attribute[Bool] = attr_enable_attribute(
  key="unfold_fix",
  default=() => false,
)

///|
/// [Attributes.only_locality]
pub fn only_locality(atts : VernacFlags) -> Bool? raise {
  Attributes::parse(attr_locality, atts)
}

///|
/// [Attributes.only_polymorphism]
pub fn only_polymorphism(atts : VernacFlags) -> Bool raise {
  Attributes::parse(attr_polymorphic, atts)
}

///|
/// [Attributes.vernac_polymorphic_flag]
pub fn vernac_polymorphic_flag(loc : @lib.Loc?) -> VernacFlag {
  @lib.CAst::make(
    loc?,
    (
      attr_ukey,
      VernacFlagList(
        @list.singleton(@lib.CAst::make(loc?, ("polymorphic", VernacFlagEmpty))),
      ),
    ),
  )
}

///|
/// [Attributes.vernac_monomorphic_flag]
pub fn vernac_monomorphic_flag(loc : @lib.Loc?) -> VernacFlag {
  let no = @library.qualid_of_string("no") catch {
    _ => abort("vernac_monomorphic_flag")
  }
  @lib.CAst::make(
    loc?,
    (
      attr_ukey,
      VernacFlagList(
        @list.singleton(
          @lib.CAst::make(loc?, ("polymorphic", VernacFlagLeaf(FlagQualid(no)))),
        ),
      ),
    ),
  )
}

///|
/// [Attributes.reversible]
pub let attr_reversible : Attribute[Bool?] = bool_attribute(name="reversible")

///|
/// [Attributes.canonical_field]
pub let attr_canonical_field : Attribute[Bool] = attr_enable_attribute(
  key="canonical",
  default=() => true,
)

///|
/// [Attributes.canonical_instance]
pub let attr_canonical_instance : Attribute[Bool] = attr_enable_attribute(
  key="canonical",
  default=() => false,
)

///|
/// [Attributes.payload_parser ?cat ~name]: parses [#[name="payload"]]; if set
/// several times, the payloads are concatenated with [cat] (an error without
/// [cat]).
pub fn payload_parser(
  cat? : (String, String) -> String,
  name~ : String,
) -> KeyParser[String] {
  (loc, orig, args) => {
    match args {
      VernacFlagLeaf(FlagString(str)) =>
        match (orig, cat) {
          (None, _) => str
          (Some(orig), Some(cat)) => cat(orig, str)
          (Some(_), None) => attr_error_twice(loc, name~)
        }
      _ =>
        @lib.user_err(
          loc?,
          @lib.str("Ill formed \"") +
          @lib.str(name) +
          @lib.str("\" attribute (string expected)"),
        )
    }
  }
}

///|
fn attr_qualid_parser(name~ : String) -> KeyParser[@library.Qualid] {
  (loc, orig, args) => {
    match args {
      VernacFlagLeaf(FlagQualid(str)) =>
        match orig {
          None => str
          Some(_) => attr_error_twice(loc, name~)
        }
      _ =>
        @lib.user_err(
          loc?,
          @lib.str("Ill formed \"") +
          @lib.str(name) +
          @lib.str("\" attribute (qualid expected)"),
        )
    }
  }
}

///|
/// [Attributes.payload_attribute ?cat ~name]
pub fn payload_attribute(
  cat? : (String, String) -> String,
  name~ : String,
) -> Attribute[String?] {
  attribute_of_list([(name, payload_parser(cat?, name~))])
}

///|
/// [Attributes.using]
pub let attr_using : Attribute[String?] = payload_attribute(name="using")

///|
fn[D] attr_deprecation_parser(
  parse_use : (@lib.Deprecation, @library.Qualid?) -> D raise,
) -> KeyParser[D] {
  (loc, orig, args) => {
    assert_once(loc?, name="deprecation", orig)
    match args {
      VernacFlagList(l) => {
        let use_att = attribute_of_list([
          ("use", attr_qualid_parser(name="use")),
        ])
        let ((note, since), use_) = Attributes::parse(
          Attributes::combine(
            Attributes::combine(
              payload_attribute(name="note"),
              payload_attribute(name="since"),
            ),
            use_att,
          ),
          l,
        )
        let depr = @lib.Deprecation::make(since?, note?)
        parse_use(depr, use_)
      }
      _ =>
        @lib.user_err(
          loc?,
          @lib.str("Ill formed “deprecated” attribute:") +
          @lib.spc() +
          @lib.str(
            "expected “deprecated(since = \"since\", note = \"note\")“.",
          ),
        )
    }
  }
}

///|
fn attr_no_use_allowed(
  depr : @lib.Deprecation,
  use_ : @library.Qualid?,
) -> @lib.Deprecation raise {
  match use_ {
    None => depr
    Some(_) => @lib.user_err(@lib.str("Attribute use not allowed"))
  }
}

///|
fn attr_extended_globref_allowed(
  depr : @lib.Deprecation,
  use_ : @library.Qualid?,
) -> @lib.DeprecationWithQf[@library.ExtendedGlobalReference] raise {
  match use_ {
    None => depr.make_with_qf()
    Some(p) => {
      let use_instead = @library.Nametab::locate_extended(p) catch {
        @library.NotFound =>
          @lib.user_err(
            loc?=p.loc,
            @library.pr_qualid(p) + @lib.str(" not found."),
          )
        e => raise e
      }
      depr.make_with_qf(use_instead~)
    }
  }
}

///|
/// [Attributes.deprecation]
pub let attr_deprecation : Attribute[@lib.Deprecation?] = attribute_of_list([
  ("deprecated", attr_deprecation_parser(attr_no_use_allowed)),
])

///|
/// [Attributes.deprecation_with_use_globref_instead]
pub let attr_deprecation_with_use_globref_instead : Attribute[
  @lib.DeprecationWithQf[@library.ExtendedGlobalReference]?,
] = attribute_of_list([
  ("deprecated", attr_deprecation_parser(attr_extended_globref_allowed)),
])

///|
fn attr_user_warn_parser(
  loc : @lib.Loc?,
  orig : @list.List[@lib.UserWarnMsg]?,
  args : VernacFlagValue,
) -> @list.List[@lib.UserWarnMsg] raise {
  let orig = orig.unwrap_or(@list.List([]))
  match args {
    VernacFlagList(l) => {
      let (note, cats) = Attributes::parse(
        Attributes::combine(
          payload_attribute(name="note"),
          payload_attribute(name="cats"),
        ),
        l,
      )
      let note = match note {
        Some(x) => x
        None =>
          @lib.user_err(
            @lib.str("Ill formed “warn” attribute (\"note\" is required)."),
          )
      }
      orig.prepend(@lib.UserWarnMsg::make(note~, cats?))
    }
    _ =>
      @lib.user_err(
        loc?,
        @lib.str(
          "Ill formed “warn” attribute (expected \"note\" and optionally \"cats\" sub-attributes).",
        ),
      )
  }
}

///|
/// [Attributes.user_warn_warn]
pub let attr_user_warn_warn : Attribute[@list.List[@lib.UserWarnMsg]] = Attributes::bind(
  attribute_of_list([("warn", attr_user_warn_parser)]),
  l => {
    match l {
      None => Attributes::return_(@list.List([]))
      Some(l) => Attributes::return_(l.rev())
    }
  },
)

///|
/// [Attributes.user_warns]
pub let attr_user_warns : Attribute[@lib.UserWarn?] = Attributes::bind(
  Attributes::combine(attr_deprecation, attr_user_warn_warn),
  p => {
    match p {
      (None, Empty) => Attributes::return_(None)
      (depr, warn) =>
        Attributes::return_(Some({ depr, warn: warn.to_array(), }))
    }
  },
)

///|
/// [Attributes.user_warns_with_use_globref_instead]
pub let attr_user_warns_with_use_globref_instead : Attribute[
  @lib.UserWarnWithQf[@library.ExtendedGlobalReference]?,
] = Attributes::bind(
  Attributes::combine(
    attr_deprecation_with_use_globref_instead, attr_user_warn_warn,
  ),
  p => {
    match p {
      (None, Empty) => Attributes::return_(None)
      (depr_qf, warn_qf) =>
        Attributes::return_(Some({ depr_qf, warn_qf: warn_qf.to_array(), }))
    }
  },
)

///|
fn attr_process_typing_att(
  loc : @lib.Loc?,
  typing_flags~ : @kernel.TypingFlags,
  att : String,
  disable : Bool,
) -> @kernel.TypingFlags raise {
  let enable = !disable
  match att {
    "universes" => { ..typing_flags, check_universes: enable, }
    "guard" => { ..typing_flags, check_guarded: enable, }
    "positivity" => { ..typing_flags, check_positive: enable, }
    att =>
      @lib.user_err(
        loc?,
        @lib.str("Unknown “typing” attribute: ") + @lib.str(att),
      )
  }
}

///|
fn attr_process_typing_disable(
  loc : @lib.Loc?,
  key~ : String,
  v : VernacFlagValue,
) -> Bool raise {
  match v {
    VernacFlagEmpty => true
    VernacFlagLeaf(FlagQualid(q)) if attr_qualid_is_this_ident(q, "yes") => true
    VernacFlagLeaf(FlagQualid(q)) if attr_qualid_is_this_ident(q, "no") => false
    _ =>
      @lib.user_err(
        loc?,
        @lib.str("Ill-formed attribute value, must be ") +
        @lib.str(key) +
        @lib.str("={yes, no}"),
      )
  }
}

///|
fn attr_typing_flags_parser(
  loc : @lib.Loc?,
  _orig : @kernel.TypingFlags?,
  args : VernacFlagValue,
) -> @kernel.TypingFlags raise {
  match args {
    VernacFlagList(atts) => {
      let mut typing_flags = @library.Global::typing_flags()
      for a in atts {
        let (typing_att, disable) = a.v
        let disable = attr_process_typing_disable(
          a.loc,
          key=typing_att,
          disable,
        )
        typing_flags = attr_process_typing_att(
          a.loc,
          typing_flags~,
          typing_att,
          disable,
        )
      }
      typing_flags
    }
    att =>
      @lib.user_err(
        loc?,
        @lib.str("Ill-formed “typing” attribute: ") +
        pr_vernac_flag_value(att),
      )
  }
}

///|
/// [Attributes.typing_flags]
pub let attr_typing_flags : Attribute[@kernel.TypingFlags?] = attribute_of_list([
    ("bypass_check", attr_typing_flags_parser),
  ],
)

///|
/// [Attributes.bind_scope_where]
pub let attr_bind_scope_where : Attribute[@interp.AddScopeWhere?] = {
  let name = "where to bind scope"
  attribute_of_list([
    ("add_top", single_key_parser(name~, key="add_top", @interp.AddScopeTop)),
    (
      "add_bottom",
      single_key_parser(name~, key="add_bottom", @interp.AddScopeBottom),
    ),
  ])
}

///|
/// [Attributes.raw_attributes]
pub let attr_raw_attributes : Attribute[VernacFlags] = {
  run: flags => (@list.List([]), flags),
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(attr_program_mode)
  @clib.keep_alive(attr_polymorphic_inductive_cumulativity)
  @clib.keep_alive(attr_collapse_sort_variables_opt)
}
