// Port of lib/deprecation.ml: deprecation information and warnings.

///|
#derive(Eq, Debug)
pub(all) struct Deprecation {
  since : String?
  note : String?
}

///|
/// Deprecation information with an optional replacement.
#derive(Eq, Debug)
pub(all) struct DeprecationWithQf[Q] {
  depr : Deprecation
  use_instead : Q?
}

///|
pub fn Deprecation::make(since? : String, note? : String) -> Deprecation {
  { since, note, }
}

///|
pub fn[Q] Deprecation::make_with_qf(
  depr : Deprecation,
  use_instead? : Q,
) -> DeprecationWithQf[Q] {
  { depr, use_instead, }
}

///|
pub fn[Q] DeprecationWithQf::drop_qf(
  self : DeprecationWithQf[Q],
) -> Deprecation {
  self.depr
}

///|
pub fn[Q] Deprecation::with_empty_qf(
  depr : Deprecation,
) -> DeprecationWithQf[Q] {
  { depr, use_instead: None, }
}

///|
pub fn[Q, R] DeprecationWithQf::map_qf(
  self : DeprecationWithQf[Q],
  f : (Q) -> R,
) -> DeprecationWithQf[R] {
  { depr: self.depr, use_instead: self.use_instead.map(f), }
}

///|
let since_cats : Map[String, WarnCategory] = Map([])

///|
/// The category "deprecated-since-<since>", created on demand.
pub fn Deprecation::get_generic_cat(since : String) -> WarnCategory {
  match since_cats.get(since) {
    Some(c) => c
    None => {
      let c = CWarnings::create_category(
        from=[CoreCategories::deprecated()],
        name="deprecated-since-" + since,
      )
      since_cats[since] = c
      c
    }
  }
}

///|
fn since_name(since : String?) -> String? {
  match since {
    None => None
    Some(s) => {
      let b = StringBuilder()
      for c in s {
        b.write_char(if c == ' ' { '-' } else { c })
      }
      Some(b.to_string())
    }
  }
}

///|
/// A deprecation warning emitter: [emit(x, info, loc?)].
pub struct DeprecationWarning[B, Q] {
  priv main_cat : WarnCategory
  priv main_w : WarnMsg[(B, DeprecationWithQf[Q])]
  priv warnings : Map[String, WarnMsg[(B, DeprecationWithQf[Q])]]
  priv default : WarnStatus
  priv name : String
  priv pp : ((B, DeprecationWithQf[Q])) -> Pp
}

///|
pub fn[B, Q] Deprecation::create_warning_with_qf(
  default~ : WarnStatus = Enabled,
  object_name~ : String,
  warning_name_if_no_since~ : String,
  pp_qf~ : (Q) -> Pp,
  pp : (B) -> Pp,
) -> DeprecationWarning[B, Q] {
  let printer = (arg : (B, DeprecationWithQf[Q])) => {
    let (x, info) = arg
    let note = match (info.depr.note, info.use_instead) {
      (None, None) => None
      (Some(x), _) => Some(str(x))
      (None, Some(x)) => Some(str("Use ") + pp_qf(x) + str(" instead."))
    }
    str(object_name) +
    spc() +
    pp(x) +
    strbrk(" is deprecated") +
    pr_opt(since => str("since ") + str(since), info.depr.since) +
    str(".") +
    pr_opt(x => x, note)
  }
  let quickfix = (loc : Loc, arg : (B, DeprecationWithQf[Q])) => {
    match arg.1.use_instead {
      None => []
      Some(r) => [Quickfix::make(loc~, pp_qf(r))]
    }
  }
  let (main_cat, main_w) = CWarnings::create_hybrid(
    default~,
    name=warning_name_if_no_since,
    from=[CoreCategories::deprecated()],
  )
  let main_w = CWarnings::create_in(main_w, printer, quickfix~)
  {
    main_cat,
    main_w,
    warnings: Map([]),
    default,
    name: warning_name_if_no_since,
    pp: printer,
  }
}

///|
/// Emit the deprecation warning for an object.
pub fn[B, Q] DeprecationWarning::emit(
  self : DeprecationWarning[B, Q],
  x : B,
  info : DeprecationWithQf[Q],
  loc? : Loc,
) -> Unit raise WarnError {
  let w = match since_name(info.depr.since) {
    None => self.main_w
    Some(since) =>
      match self.warnings.get(since) {
        Some(w) => w
        None => {
          let generic_cat = Deprecation::get_generic_cat(since)
          let w = CWarnings::create_warning(
            default=self.default,
            from=[self.main_cat, generic_cat],
            name=self.name + "-since-" + since,
          )
          let w = CWarnings::create_in(w, self.pp)
          self.warnings[since] = w
          w
        }
      }
  }
  w.warn((x, info), loc?)
}

///|
/// A deprecation warning without replacement information.
pub fn[B] Deprecation::create_warning(
  default~ : WarnStatus = Enabled,
  object_name~ : String,
  warning_name_if_no_since~ : String,
  pp : (B) -> Pp,
) -> DeprecationWarning[B, Unit] {
  Deprecation::create_warning_with_qf(
    default~,
    object_name~,
    warning_name_if_no_since~,
    pp_qf=_ => abort("Deprecation: no replacement"),
    pp,
  )
}
