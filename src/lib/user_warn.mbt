// Port of lib/userWarn.ml: warnings triggered from user .v code (the "warn"
// and "deprecated" attributes). It lives here because src/lib does not have
// it yet and Nametab needs it.

///|
/// UserWarn.warn: a note and a comma separated (sorted) list of categories.
#derive(Eq, Compare, Debug)
pub struct UserWarnMsg {
  note : String
  cats : String
}

///|
/// UserWarn.t
#derive(Eq, Debug)
pub(all) struct UserWarn {
  depr : Deprecation?
  warn : Array[UserWarnMsg]
}

///|
/// UserWarn.with_qf
#derive(Eq, Debug)
pub(all) struct UserWarnWithQf[A] {
  depr_qf : DeprecationWithQf[A]?
  warn_qf : Array[UserWarnMsg]
}

///|
/// UserWarn.drop_qf
pub fn[A] UserWarnWithQf::drop_qf(self : UserWarnWithQf[A]) -> UserWarn {
  { depr: self.depr_qf.map(d => d.drop_qf()), warn: self.warn_qf, }
}

///|
/// UserWarn.with_empty_qf
pub fn[A] UserWarn::with_empty_qf(self : UserWarn) -> UserWarnWithQf[A] {
  {
    depr_qf: self.depr.map(d => Deprecation::with_empty_qf(d)),
    warn_qf: self.warn,
  }
}

///|
/// UserWarn.empty
pub fn UserWarn::empty() -> UserWarn {
  { depr: None, warn: [], }
}

///|
/// UserWarn.map_qf
pub fn[A, B] UserWarnWithQf::map_qf(
  self : UserWarnWithQf[A],
  f : (A) -> B,
) -> UserWarnWithQf[B] {
  { depr_qf: self.depr_qf.map(d => d.map_qf(f)), warn_qf: self.warn_qf, }
}

///|
/// UserWarn.is_empty
pub fn UserWarn::is_empty(self : UserWarn) -> Bool {
  self.depr is None && self.warn.length() == 0
}

///|
/// UserWarn.is_empty_qf
pub fn[A] UserWarnWithQf::is_empty_qf(self : UserWarnWithQf[A]) -> Bool {
  self.depr_qf is None && self.warn_qf.length() == 0
}

///|
/// UserWarn.make_warn: normalizes the category list (trimmed, spaces
/// replaced by dashes, sorted).
pub fn UserWarnMsg::make(note~ : String, cats? : String) -> UserWarnMsg {
  let raw = cats.unwrap_or("")
  let l : Array[String] = []
  for s in raw.split(",") {
    let s = s.trim().to_owned()
    let b = StringBuilder()
    for c in s {
      b.write_char(if c == ' ' { '-' } else { c })
    }
    l.push(b.to_string())
  }
  // [List.sort String.compare] (lib/userWarn.ml:33)
  l.sort_by(@clib.CString::compare)
  { note, cats: l.join(","), }
}

///|
fn user_warn_get_generic_cat(
  cat : String,
) -> WarnCategory raise UserError {
  match CWarnings::get_category(cat) {
    There(c) => c
    NotThere =>
      CWarnings::create_category(
        from=[CoreCategories::user_warn()],
        name=cat,
      )
    OtherType =>
      user_err(str("Cannot use " + cat + " as a category name."))
  }
}

///|
/// The emitter returned by [UserWarn.create_warning].
pub struct UserWarning {
  priv main_cat : WarnCategory
  priv main_w : WarnMsg[String]
  priv warnings : Map[String, WarnMsg[String]]
  priv default : WarnStatus
  priv name : String
}

///|
/// UserWarn.create_warning
pub fn UserWarning::create(
  default~ : WarnStatus = Enabled,
  warning_name_if_no_cats~ : String,
) -> UserWarning {
  let (main_cat, main_w) = CWarnings::create_hybrid(
    default~,
    name=warning_name_if_no_cats,
    from=[CoreCategories::user_warn()],
  )
  let main_w = CWarnings::create_in(main_w, strbrk)
  {
    main_cat,
    main_w,
    warnings: Map([]),
    default,
    name: warning_name_if_no_cats,
  }
}

///|
/// Emit a user warning.
pub fn UserWarning::warn(
  self : UserWarning,
  loc? : Loc,
  w : UserWarnMsg,
) -> Unit raise {
  let msg = if w.cats == "" {
    self.main_w
  } else {
    match self.warnings.get(w.cats) {
      Some(m) => m
      None => {
        let l : Array[String] = w.cats
          .split(",")
          .map(s => s.to_owned())
          .collect()
        let from = [self.main_cat]
        for c in l {
          from.push(user_warn_get_generic_cat(c))
        }
        let name = [self.name, ..l].join("-")
        let wr = CWarnings::create_warning(
          default=self.default,
          from~,
          name~,
        )
        let m = CWarnings::create_in(wr, strbrk)
        self.warnings[w.cats] = m
        m
      }
    }
  }
  msg.warn(w.note, loc?)
}

///|
/// The emitter returned by [UserWarn.create_depr_and_user_warnings_qf].
pub struct DeprAndUserWarnings[A, Q] {
  priv depr_warning : DeprecationWarning[A, Q]
  priv user_warning : UserWarning
}

///|
/// UserWarn.create_depr_and_user_warnings_qf
pub fn[A, Q] DeprAndUserWarnings::create_qf(
  default~ : WarnStatus = Enabled,
  object_name~ : String,
  warning_name_base~ : String,
  pp_qf~ : (Q) -> Pp,
  pp : (A) -> Pp,
) -> DeprAndUserWarnings[A, Q] {
  let depr_warning = Deprecation::create_warning_with_qf(
    default~,
    object_name~,
    warning_name_if_no_since="deprecated-" + warning_name_base,
    pp_qf~,
    pp,
  )
  let user_warning = UserWarning::create(
    default~,
    warning_name_if_no_cats="warn-" + warning_name_base,
  )
  { depr_warning, user_warning, }
}

///|
/// UserWarn.create_depr_and_user_warnings
pub fn[A] DeprAndUserWarnings::create(
  default~ : WarnStatus = Enabled,
  object_name~ : String,
  warning_name_base~ : String,
  pp : (A) -> Pp,
) -> DeprAndUserWarnings[A, Unit] {
  let depr_warning = Deprecation::create_warning(
    default~,
    object_name~,
    warning_name_if_no_since="deprecated-" + warning_name_base,
    pp,
  )
  let user_warning = UserWarning::create(
    default~,
    warning_name_if_no_cats="warn-" + warning_name_base,
  )
  { depr_warning, user_warning, }
}

///|
/// Emit the deprecation and user warnings attached to [x].
pub fn[A, Q] DeprAndUserWarnings::warn_qf(
  self : DeprAndUserWarnings[A, Q],
  loc? : Loc,
  x : A,
  w : UserWarnWithQf[Q],
) -> Unit raise {
  match w.depr_qf {
    Some(depr) => self.depr_warning.emit(x, depr, loc?)
    None => ()
  }
  for uw in w.warn_qf {
    self.user_warning.warn(loc?, uw)
  }
}

///|
/// Emit the deprecation and user warnings attached to [x].
pub fn[A] DeprAndUserWarnings::warn(
  self : DeprAndUserWarnings[A, Unit],
  loc? : Loc,
  x : A,
  w : UserWarn,
) -> Unit raise {
  match w.depr {
    Some(depr) =>
      self.depr_warning.emit(x, Deprecation::with_empty_qf(depr), loc?)
    None => ()
  }
  for uw in w.warn {
    self.user_warning.warn(loc?, uw)
  }
}
