// Port of library/locality.ml: managing locality attributes of commands.
// [Lib.sections_are_opened] is reached through lib_hooks.mbt.

///|
/// Locality.import_status
#derive(Eq, Debug)
pub(all) enum ImportStatus {
  ImportDefaultBehavior
  ImportNeedQualified
}

///|
/// Locality.definition_scope
#derive(Eq, Debug)
pub(all) enum DefinitionScope {
  Discharge
  Global(ImportStatus)
}

///|
/// Locality.default_scope
pub let default_scope : DefinitionScope = Global(ImportDefaultBehavior)

///|
/// Locality.make_non_locality: for commands whose default is to discharge
/// and export.
pub fn make_non_locality(flag : Bool?) -> Bool {
  match flag {
    Some(false) => false
    _ => true
  }
}

///|
/// Locality.make_locality
pub fn make_locality(flag : Bool?) -> Bool {
  match flag {
    Some(true) => true
    _ => false
  }
}

///|
/// Locality.enforce_locality
pub fn enforce_locality(flag : Bool?) -> Bool {
  make_locality(flag)
}

///|
/// Locality.make_section_locality: for commands whose default is to not
/// discharge but to export.
pub fn make_section_locality(flag : Bool?) -> Bool {
  match flag {
    Some(b) => b
    None => lib_sections_are_opened()
  }
}

///|
/// Locality.enforce_section_locality
pub fn enforce_section_locality(flag : Bool?) -> Bool {
  make_section_locality(flag)
}

///|
/// Locality.make_module_locality: for commands supporting export but not
/// discharge.
pub fn make_module_locality(flag : Bool?) -> Bool raise @lib.UserError {
  match flag {
    Some(false) => {
      if lib_sections_are_opened() {
        @lib.user_err(
          @lib.str(
            "This command does not support the Global option in sections.",
          ),
        )
      }
      false
    }
    Some(true) => true
    None => false
  }
}

///|
/// Locality.enforce_module_locality
pub fn enforce_module_locality(flag : Bool?) -> Bool raise @lib.UserError {
  make_module_locality(flag)
}

///|
/// Locality.check_locality_nodischarge: error if called with a non-Local
/// locality inside sections.
pub fn check_locality_nodischarge(l : Locality) -> Unit raise @lib.UserError {
  match l {
    Local => ()
    Export =>
      if lib_sections_are_opened() {
        @lib.user_err(
          @lib.str(
            "This command does not support the export attribute in sections.",
          ),
        )
      }
    SuperGlobal =>
      if lib_sections_are_opened() {
        @lib.user_err(
          @lib.str(
            "This command does not support the global attribute in sections.",
          ),
        )
      }
  }
}
