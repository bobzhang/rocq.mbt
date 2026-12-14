// Port of library/library_info.ml: attributes associated to a library file.

///|
/// Library_info.t
pub type LibraryInfo = UserWarn

///|
let warn_library : DeprAndUserWarnings[@kernel.DirPath, Unit] = DeprAndUserWarnings::create(
  object_name="Library File",
  warning_name_base="library-file",
  dp => dp.print(),
)

///|
let warn_library_transitive : DeprAndUserWarnings[@kernel.DirPath, Unit] = DeprAndUserWarnings::create(
  object_name="Library File (transitively required)",
  warning_name_base="transitive-library-file",
  default=Disabled,
  dp => dp.print(),
)

///|
/// Library_info.warn_library_info
pub fn warn_library_info(
  loc? : @lib.Loc,
  transitive~ : Bool = false,
  dp : @kernel.DirPath,
  infos : UserWarn,
) -> Unit raise {
  if transitive {
    warn_library_transitive.warn(loc?, dp, infos)
  } else {
    warn_library.warn(loc?, dp, infos)
  }
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(warn_library)
  @clib.keep_alive(warn_library_transitive)
}
