// Port of tools/coqdep/lib/error.ml
//
// Deviations:
// - The four exceptions are the constructors of the suberror [CoqdepError];
//   their printer is registered by [init_error] (called from
//   init_order.mbt).
// - [Loc.raise ~loc] is [@lib.Loc::raise_with_loc].

///|
/// [Error.CannotParseFile], [CannotParseProjectFile], [CannotOpenFile],
/// [CannotOpenProjectFile]
priv suberror CoqdepError {
  CannotParseFile
  CannotParseProjectFile(String, String)
  CannotOpenFile(String, String)
  CannotOpenProjectFile(String)
}

///|
/// [let () = CErrors.register_handler ...]
fn init_error() -> Unit {
  @lib.CErrors::register_handler(e => {
    match e {
      CannotParseFile => Some(@lib.str("Syntax error"))
      CannotParseProjectFile(file, msg) =>
        Some(
          @lib.str("Project file") +
          @lib.spc() +
          @lib.str("\"") +
          @lib.str(file) +
          @lib.str("\":") +
          @lib.spc() +
          @lib.str("Syntax error:") +
          @lib.str(msg),
        )
      CannotOpenFile(s, msg) =>
        Some(@lib.str(s) + @lib.str(":") + @lib.spc() + @lib.str(msg))
      CannotOpenProjectFile(msg) =>
        // TODO: more info?
        Some(@lib.str(msg))
      _ => None
    }
  })
}

///|
/// [Error.cannot_parse ~loc]
fn[T] cannot_parse(loc~ : @lib.Loc) -> T raise {
  @lib.Loc::raise_with_loc(CannotParseFile, loc~)
}

///|
/// [Error.cannot_open_project_file msg]
fn[T] cannot_open_project_file(msg : String) -> T raise CoqdepError {
  raise CannotOpenProjectFile(msg)
}

///|
/// [Error.cannot_parse_project_file file msg]
fn[T] cannot_parse_project_file(
  file : String,
  msg : String,
) -> T raise CoqdepError {
  raise CannotParseProjectFile(file, msg)
}

///|
/// [Error.cannot_open s msg]
fn[T] cannot_open(s : String, msg : String) -> T raise CoqdepError {
  raise CannotOpenFile(s, msg)
}
