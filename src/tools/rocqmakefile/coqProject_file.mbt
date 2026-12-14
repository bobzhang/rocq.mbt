// Port of lib/coqProject_file.ml (the parser of _CoqProject files and of
// the command line of rocq makefile). Not ported elsewhere in the MoonBit
// port (src/lib does not include it), hence here, private to the package.
//
// Deviations:
// - OCaml lists become arrays (updated by copy, in the same order:
//   [files] is built in reverse, as upstream); the ['a project] record is
//   the generic struct [Project[A]].
// - [parse] reads the file whole and works on its characters (UTF-8
//   decoded); the separators it looks for are ASCII, so the arguments are
//   the same. A project file that is a directory raises the uncaught
//   [Sys_error "Is a directory"] (OCaml: from the first [input_char]).
// - [String.compare] (the order of the expanded directory entries) is
//   @clib.CString::compare (byte order), [String.escaped] is
//   @clib.CString::escaped.
// - [warning_fn] and [parse_extra] are closures; [parse_extra] may raise.
// - Only the API used by rocqmakefile.ml is ported: [read_project_file],
//   [find_project_file], [all_files], [coqtop_args_from_project] (used by
//   coqdep and the IDEs) are not.

///|
/// [arg_source]: items from expansion of directories are labelled
/// [ProjectFile].
#derive(Eq)
priv enum ArgSource {
  CmdLine
  ProjectFile
}

///|
/// ['a sourced]
#derive(Eq)
priv struct Sourced[A] {
  thing : A
  source : ArgSource
}

///|
/// [meta_file]
#derive(Eq)
priv enum MetaFile {
  Absent
  Present(String)
  Generate(String)
}

///|
/// [path]
priv struct CPath {
  path : String
  canonical_path : String
}

///|
/// [native_compiler]
priv enum NativeCompilerFlag {
  NativeYes
  NativeNo
  NativeOndemand
}

///|
/// ['a project]
priv struct Project[A] {
  project_file : String?
  makefile : String?
  native_compiler : NativeCompilerFlag?
  rocq_package : String?
  package_version : String?
  package_description : String?
  legacy_support : Bool
  warn_missing_rocq_package : Bool
  docroot : String?
  files : Array[Sourced[String]] // .v, .ml, .mlg, .mli, .mllib, .mlpack files
  cmd_line_files : Array[Sourced[String]]
  meta_file : MetaFile
  ml_includes : Array[Sourced[CPath]]
  r_includes : Array[Sourced[(CPath, String)]]
  q_includes : Array[Sourced[(CPath, String)]]
  packages : Array[String]
  extra_args : Array[Sourced[String]]
  defs : Array[Sourced[(String, String)]]
  extra_data : A
}

///|
/// [mk_project project_file makefile native_compiler extra_data]
fn[A] mk_project(
  project_file : String?,
  makefile : String?,
  native_compiler : NativeCompilerFlag?,
  extra_data : A,
) -> Project[A] {
  {
    project_file,
    makefile,
    native_compiler,
    rocq_package: None,
    package_version: None,
    package_description: None,
    legacy_support: false,
    warn_missing_rocq_package: true,
    docroot: None,
    files: [],
    cmd_line_files: [],
    ml_includes: [],
    meta_file: Absent,
    r_includes: [],
    q_includes: [],
    packages: [],
    extra_args: [],
    defs: [],
    extra_data,
  }
}

// ---------------------------------------------------------------------------
// utils

///|
/// [post_canonize f]
fn post_canonize(f : String) -> String {
  let mut f = f
  while basename(f) == current_dir_name {
    let dir = dirname(f)
    if dir == current_dir_name {
      return f
    }
    f = dir
  }
  f
}

// ---------------------------------------------------------------------------
// parser

///|
/// [Parsing_error msg]
priv suberror ParsingError {
  ParsingError(String)
}

///|
/// [UnableToOpenProjectFile msg]
priv suberror UnableToOpenProjectFile {
  UnableToOpenProjectFile(String)
}

///|
/// The characters of a project file ([input_char]).
priv struct CharStream {
  chars : Array[Char]
  mut pos : Int32
}

///|
/// [input_char s] ([None]: [End_of_file]).
fn CharStream::input_char(self : CharStream) -> Char? {
  if self.pos < self.chars.length() {
    let c = self.chars[self.pos]
    self.pos += 1
    Some(c)
  } else {
    None
  }
}

///|
/// [buffer buf]: the contents of [buf], which is cleared.
fn buffer(buf : StringBuilder) -> String {
  let ans = buf.to_string()
  buf.reset()
  ans
}

///|
/// [parse_string buf s]
fn parse_string(buf : StringBuilder, s : CharStream) -> String {
  while true {
    match s.input_char() {
      Some(' ' | '\n' | '\r' | '\t') => return buffer(buf)
      Some('#') => {
        parse_skip_comment(s)
        return buffer(buf)
      }
      Some(c) => buf.write_char(c)
      None => return buffer(buf)
    }
  }
  buffer(buf)
}

///|
/// [parse_string2 buf s]
fn parse_string2(
  buf : StringBuilder,
  s : CharStream,
) -> String raise ParsingError {
  while true {
    match s.input_char() {
      Some('"') => return buffer(buf)
      Some(c) => buf.write_char(c)
      None => raise ParsingError("unterminated string")
    }
  }
  buffer(buf)
}

///|
/// [parse_skip_comment s]
fn parse_skip_comment(s : CharStream) -> Unit {
  while true {
    match s.input_char() {
      Some('\n') | None => return
      Some(_) => ()
    }
  }
}

///|
/// [parse_args buf accu s] (the arguments in reverse order)
fn parse_args(
  buf : StringBuilder,
  accu : Array[String],
  s : CharStream,
) -> Unit raise ParsingError {
  while true {
    match s.input_char() {
      Some(' ' | '\n' | '\r' | '\t') => ()
      Some('#') => parse_skip_comment(s)
      Some('"') => {
        let str = parse_string2(buf, s)
        accu.push(str)
      }
      Some(c) => {
        buf.write_char(c)
        let str = parse_string(buf, s)
        accu.push(str)
      }
      None => return
    }
  }
}

///|
/// [parse f]: the arguments of the project file [f].
fn parse(f : String) -> Array[String] raise Error {
  let contents = read_file_gen(f, m => UnableToOpenProjectFile(m))
  let buf = StringBuilder()
  let res = []
  parse_args(buf, res, { chars: contents.to_array(), pos: 0, })
  res
}

///|
/// [parse_native ~warning_fn ~error proj flag]
fn[A] parse_native(
  warning_fn : (String) -> Unit,
  proj : Project[A],
  flag : String,
) -> Project[A] raise ParsingError {
  if proj.native_compiler is Some(_) {
    warning_fn("-native-compiler set more than once.")
  }
  let native = match flag {
    "yes" => NativeYes
    "no" => NativeNo
    "ondemand" => NativeOndemand
    _ =>
      raise ParsingError(
        "invalid option \"" + flag + "\" passed to -native-compiler",
      )
  }
  { ..proj, native_compiler: Some(native), }
}

///|
/// [escape_char c]
fn escape_char(c : Char) -> String {
  match c {
    '\'' => "'"
    '\n' => "\\n"
    '\r' => "\\r"
    '\t' => "\\t"
    c => c.to_string()
  }
}

///|
/// [check_filename f]
fn check_filename(f : String) -> Unit raise ParsingError {
  let mut a = None
  for c in f {
    match c {
      '\n' | '\r' | '\t' | '\\' | '\'' | '"' | ' ' | '#' | '$' | '%' =>
        a = Some(c)
      _ => ()
    }
  }
  match a {
    Some(c) =>
      raise ParsingError(
        "Unsupported filename, contains '" +
        escape_char(c) +
        "' : \"" +
        @clib.CString::escaped(f) +
        "\"",
      )
    None => ()
  }
}

///|
/// [process_extra_args arg]: single quotes keep whitespace together and
/// keep it literal. But only unquoted spaces split arguments apart, i.e
/// the string "a'b c'd" produces the list ["ab cd"].
fn process_extra_args(arg : String) -> Array[String] raise ParsingError {
  let buf = StringBuilder()
  let out_list = []
  let mut inside_quotes = false
  let mut has_leftovers = false
  for c in arg {
    match c {
      '\'' => {
        inside_quotes = !inside_quotes
        has_leftovers = true
      }
      ' ' =>
        if inside_quotes {
          has_leftovers = true
          buf.write_char(' ')
        } else if has_leftovers {
          has_leftovers = false
          out_list.push(buffer(buf))
        }
      c => {
        has_leftovers = true
        buf.write_char(c)
      }
    }
  }
  if has_leftovers {
    out_list.push(buffer(buf))
  }
  if inside_quotes {
    raise ParsingError(
      "Invalid value for -arg, unpaired single quote: \"" +
      @clib.CString::escaped(arg) +
      "\"",
    )
  }
  out_list
}

///|
/// [expand_dir path rv] (in [expand_paths]): the files of extension .v,
/// .mli, .ml, .mlg, .mlpack or .mllib of [path] (a directory, explored
/// recursively, or a file), prepended to [rv].
fn expand_dir(
  path : String,
  rv : Array[Sourced[String]],
) -> Unit raise SysError {
  let orig_dir = "" // [Filename.current_dir_name] is "."
  let abs_f = f => correct_path(f, orig_dir)
  let add_file = f => {
    if [".v", ".mli", ".ml", ".mlg", ".mlpack", ".mllib"].contains(extension(f)) {
      rv.insert(0, { thing: abs_f(f), source: ProjectFile, })
    }
  }
  if sys_file_exists(path) && sys_is_directory(path) {
    process_directory(
      fname => {
        match fname {
          FileRegular(f) =>
            add_file(if path != "." { concat(path, f) } else { f })
          FileDir(p) => expand_dir(p, rv)
        }
      },
      path,
    )
  } else {
    add_file(path)
  }
}

///|
/// [expand_paths project]
fn[A] expand_paths(
  project : Project[A],
) -> Array[Sourced[String]] raise SysError {
  let mut rv = []
  for path in project.files {
    let exp = []
    expand_dir(path.thing, exp)
    exp.sort_by((a, b) => @clib.CString::compare(a.thing, b.thing))
    rv = exp + rv
  }
  rv
}

///|
/// The state of [process_cmd_line].
priv struct CmdLineCtx[A] {
  warning_fn : (String) -> Unit
  orig_dir : String
  /// The parser of the extra options: [None] if the option is unknown,
  /// else the remaining arguments and the new extra data.
  parse_extra : (String, ArrayView[String], A) -> (ArrayView[String], A)? raise
  parsing_project_file : Ref[Bool]
}

///|
fn[A, T] CmdLineCtx::sourced(self : CmdLineCtx[A], x : T) -> Sourced[T] {
  {
    thing: x,
    source: if self.parsing_project_file.val {
      ProjectFile
    } else {
      CmdLine
    },
  }
}

///|
fn[A] CmdLineCtx::mk_path(self : CmdLineCtx[A], d : String) -> CPath {
  let p = correct_path(d, self.orig_dir)
  {
    path: remove_path_dot(post_canonize(p)),
    canonical_path: canonical_path_name(p),
  }
}

///|
/// [aux proj args] (in [process_cmd_line])
fn[A] process_args(
  ctx : CmdLineCtx[A],
  proj : Project[A],
  args : ArrayView[String],
) -> Project[A] raise {
  let mut proj = proj
  let mut args = args
  let error = (s : String) => ParsingError(s)
  while true {
    match args {
      [] => return proj
      ["-impredicative-set", ..] =>
        raise error(
          "Use \"-arg -impredicative-set\" instead of \"-impredicative-set\"",
        )
      ["-Q", d, lp, .. r] => {
        let lp = if lp == "Coq" { "Corelib" } else { lp }
        proj = {
          ..proj,
          q_includes: proj.q_includes + [ctx.sourced((ctx.mk_path(d), lp))],
        }
        args = r
      }
      ["-I", d, .. r] => {
        proj = {
          ..proj,
          ml_includes: proj.ml_includes + [ctx.sourced(ctx.mk_path(d))],
        }
        args = r
      }
      ["-R", d, lp, .. r] => {
        // -R Coq ... is only used by Dune in conjunction with the -boot
        // option. The line below should be removed once we require an
        // updated version of Dune.
        let lp = if lp == "Coq" { "Corelib" } else { lp }
        proj = {
          ..proj,
          r_includes: proj.r_includes + [ctx.sourced((ctx.mk_path(d), lp))],
        }
        args = r
      }
      ["-package", p, .. r] => {
        proj = { ..proj, packages: [p] + proj.packages, }
        args = r
      }
      ["-native-compiler", flag, .. r] => {
        proj = parse_native(ctx.warning_fn, proj, flag)
        args = r
      }
      ["-f", file, .. r] => {
        if ctx.parsing_project_file.val {
          raise ParsingError(
            "Invalid option -f in project file " + proj.project_file.unwrap(),
          )
        }
        let file = remove_path_dot(correct_path(file, ctx.orig_dir))
        match proj.project_file {
          None => ()
          Some(_) => (ctx.warning_fn)("Multiple project files are deprecated.")
        }
        ctx.parsing_project_file.val = true
        let r_ = parse(file) catch {
          UnableToOpenProjectFile(msg) => raise error(msg)
          e => raise e
        }
        let proj1 = process_args(ctx, { ..proj, project_file: Some(file), }, r_)
        ctx.parsing_project_file.val = false
        proj = proj1
        args = r
      }
      ["-o", file, .. r] => {
        if ctx.parsing_project_file.val {
          raise ParsingError(
            "Invalid option -o in project file " + proj.project_file.unwrap(),
          )
        }
        if file.contains_char('/') {
          raise error("Output file must be in the current directory")
        }
        if proj.makefile is Some(_) {
          raise error("Option -o given more than once")
        }
        proj = { ..proj, makefile: Some(file), }
        args = r
      }
      ["-docroot", p, .. r] => {
        if proj.docroot is Some(_) {
          raise error("Option -docroot given more than once")
        }
        proj = { ..proj, docroot: Some(p), }
        args = r
      }
      ["-generate-meta-for-package", m, .. r] => {
        if proj.meta_file != Absent {
          raise error("Option -generate-meta-for-package cannot be repeated")
        }
        proj = { ..proj, meta_file: Generate(m), }
        args = r
      }
      ["--rocq-package", p, .. r] => {
        if proj.rocq_package is Some(_) {
          raise error("Option --rocq-package given more than once")
        }
        if p == "" {
          raise error("Option --rocq-package requires a non-empty package name")
        }
        proj = { ..proj, rocq_package: Some(p), }
        args = r
      }
      ["--package-version", v, .. r] => {
        if proj.package_version is Some(_) {
          raise error("Option --package-version given more than once")
        }
        proj = { ..proj, package_version: Some(v), }
        args = r
      }
      ["--description", d, .. r] => {
        if proj.package_description is Some(_) {
          raise error("Option --description given more than once")
        }
        proj = { ..proj, package_description: Some(d), }
        args = r
      }
      ["--legacy-support", .. r] => {
        proj = { ..proj, legacy_support: true, }
        args = r
      }
      ["--no-rocq-package-warning", .. r] => {
        proj = { ..proj, warn_missing_rocq_package: false, }
        args = r
      }
      [v, "=", def, .. r] => {
        proj = { ..proj, defs: proj.defs + [ctx.sourced((v, def))], }
        args = r
      }
      ["-arg", a, .. r] => {
        let extra = process_extra_args(a).map(x => ctx.sourced(x))
        proj = { ..proj, extra_args: proj.extra_args + extra, }
        args = r
      }
      [f, .. r] if f.has_prefix("-") =>
        match (ctx.parse_extra)(f, r, proj.extra_data) {
          None => raise ParsingError("Unknown option " + f)
          Some((r, extra_data)) => {
            proj = { ..proj, extra_data, }
            args = r
          }
        }
      [f, .. r] => {
        let abs_f = correct_path(f, ctx.orig_dir)
        let ext = extension(abs_f)
        proj = match ext {
          ".v" | ".ml" | ".mli" | ".mlg" | ".mllib" | ".mlpack" => {
            check_filename(f)
            { ..proj, files: [ctx.sourced(abs_f)] + proj.files, }
          }
          ".ml4" => {
            let msg = "camlp5 macro files not supported anymore, please port " +
              abs_f +
              " to coqpp"
            raise ParsingError(msg)
          }
          _ =>
            if basename(abs_f).has_prefix("META.") {
              if proj.meta_file == Absent {
                { ..proj, meta_file: Present(abs_f), }
              } else {
                raise ParsingError(
                  "only one META.package file can be specified",
                )
              }
            } else if ext == "" && !f.has_prefix("-") {
              check_filename(f) // consider it a directory
              { ..proj, files: [ctx.sourced(abs_f)] + proj.files, }
            } else {
              raise ParsingError("Unknown option " + f)
            }
        }
        args = r
      }
    }
  }
  proj
}

///|
/// [process_cmd_line ~warning_fn orig_dir parse_extra proj args]
fn[A] process_cmd_line(
  warning_fn : (String) -> Unit,
  orig_dir : String,
  parse_extra : (String, ArrayView[String], A) -> (ArrayView[String], A)? raise,
  proj : Project[A],
  args : ArrayView[String],
) -> Project[A] raise {
  let parsing_project_file = Ref(proj.project_file is Some(_))
  // avoids turning foo.v in ./foo.v
  let orig_dir = if orig_dir == "." { "" } else { orig_dir }
  let ctx = { warning_fn, orig_dir, parse_extra, parsing_project_file, }
  let proj = process_args(ctx, proj, args)
  // Short-circuit -native-compiler options passed via -args
  let mut proj = proj
  let extra_args = []
  let mut i = 0
  let l = proj.extra_args
  while i < l.length() {
    if l[i].thing == "-native-compiler" && i + 1 < l.length() {
      proj = parse_native(warning_fn, proj, l[i + 1].thing)
      i += 2
    } else {
      extra_args.push(l[i])
      i += 1
    }
  }
  let project = { ..proj, extra_args, }
  let cmd_line_files = project.files.filter(f => f.source == CmdLine).rev()
  { ..project, cmd_line_files, files: expand_paths(project), }
}

// ---------------------------------------------------------------------------
// API

///|
/// [cmdline_args_to_project ~warning_fn ~curdir ~parse_extra extra args]
fn[A] cmdline_args_to_project(
  warning_fn~ : (String) -> Unit,
  curdir~ : String,
  parse_extra~ : (String, ArrayView[String], A) -> (ArrayView[String], A)? raise,
  extra : A,
  args : ArrayView[String],
) -> Project[A] raise {
  process_cmd_line(
    warning_fn,
    curdir,
    parse_extra,
    mk_project(None, None, None, extra),
    args,
  )
}

///|
/// [files_by_suffix files suffixes]
fn files_by_suffix(
  files : Array[Sourced[String]],
  suffixes : Array[String],
) -> Array[Sourced[String]] {
  files.filter(file => suffixes.contains(extension(file.thing)))
}

///|
/// [map_sourced_list f l]
fn[A, B] map_sourced_list(f : (A) -> B, l : Array[Sourced[A]]) -> Array[B] {
  l.map(x => f(x.thing))
}

///|
/// [map_cmdline f l]
fn[A, B] map_cmdline(f : (A) -> B, l : Array[Sourced[A]]) -> Array[B] {
  l.filter(x => x.source == CmdLine).map(x => f(x.thing))
}

///|
/// [forget_source x]
fn[A] forget_source(x : Sourced[A]) -> A {
  x.thing
}
