// Port of lib/coqProject_file.ml (the _CoqProject parser), which coqdep's
// [-f] uses ([read_project_file], [all_files]).
//
// Deviations:
// - Private to this package (not yet ported in src/lib); the [-f] of
//   [rocq dep] is its only user here. [coqtop_args_from_project],
//   [find_project_file], [files_by_suffix], [map_sourced_list],
//   [map_cmdline] and [forget_source] (unused by coqdep) are not ported.
// - The exceptions [Parsing_error] and [UnableToOpenProjectFile] are the
//   constructors of the suberror [ProjectFileError].
// - The parser reads the bytes of the file at once (decoded from UTF-8)
//   instead of [input_char].
// - [String.compare] (sorting expanded directories) is
//   [@clib.CString::compare]; [String.escaped] is [@clib.CString::escaped].
// - The ['a] extra data and [parse_extra] of [process_cmd_line] are kept
//   generic ([cmdline_args_to_project]).

///|
/// [arg_source]: items from expansion of directories are labelled
/// [ProjectFile].
#derive(Eq, Debug)
enum ArgSource {
  CmdLine
  ProjectFile
}

///|
/// ['a sourced]
#derive(Eq, Debug)
struct Sourced[A] {
  thing : A
  source : ArgSource
}

///|
/// [meta_file]
#derive(Eq, Debug)
enum MetaFile {
  Absent
  Present(String)
  Generate(String)
}

///|
/// [native_compiler]
#derive(Eq, Debug)
enum ProjNativeCompiler {
  NativeYes
  NativeNo
  NativeOndemand
}

///|
/// [path]
#derive(Eq, Debug)
struct ProjPath {
  path : String
  canonical_path : String
}

///|
/// ['a project]
priv struct Project[A] {
  project_file : String?
  makefile : String?
  native_compiler : ProjNativeCompiler?
  rocq_package : String?
  package_version : String?
  package_description : String?
  legacy_support : Bool
  warn_missing_rocq_package : Bool
  docroot : String?
  files : Array[Sourced[String]] // .v, .ml, .mlg, .mli, .mllib, .mlpack files
  cmd_line_files : Array[Sourced[String]]
  meta_file : MetaFile
  ml_includes : Array[Sourced[ProjPath]]
  r_includes : Array[Sourced[(ProjPath, String)]]
  q_includes : Array[Sourced[(ProjPath, String)]]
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
  native_compiler : ProjNativeCompiler?,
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

// utils

///|
/// [post_canonize f]
fn post_canonize(f : String) -> String {
  let mut f = f
  while @boot.Filename::basename(f) == @boot.filename_current_dir_name {
    let dir = @boot.Filename::dirname(f)
    if dir == @boot.filename_current_dir_name {
      return f
    }
    f = dir
  }
  f
}

// parser

///|
/// [Parsing_error], [UnableToOpenProjectFile]
priv suberror ProjectFileError {
  ParsingError(String)
  UnableToOpenProjectFile(String)
}

///|
/// [parse f]: the arguments of the project file [f].
fn project_parse(f : String) -> Array[String] raise ProjectFileError {
  let bytes = read_whole_file(f) catch {
    SysErr(msg) => raise UnableToOpenProjectFile(msg)
  }
  let s = @utf8.decode_lossy(bytes)
  let chars = s.to_array()
  let n = chars.length()
  let res = []
  let buf = StringBuilder::StringBuilder()
  let mut i = 0
  // parse_args
  while i < n {
    let c = chars[i]
    i = i + 1
    match c {
      ' ' | '\n' | '\r' | '\t' => ()
      '#' =>
        // parse_skip_comment
        while i < n {
          let c = chars[i]
          i = i + 1
          if c == '\n' {
            break
          }
        }
      '"' => {
        // parse_string2
        while true {
          if i >= n {
            raise ParsingError("unterminated string")
          }
          let c = chars[i]
          i = i + 1
          if c == '"' {
            break
          }
          buf.write_char(c)
        }
        res.push(buf.to_string())
        buf.reset()
      }
      c => {
        buf.write_char(c)
        // parse_string
        while i < n {
          let c = chars[i]
          i = i + 1
          match c {
            ' ' | '\n' | '\r' | '\t' => break
            '#' => {
              // parse_skip_comment
              while i < n {
                let c = chars[i]
                i = i + 1
                if c == '\n' {
                  break
                }
              }
              break
            }
            c => buf.write_char(c)
          }
        }
        res.push(buf.to_string())
        buf.reset()
      }
    }
  }
  res
}

///|
/// [parse_native ~warning_fn ~error proj flag]
fn[A] parse_native(
  warning_fn : (String) -> Unit raise,
  proj : Project[A],
  flag : String,
) -> Project[A] raise {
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
    '\'' => "\'"
    '\n' => "\\n"
    '\r' => "\\r"
    '\t' => "\\t"
    c => c.to_string()
  }
}

///|
/// [check_filename f]
fn check_filename(f : String) -> Unit raise ProjectFileError {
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
/// keep it literal. But only unquoted spaces split arguments apart. i.e
/// the string "a'b c'd" produces the list ["ab cd"].
fn process_extra_args(arg : String) -> Array[String] raise ProjectFileError {
  let buf = StringBuilder::StringBuilder()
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
          out_list.push(buf.to_string())
          buf.reset()
        }
      c => {
        has_leftovers = true
        buf.write_char(c)
      }
    }
  }
  if has_leftovers {
    out_list.push(buf.to_string())
    buf.reset()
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
/// [expand_paths project]
fn[A] expand_paths(project : Project[A]) -> Array[Sourced[String]] raise {
  let orig_dir = @boot.filename_current_dir_name
  let orig_dir = if orig_dir == "." { "" } else { orig_dir }
  let abs_f = (f : String) => correct_path(f, orig_dir) // need a better function name
  // [List.fold_left (fun rv path -> sorted (expand path) @ rv) [] files]:
  // [project.files] is in reverse order (prepended), so the result is in
  // the order of the files
  let rv : Array[Sourced[String]] = []
  for i = project.files.length() - 1; i >= 0; i = i - 1 {
    let exp = []
    expand_dir(project.files[i].thing, exp, abs_f)
    exp.sort_by((a, b) => @clib.CString::compare(a.thing, b.thing))
    rv.append(exp)
  }
  rv
}

///|
/// [expand_dir path rv] of [expand_paths] ([rv] in the order of the
/// additions).
fn expand_dir(
  path : String,
  rv : Array[Sourced[String]],
  abs_f : (String) -> String,
) -> Unit raise {
  let add_file = (f : String) => {
    if [".v", ".mli", ".ml", ".mlg", ".mlpack", ".mllib"].contains(
        filename_extension(f),
      ) {
      rv.push({ thing: abs_f(f), source: ProjectFile, })
    }
  }
  if sys_file_exists(path) && sys_is_directory(path) {
    process_directory(
      fname => {
        match fname {
          FileRegular(f) =>
            add_file(if path != "." { sys_slash(path, f) } else { f })
          FileDir(p, _) => expand_dir(p, rv, abs_f)
        }
      },
      path,
    )
  } else {
    add_file(path)
  }
}

///|
/// [process_cmd_line ~warning_fn orig_dir parse_extra proj args]
fn[A] process_cmd_line(
  warning_fn : (String) -> Unit raise,
  orig_dir : String,
  parse_extra : (String, ArrayView[String], A) -> (ArrayView[String], A)?,
  proj : Project[A],
  args : Array[String],
) -> Project[A] raise {
  let parsing_project_file = Ref(proj.project_file is Some(_)) // avoids turning foo.v in ./foo.v
  let orig_dir = if orig_dir == "." { "" } else { orig_dir }
  let proj = pcl_aux(
    warning_fn,
    orig_dir,
    parse_extra,
    parsing_project_file,
    proj,
    args[:],
  )
  // Short-circuit -native-compiler options passed via -args
  let project = pcl_filter_extra(warning_fn, proj, proj.extra_args[:])
  // [CList.rev (CList.map_filter ... project.files)]
  let cmd_line_files = project.files.filter(f => f.source == CmdLine).rev()
  let files = expand_paths(project)
  { ..project, cmd_line_files, files, }
}

///|
/// [filter_extra proj l] of [process_cmd_line]
fn[A] pcl_filter_extra(
  warning_fn : (String) -> Unit raise,
  proj : Project[A],
  l : ArrayView[Sourced[String]],
) -> Project[A] raise {
  match l {
    [] => { ..proj, extra_args: [], }
    [{ thing: "-native-compiler", .. }, { thing: flag, .. }, .. r] => {
      let proj = parse_native(warning_fn, proj, flag)
      pcl_filter_extra(warning_fn, proj, r)
    }
    [extra, .. r] => {
      let proj = pcl_filter_extra(warning_fn, proj, r)
      { ..proj, extra_args: [extra, ..proj.extra_args], }
    }
  }
}

///|
/// [mk_path d] of [process_cmd_line]
fn pcl_mk_path(orig_dir : String, d : String) -> ProjPath {
  let p = correct_path(d, orig_dir)
  {
    path: remove_path_dot(post_canonize(p)),
    canonical_path: canonical_path_name(p),
  }
}

///|
/// [aux proj args] of [process_cmd_line]
fn[A] pcl_aux(
  warning_fn : (String) -> Unit raise,
  orig_dir : String,
  parse_extra : (String, ArrayView[String], A) -> (ArrayView[String], A)?,
  parsing_project_file : Ref[Bool],
  proj : Project[A],
  args : ArrayView[String],
) -> Project[A] raise {
  let mut proj = proj
  let mut args = args
  let sourced = (x : String) => Sourced::{
    thing: x,
    source: if parsing_project_file.val {
      ProjectFile
    } else {
      CmdLine
    },
  }
  let sourced_path = (x : ProjPath) => Sourced::{
    thing: x,
    source: if parsing_project_file.val {
      ProjectFile
    } else {
      CmdLine
    },
  }
  let sourced_pair = (x : (ProjPath, String)) => Sourced::{
    thing: x,
    source: if parsing_project_file.val {
      ProjectFile
    } else {
      CmdLine
    },
  }
  let error = (s : String) => ProjectFileError::ParsingError(s)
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
          q_includes: [
            ..proj.q_includes,
            sourced_pair((pcl_mk_path(orig_dir, d), lp)),
          ],
        }
        args = r
      }
      ["-I", d, .. r] => {
        proj = {
          ..proj,
          ml_includes: [
            ..proj.ml_includes,
            sourced_path(pcl_mk_path(orig_dir, d)),
          ],
        }
        args = r
      }
      ["-R", d, lp, .. r] => {
        let lp = if lp == "Coq" { "Corelib" } else { lp }
        // -R Coq ... is only used by Dune in conjunction with the -boot
        // option. The above line should be removed once we require an
        // updated version of Dune.
        proj = {
          ..proj,
          r_includes: [
            ..proj.r_includes,
            sourced_pair((pcl_mk_path(orig_dir, d), lp)),
          ],
        }
        args = r
      }
      ["-package", p, .. r] => {
        proj = { ..proj, packages: [p, ..proj.packages], }
        args = r
      }
      ["-native-compiler", flag, .. r] => {
        proj = parse_native(warning_fn, proj, flag)
        args = r
      }
      ["-f", file, .. r] => {
        if parsing_project_file.val {
          raise error(
            "Invalid option -f in project file " + proj.project_file.unwrap(),
          )
        }
        let file = remove_path_dot(correct_path(file, orig_dir))
        match proj.project_file {
          None => ()
          Some(_) => warning_fn("Multiple project files are deprecated.")
        }
        parsing_project_file.val = true
        let r2 = project_parse(file) catch {
          UnableToOpenProjectFile(msg) => raise error(msg)
          e => raise e
        }
        let p = pcl_aux(
          warning_fn,
          orig_dir,
          parse_extra,
          parsing_project_file,
          { ..proj, project_file: Some(file), },
          r2[:],
        )
        parsing_project_file.val = false
        proj = p
        args = r
      }
      ["-o", file, .. r] => {
        if parsing_project_file.val {
          raise error(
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
        proj = {
          ..proj,
          defs: [
            ..proj.defs,
            Sourced::{ thing: (v, def), source: sourced(v).source, },
          ],
        }
        args = r
      }
      ["-arg", a, .. r] => {
        proj = {
          ..proj,
          extra_args: [..proj.extra_args, ..process_extra_args(a).map(sourced)],
        }
        args = r
      }
      [f, .. r] if @clib.CString::is_prefix("-", f) =>
        match parse_extra(f, r, proj.extra_data) {
          None => raise error("Unknown option " + f)
          Some((r, extra_data)) => {
            proj = { ..proj, extra_data, }
            args = r
          }
        }
      [f, .. r] => {
        let abs_f = correct_path(f, orig_dir)
        let ext = filename_extension(abs_f)
        proj = match ext {
          ".v" | ".ml" | ".mli" | ".mlg" | ".mllib" | ".mlpack" => {
            check_filename(f)
            { ..proj, files: [sourced(abs_f), ..proj.files], }
          }
          ".ml4" => {
            let msg = "camlp5 macro files not supported anymore, please port " +
              abs_f +
              " to coqpp"
            raise error(msg)
          }
          _ =>
            if @clib.CString::is_prefix(
                "META.",
                @boot.Filename::basename(abs_f),
              ) {
              if proj.meta_file == Absent {
                { ..proj, meta_file: Present(abs_f), }
              } else {
                raise error("only one META.package file can be specified")
              }
            } else if ext == "" && !@clib.CString::is_prefix("-", f) {
              check_filename(f) // consider it a directory
              { ..proj, files: [sourced(abs_f), ..proj.files], }
            } else {
              raise error("Unknown option " + f)
            }
        }
        args = r
      }
    }
  }
  panic()
}

// API

///|
/// [cmdline_args_to_project ~warning_fn ~curdir ~parse_extra extra args]
fn[A] cmdline_args_to_project(
  warning_fn~ : (String) -> Unit raise,
  curdir~ : String,
  parse_extra~ : (String, ArrayView[String], A) -> (ArrayView[String], A)?,
  extra : A,
  args : Array[String],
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
/// [read_project_file ~warning_fn f]
fn read_project_file(
  warning_fn~ : (String) -> Unit raise,
  f : String,
) -> Project[Unit] raise {
  process_cmd_line(
    warning_fn,
    @boot.Filename::dirname(f),
    (_, _, _) => None,
    mk_project(Some(f), None, None, ()),
    project_parse(f),
  )
}

///|
/// [all_files { files }]
fn[A] all_files(p : Project[A]) -> Array[Sourced[String]] {
  p.files
}
