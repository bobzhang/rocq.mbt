// Port of tools/coqdoc/cmdArgs.ml (+ cmdArgs.mli): command-line argument
// parsing.
//
// Deviations:
// - [Arg] is ocaml_arg.mbt; the arguments are converted to byte strings
//   (bytes_io.mbt) before parsing.
// - [Sys.getcwd]/[Sys.chdir] are [@sysio.getcwd]/[@sysio.chdir] (their
//   [Sys_error] escapes, as upstream).
// - [Unicode.ident_refutation] is [@clib.Unicode::ident_refutation] on the
//   decoded file name.
// - [Rocq_package.resolve] is [@sysinit.RocqPackage::resolve] (which only
//   knows the packages declared to it: there are no findlib META files).
// - [Filename.chop_extension] raises [@clib.InvalidArgument] (uncaught by
//   [Arg], as upstream).

///|
fn cmd_banner() -> Unit {
  eprint("This is rocq doc version " + bs(@boot.coq_config.version) + "\n")
}

///|
/// [normalize_path p]: uses the Unix subsystem to normalize a physical
/// path (relative or absolute) and get rid of symbolic links, relative
/// links (like ./ or ../ in the middle of the path).
fn normalize_path(p : String) -> String raise {
  let orig = sys_getcwd()
  sys_chdir(p)
  let res = sys_getcwd()
  sys_chdir(orig)
  res
}

///|
fn normalize_filename(f : String) -> (String, String) raise {
  let basename = @boot.Filename::basename(f)
  let dirname = @boot.Filename::dirname(f)
  (normalize_path(dirname), basename)
}

///|
/// [name_of_path p name dirname suffix], [None] for [Not_found].
fn name_of_path(
  p : String,
  name : String,
  dirname : String,
  suffix : Array[String],
) -> String? {
  if p == dirname {
    let l = if name == "" { suffix } else { [name] + suffix }
    Some(l.join("."))
  } else {
    let subdir = @boot.Filename::dirname(dirname)
    if subdir == dirname {
      None
    } else {
      name_of_path(
        p,
        name,
        subdir,
        [@boot.Filename::basename(dirname)] + suffix,
      )
    }
  }
}

///|
fn coq_module(filename : String) -> String raise {
  let bfname = @boot.Filename::chop_extension(filename)
  let (dirname, fname) = normalize_filename(bfname)
  match @clib.Unicode::ident_refutation(unbs(fname)) {
    Some(_) => raise ArgBad("Not a valid filename: " + fname)
    None => ()
  }
  // Follow coqc: if in scope of -R, substitute logical name, otherwise,
  // keep only base name
  for pn in prefs.val.paths {
    let (p, name) = pn
    match name_of_path(p, name, dirname, [fname]) {
      Some(r) => return r
      None => ()
    }
  }
  fname
}

///|
fn what_file(f : String) -> FileT raise {
  check_if_file_exists(f)
  if @boot.Filename::check_suffix(f, ".v") ||
    @boot.Filename::check_suffix(f, ".g") {
    VernacFile(f, coq_module(f))
  } else if @boot.Filename::check_suffix(f, ".tex") {
    LatexFile(f)
  } else {
    raise ArgBad("Expected a .v, .g, or .tex file: " + f)
  }
}

///|
fn arg_set(f : (Prefs) -> Prefs) -> ArgSpec {
  ArgUnit(() => prefs.val = f(prefs.val))
}

///|
fn arg_string(f : (Prefs, String) -> Prefs raise) -> ArgSpec {
  ArgString(s => prefs.val = f(prefs.val, s))
}

///|
fn arg_file(f : (Prefs, String) -> Prefs raise) -> ArgSpec {
  ArgString(s => {
    check_if_file_exists(s)
    prefs.val = f(prefs.val, s)
  })
}

///|
fn arg_int(f : (Prefs, Int32) -> Prefs) -> ArgSpec {
  ArgInt(d => prefs.val = f(prefs.val, d))
}

///|
let cmd_argv : Ref[Array[String]] = Ref([])

///|
fn arg_path(f : (Prefs, (String, String)) -> Prefs) -> ArgSpec {
  ArgString(s => {
    let current = arg_current
    if cmd_argv.val.length() < current.val + 3 ||
      cmd_argv.val[current.val + 2].has_prefix("-") {
      raise ArgBad("Two arguments expected: <dir> and <name>")
    } else {
      current.val = current.val + 1
      let p = normalize_path(s)
      prefs.val = f(prefs.val, (p, cmd_argv.val[current.val + 1]))
    }
  })
}

///|
fn arg_url_path(f : (String, String) -> Unit) -> ArgSpec {
  ArgString(s => {
    let current = arg_current
    if cmd_argv.val.length() < current.val + 3 ||
      cmd_argv.val[current.val + 2].has_prefix("-") {
      raise ArgBad("Two arguments expected: <url> and <path>")
    } else {
      current.val = current.val + 1
      f(s, cmd_argv.val[current.val + 1])
    }
  })
}

///|
fn with_files(p : Prefs, files : Array[FileT]) -> Prefs {
  { ..p, files, }
}

///|
fn args_options() -> Array[(String, ArgSpec, String)] {
  let wwwcorelib = bs(@boot.coq_config.wwwcorelib)
  // U+00A0 (UTF-8 encoded, as in cmdArgs.ml): not a separator for Arg.align
  let nbsp = bs("\u{00a0}")
  let latin1 = {
    charset: "iso-8859-1",
    inputenc: "latin1",
    latin1: true,
    utf8: false,
  }
  let utf8 = { charset: "utf-8", inputenc: "utf8x", latin1: false, utf8: true, }
  fn out_file(p : Prefs, f : String) -> Prefs {
    {
      ..p,
      out_to: File(@boot.Filename::basename(f)),
      output_dir: @boot.Filename::dirname(f),
    }
  }

  fn files_from(p : Prefs, f : String) -> Prefs raise {
    with_files(p, files_from_file(f).map(what_file) + prefs.val.files)
  }

  arg_align([
    (
      "--html",
      arg_set(p => { ..p, targetlang: HTML, }),
      " Produce a HTML document (default)",
    ),
    (
      "--latex",
      arg_set(p => { ..p, targetlang: LaTeX, }),
      " Produce a LaTeX document",
    ),
    (
      "--texmacs",
      arg_set(p => { ..p, targetlang: TeXmacs, }),
      " Produce a TeXmacs document",
    ),
    (
      "--alectryon",
      arg_set(p => { ..p, targetlang: AlectryonMarkdown, }),
      " Produce a Markdown document for Alectryon",
    ),
    (
      "--raw",
      arg_set(p => { ..p, targetlang: Raw, }),
      " Produce a text document",
    ),
    (
      "--dvi",
      arg_set(p => {
        ..p,
        targetlang: LaTeX,
        compile_targets: [Dvi] + prefs.val.compile_targets,
      }),
      " Output the DVI",
    ),
    (
      "--ps",
      arg_set(p => {
        ..p,
        targetlang: LaTeX,
        compile_targets: [Ps] + prefs.val.compile_targets,
      }),
      " Output the PostScript",
    ),
    (
      "--pdf",
      arg_set(p => {
        ..p,
        targetlang: LaTeX,
        compile_targets: [Pdf] + prefs.val.compile_targets,
      }),
      " Output the Pdf",
    ),
    (
      "--stdout",
      arg_set(p => { ..p, out_to: StdOut, }),
      " Write output to stdout",
    ),
    (
      "-o",
      arg_string((p, f) => out_file(p, f)),
      "<file> Write output to file <file>",
    ),
    (
      "--output",
      arg_string((p, f) => out_file(p, f)),
      "<file> Write output to file <file>",
    ),
    (
      "-d",
      arg_string((p, f) => { ..p, output_dir: f, }),
      "<dir> Output files into directory <dir>",
    ),
    (
      "--directory",
      arg_string((p, f) => { ..p, output_dir: f, }),
      "<dir> Output files into directory <dir>",
    ),
    ("-g", arg_set(p => { ..p, gallina: true, }), " Skip proofs (gallina)"),
    ("--gallina", arg_set(p => { ..p, gallina: true, }), " Skip proofs"),
    ("-s", arg_set(p => { ..p, short: true, }), " No titles for files (short)"),
    ("--short", arg_set(p => { ..p, short: true, }), " No titles for files"),
    (
      "-l",
      arg_set(p => { ..p, gallina: true, light: true, }),
      " Light mode (only defs and statements)",
    ),
    (
      "--light",
      arg_set(p => { ..p, gallina: true, light: true, }),
      " Light mode (only defs and statements)",
    ),
    (
      "-t",
      arg_string((p, s) => { ..p, title: s, }),
      "<string> Give a title to the document",
    ),
    (
      "--title",
      arg_string((p, s) => { ..p, title: s, }),
      "<string> Give a title to the document",
    ),
    (
      "--body-only",
      arg_set(p => { ..p, header_trailer: false, }),
      " Suppress LaTeX/HTML header and trailer",
    ),
    (
      "--no-preamble",
      arg_set(p => { ..p, header_trailer: false, }),
      " Suppress LaTeX/HTML header and trailer",
    ),
    (
      "--with-header",
      arg_file((p, f) => { ..p, header_trailer: true, header_file: Some(f), }),
      "<file> Prepend <file> as html header",
    ),
    (
      "--with-footer",
      arg_file((p, f) => { ..p, header_trailer: true, footer_file: Some(f), }),
      "<file> append <file> as html footer",
    ),
    (
      "--no-index",
      arg_set(p => { ..p, index: false, }),
      " Do not output the index",
    ),
    (
      "--binder-index",
      arg_set(p => { ..p, binder_index: true, }),
      " Include variable binders in index",
    ),
    (
      "--multi-index",
      arg_set(p => { ..p, multi_index: true, }),
      " Index split in multiple files",
    ),
    (
      "--index",
      arg_string((p, s) => { ..p, index_name: s, }),
      "<string> Set index name to <string> (default is index)",
    ),
    ("--toc", arg_set(p => { ..p, toc: true, }), " Output a table of contents"),
    (
      "--table-of-contents",
      arg_set(p => { ..p, toc: true, }),
      " Output a table of contents",
    ),
    (
      "--vernac-file",
      arg_file((p, f) => {
        with_files(p, [VernacFile(f, coq_module(f))] + prefs.val.files)
      }),
      "<file> consider <file> as a .v file",
    ),
    (
      "--tex-file",
      arg_file((p, f) => with_files(p, [LatexFile(f)] + prefs.val.files)),
      "<file> Consider <file> as a .tex file",
    ),
    (
      "-p",
      ArgString(f => out_push_in_preamble(f)),
      "<string> Insert <string> in LaTeX preamble",
    ),
    (
      "--preamble",
      ArgString(f => out_push_in_preamble(f)),
      "<string> Insert <string> in LaTeX preamble",
    ),
    (
      "--files-from",
      arg_file(files_from),
      "<file> Read file names to process in <file>",
    ),
    (
      "--files",
      arg_file(files_from),
      "<file> Read file names to process in <file>",
    ),
    (
      "--glob-from",
      arg_file((p, f) => { ..p, glob_source: GlobFile(f), }),
      "<file> Read globalization information from <file>",
    ),
    (
      "--no-glob",
      arg_set(p => { ..p, glob_source: NoGlob, }),
      " Don't use any globalization information (no links will be inserted at identifiers)",
    ),
    ("-q", arg_set(p => { ..p, quiet: true, }), " Quiet mode (default)"),
    ("--quiet", arg_set(p => { ..p, quiet: true, }), " Quiet mode (default)"),
    ("--verbose", arg_set(p => { ..p, quiet: false, }), " Verbose mode"),
    (
      "--no-externals",
      arg_set(p => { ..p, externals: false, }),
      " No links to Rocq standard library",
    ),
    (
      "--external",
      arg_url_path((url, lp) => add_external_library(lp, url)),
      "<url>" + nbsp + "<d> " + nbsp + "Set URL for external library <d>",
    ),
    (
      "--corelib_url",
      arg_string((p, u) => { ..p, corelib_url: u, }),
      "<url> Set URL for Rocq standard library (default: " + wwwcorelib + ")",
    ),
    (
      "--coqlib_url",
      arg_string((p, u) => { ..p, corelib_url: u, }),
      "<url> Set URL for Rocq standard library (default: " +
      wwwcorelib +
      ") (deprecated, use --corelib_url)",
    ),
    (
      "--coqlib",
      arg_string((p, d) => { ..p, coqlib: Some(d), }),
      "<dir> Set the path where Rocq files are installed",
    ),
    (
      "-R",
      arg_path((p, l) => { ..p, paths: [l] + prefs.val.paths, }),
      "<dir>" + nbsp + "<coqdir> " + nbsp + "Map physical dir to Rocq dir",
    ),
    (
      "-Q",
      arg_path((p, l) => { ..p, paths: [l] + prefs.val.paths, }),
      "<dir>" + nbsp + "<coqdir> " + nbsp + "Map physical dir to Rocq dir",
    ),
    (
      "-package",
      arg_string((p, s) => { ..p, packages: [s] + prefs.val.packages, }),
      "<pkg> " + nbsp + "Add mapping for the given package and its dependencies",
    ),
    (
      "--latin1",
      arg_set(p => { ..p, encoding: latin1, }),
      " Set ISO-8859-1 mode",
    ),
    ("--utf8", arg_set(p => { ..p, encoding: utf8, }), " Set UTF-8 mode"),
    (
      "--charset",
      arg_string((p, s) => {
        ..p,
        encoding: { ..prefs.val.encoding, charset: s, },
      }),
      "<string> Set HTML charset",
    ),
    (
      "--inputenc",
      arg_string((p, s) => {
        ..p,
        encoding: { ..prefs.val.encoding, inputenc: s, },
      }),
      "<string> Set LaTeX input encoding",
    ),
    (
      "--interpolate",
      arg_set(p => { ..p, interpolate: true, }),
      " Try to typeset identifiers in comments using definitions in the same module",
    ),
    (
      "--raw-comments",
      arg_set(p => { ..p, raw_comments: true, }),
      " Raw comments",
    ),
    (
      "--parse-comments",
      arg_set(p => { ..p, parse_comments: true, }),
      " Parse regular comments",
    ),
    (
      "--plain-comments",
      arg_set(p => { ..p, plain_comments: true, }),
      " Consider comments as non-literate text",
    ),
    (
      "--toc-depth",
      arg_int((p, d) => { ..p, toc_depth: Some(d), }),
      "<int> Don't include TOC entries for sections below level <int>",
    ),
    (
      "--no-lib-name",
      arg_set(p => { ..p, lib_name: "", }),
      " Don't display \"Library\" before library names in the toc",
    ),
    (
      "--lib-name",
      arg_string((p, s) => { ..p, lib_name: s, }),
      "<string> Call top level toc entries <string> instead of \"Library\"",
    ),
    (
      "--lib-subtitles",
      arg_set(p => { ..p, lib_subtitles: true, }),
      " First line comments of the form (** * ModuleName : text *) will be interpreted as subtitles",
    ),
    (
      "--inline-notmono",
      arg_set(p => { ..p, inline_notmono: true, }),
      " Use a proportional width font for inline code (possibly with a different color)",
    ),
    ("--version", ArgUnit(() => cmd_banner()), " Display rocq doc version"),
  ])
}

///|
fn add_input_files(f : String) -> Unit raise {
  prefs.val = with_files(prefs.val, [what_file(f)] + prefs.val.files)
}

///|
let usage_msg : String = "rocq doc [options] <input file>...\nAvailable options are:"

///|
let single_hyphen_opts : Array[String] = [
  "-html", "-latex", "-texmacs", "-raw", "-dvi", "-ps", "-pdf", "-stdout", "-output",
  "-directory", "-gallina", "-short", "-light", "-title", "-body-only", "-no-preamble",
  "-with-header", "-with-footer", "-no-index", "-multi-index", "-index", "-toc",
  "-table-of-contents", "-vernac-file", "-tex-file", "-preamble", "-files-from",
  "-files", "-glob-from", "-no-glob", "-quiet", "-verbose", "-no-externals", "-external",
  "-coqlib_url", "-coqlib", "-latin1", "-utf8", "-charset", "-inputenc", "-interpolate",
  "-raw-comments", "-parse-comments", "-plain-comments", "-toc-depth", "-no-lib-name",
  "-lib-name", "-lib-subtitles", "-inline-notmono", "-version",
]

///|
let deprecated_mapper_opts : Array[(String, String)] = [
  ("-noindex", "--no-index"),
  ("-nopreamble", "--no-preamble"),
  ("-noexternals", "--no-externals"),
  ("-V", "--version"),
]

///|
fn translate_arg(s : String) -> String {
  if single_hyphen_opts.contains(s) {
    "-" + s
  } else {
    for e in deprecated_mapper_opts {
      if e.0 == s {
        return e.1
      }
    }
    s
  }
}

///|
/// [parse_args ~prog args]
fn parse_args(prog : String, args : Array[String]) -> Unit raise {
  // Deprecated options
  let new_argv = [prog] + args.map(translate_arg)
  cmd_argv.val = new_argv
  arg_current.val = 0
  arg_parse_argv(new_argv, args_options(), add_input_files, usage_msg) catch {
    ArgBad(s) => eprint(s)
    ArgHelp(s) => print_string(s)
    e => raise e
  }
  let pkgs = @sysinit.RocqPackage::resolve(
    @list.from_iter(prefs.val.packages.iter().map(unbs)),
  )
  for p in pkgs {
    let path = (normalize_path(bs(p.dir)), bs(p.logpath))
    prefs.val = { ..prefs.val, paths: [path] + prefs.val.paths, }
  }
}
