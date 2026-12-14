// Port of tools/coqdoc/common.ml (+ common.mli): the types, the
// preferences set by the command line, the output channel.
//
// Deviations:
// - Strings are byte strings (bytes_io.mbt). OCaml lists of the
//   preferences ([files], [paths], [packages], [compile_targets]) are
//   arrays in the same order (head first).
// - [out_channel] is an [OutChannel] (bytes_io.mbt); [exit] is
//   [@boot.exit].

///|
#derive(Eq)
priv enum TargetLanguage {
  LaTeX
  HTML
  TeXmacs
  AlectryonMarkdown
  Raw
}

///|
#derive(Eq)
priv enum OutputT {
  StdOut
  MultFiles
  File(String)
}

///|
/// [Vernac_file (f, m)] / [Latex_file f]
#derive(Eq)
priv enum FileT {
  VernacFile(String, String)
  LatexFile(String)
}

///|
#derive(Eq)
priv enum GlobSourceT {
  NoGlob
  DotGlob
  GlobFile(String)
}

///|
priv struct EncodingT {
  charset : String
  inputenc : String
  latin1 : Bool
  utf8 : Bool
}

///|
#derive(Eq)
priv enum OType {
  Dvi
  Ps
  Pdf
}

///|
/// [Common.t]
priv struct Prefs {
  targetlang : TargetLanguage
  coqlib : String?
  compile_targets : Array[OType]
  out_to : OutputT
  output_dir : String
  gallina : Bool
  short : Bool
  light : Bool
  title : String
  header_trailer : Bool
  header_file : String?
  footer_file : String?
  index : Bool
  binder_index : Bool
  multi_index : Bool
  index_name : String
  toc : Bool
  files : Array[FileT]
  glob_source : GlobSourceT
  quiet : Bool
  externals : Bool
  corelib_url : String
  paths : Array[(String, String)]
  packages : Array[String]
  encoding : EncodingT
  interpolate : Bool
  raw_comments : Bool
  parse_comments : Bool
  plain_comments : Bool
  toc_depth : Int?
  lib_name : String
  lib_subtitles : Bool
  inline_notmono : Bool
}

///|
/// [Common.default]
fn default_prefs() -> Prefs {
  {
    targetlang: HTML,
    coqlib: None,
    compile_targets: [],
    out_to: MultFiles,
    output_dir: "",
    gallina: false,
    short: false,
    light: false,
    title: "",
    header_trailer: true,
    header_file: None,
    footer_file: None,
    index: true,
    multi_index: false,
    index_name: "index",
    binder_index: false,
    toc: false,
    files: [],
    glob_source: DotGlob,
    quiet: true,
    externals: true,
    corelib_url: bs(@boot.coq_config.wwwcorelib),
    paths: [],
    packages: [],
    encoding: { charset: "iso-8859-1", inputenc: "", latin1: false, utf8: false },
    interpolate: false,
    raw_comments: false,
    parse_comments: false,
    plain_comments: false,
    toc_depth: None,
    lib_name: "Library",
    lib_subtitles: false,
    inline_notmono: false,
  }
}

///|
let prefs : Ref[Prefs] = Ref(default_prefs())

///|
let page_title : Ref[String] = Ref("")

///|
let out_channel : Ref[OutChannel] = Ref(stdout_chan)

///|
/// [Common.(/)]
fn slash(a : String, b : String) -> String {
  @boot.Filename::concat(a, b)
}

///|
/// [Common.coqdoc_out f]
fn coqdoc_out(f : String) -> String {
  if prefs.val.output_dir != "" && @boot.Filename::is_relative(f) {
    if !sys_file_exists(prefs.val.output_dir) {
      eprint("No such directory: " + prefs.val.output_dir + "\n")
      @boot.exit(1)
    } else {
      slash(prefs.val.output_dir, f)
    }
  } else {
    f
  }
}

///|
/// [Common.open_out_file f]
fn open_out_file(f : String) -> Unit {
  out_channel.val = open_out(coqdoc_out(f)) catch {
    @sysio.SysError(s) => {
      eprint(s + "\n")
      @boot.exit(1)
    }
  }
}

///|
/// [Common.close_out_file ()]
fn close_out_file() -> Unit {
  out_channel.val.close()
}
