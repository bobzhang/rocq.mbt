// Port of tools/coqdoc/rocqdoc_main.ml (+ rocqdoc_main.mli; coqdoc.ml is
// only a [main]): the main program of [rocq doc].
//
// Deviations:
// - [copy_style_file]: coqdoc.css/coqdoc.sty are embedded
//   (style_files.mbt). Without [--coqlib], the embedded copy is written
//   (upstream asks [Boot.Env.init_with], which exits when no Rocq library
//   is installed, and copies the installed file); with [--coqlib d],
//   [Boot.Env.init_with ~coqlib:d] is called and the installed
//   [<tool coqdoc>/file] is copied when it exists, the embedded copy is
//   written otherwise (upstream exits with "cannot find coqdoc style
//   file").
// - The arguments are converted to byte strings; the buffered output
//   channels are flushed at the end of [main] and at exit ([at_exit]),
//   since OCaml's [exit] flushes them.
// - [Sys_error] is [@sysio.SysError].

///|
fn main_banner() -> Unit {
  eprint("This is coqdoc version " + bs(@boot.coq_config.version) + "\n")
}

///|
fn target_full_name(f : String) -> String {
  match prefs.val.targetlang {
    HTML => f + ".html"
    AlectryonMarkdown => f + ".myst"
    Raw => f + ".txt"
    LaTeX | TeXmacs => f + ".tex"
  }
}

///|
fn gen_one_file(l : Array[FileT]) -> Unit raise {
  let file = (f : FileT) => {
    match f {
      VernacFile(f, m) => {
        let sub = if prefs.val.lib_subtitles {
          detect_subtitle(f, m)
        } else {
          None
        }
        set_module(m, sub)
        coq_file(f, m)
      }
      LatexFile(_) => ()
    }
  }
  if prefs.val.header_trailer {
    out_header()
  }
  if prefs.val.toc {
    out_make_toc()
  }
  for f in l {
    file(f)
  }
  if prefs.val.index {
    out_make_index()
  }
  if prefs.val.header_trailer {
    out_trailer()
  }
}

///|
fn gen_mult_files(l : Array[FileT]) -> Unit raise {
  let file = (f : FileT) => {
    match f {
      VernacFile(f, m) => {
        let sub = if prefs.val.lib_subtitles {
          detect_subtitle(f, m)
        } else {
          None
        }
        let hf = target_full_name(m)
        set_module(m, sub)
        open_out_file(hf)
        if prefs.val.header_trailer {
          out_header()
        }
        coq_file(f, m)
        if prefs.val.header_trailer {
          out_trailer()
        }
        close_out_file()
      }
      LatexFile(_) => ()
    }
  }
  for f in l {
    file(f)
  }
  if prefs.val.index && prefs.val.targetlang == HTML {
    if prefs.val.multi_index {
      out_make_multi_index()
    }
    open_out_file(prefs.val.index_name + ".html")
    page_title.val = if prefs.val.title != "" {
      prefs.val.title
    } else {
      "Index"
    }
    if prefs.val.header_trailer {
      out_header()
    }
    out_make_index()
    if prefs.val.header_trailer {
      out_trailer()
    }
    close_out_file()
  }
  if prefs.val.toc && prefs.val.targetlang == HTML {
    open_out_file("toc.html")
    page_title.val = if prefs.val.title != "" {
      prefs.val.title
    } else {
      "Table of contents"
    }
    if prefs.val.header_trailer {
      out_header()
    }
    if prefs.val.title != "" {
      print_string("<h1>" + prefs.val.title + "</h1>\n")
    }
    out_make_toc()
    if prefs.val.header_trailer {
      out_trailer()
    }
    close_out_file()
  }
  // NB: for latex and texmacs, a separated toc or index is meaningless...
}

///|
fn read_glob_file(vfile : String?, f : String) -> Unit raise {
  read_glob(vfile, f) catch {
    @sysio.SysError(s) =>
      eprint("Warning: " + s + " (links will not be available)\n")
    e => raise e
  }
}

///|
fn read_glob_file_of(f : FileT) -> Unit raise {
  match f {
    VernacFile(f, _) =>
      read_glob_file(Some(f), @boot.Filename::chop_extension(f) + ".glob")
    LatexFile(_) => ()
  }
}

///|
fn index_module(f : FileT) -> Unit {
  match f {
    VernacFile(_, m) => add_module(m)
    LatexFile(_) => ()
  }
}

///|
/// Writes the embedded copy of the style file [file] to [dst].
fn write_embedded_style_file(file : String, dst : String) -> Unit {
  let contents = if file == "coqdoc.css" { coqdoc_css } else { coqdoc_sty }
  try {
    let cout = open_out(dst)
    cout.output_string(bs(contents))
    cout.close()
  } catch {
    @sysio.SysError(e) => {
      eprint(e + "\n")
      @boot.exit(1)
    }
  }
}

///|
fn copy_style_file(file : String) -> Unit raise {
  match prefs.val.coqlib {
    None => write_embedded_style_file(file, coqdoc_out(file))
    Some(d) => {
      // We give preference to coqlib in case it is overriden
      let env = @boot.Env::init_with(coqlib=Some(unbs(d)))
      let coqdoc = env.tool("coqdoc")
      let sty_file = coqdoc.relative(unbs(file))
      // (the destination after Boot.Env, as upstream)
      let dst = coqdoc_out(file)
      if sty_file.exists() {
        copy(bs(sty_file.to_string()), dst)
      } else {
        write_embedded_style_file(file, dst)
      }
    }
  }
}

///|
fn produce_document(l : Array[FileT]) -> Unit raise {
  if prefs.val.targetlang == HTML {
    copy_style_file("coqdoc.css")
  }
  if prefs.val.targetlang == LaTeX {
    copy_style_file("coqdoc.sty")
  }
  match prefs.val.glob_source {
    NoGlob => ()
    DotGlob =>
      for f in l {
        read_glob_file_of(f)
      }
    GlobFile(f) => read_glob_file(None, f)
  }
  for f in l {
    index_module(f)
  }
  match prefs.val.out_to {
    StdOut => {
      out_channel.val = stdout_chan
      gen_one_file(l)
    }
    File(f) => {
      open_out_file(f)
      gen_one_file(l)
      close_out_file()
    }
    MultFiles => gen_mult_files(l)
  }
}

///|
fn produce_output(fl : Array[FileT]) -> Unit raise {
  if prefs.val.compile_targets.length() == 0 {
    produce_document(fl)
  } else {
    let otypes = prefs.val.compile_targets
    latex_compile(otypes, produce_document, fl)
  }
}

///|
let at_exit_registered : Ref[Bool] = Ref(false)

///|
/// [Rocqdoc_main.main ~prog args] ([main] is reserved): [rocq doc]; [args] does not contain
/// the program name.
pub fn rocqdoc_main(prog~ : String, args : Array[String]) -> Unit raise {
  if !at_exit_registered.val {
    at_exit_registered.val = true
    @boot.at_exit(flush_all)
  }
  defer flush_all()
  parse_args(bs(prog), args.map(bs)) // Sets prefs
  let files = prefs.val.files.rev()
  init_coqlib_library()
  if !prefs.val.quiet {
    main_banner()
  }
  if files.length() > 0 {
    produce_output(files)
  }
}
