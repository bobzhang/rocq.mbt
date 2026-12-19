// Port of tools/coqdoc/latexCompiler.ml (+ latexCompiler.mli): running
// LaTeX (and dvips) on the produced document.
//
// Deviations:
// - [Filename.temp_file] / [Sys.command] are [@sysio.temp_file] /
//   [@sysio.command]; [Sys.chdir]/[Sys.getcwd] as in cmd_args.mbt.
// - [cat] writes the file to the buffered standard output of
//   bytes_io.mbt; [exit] is [@boot.exit].
// - [produce_document] is passed as a closure.

///|
fn[A] locally(dir : String, f : (String) -> A raise, x : String) -> A raise {
  let cwd = sys_getcwd()
  try {
    sys_chdir(dir)
    let y = f(x)
    sys_chdir(cwd)
    y
  } catch {
    e => {
      sys_chdir(cwd)
      raise e
    }
  }
}

///|
fn clean_temp_files(basefile : String) -> Unit {
  let remove = (f : String) => sys_remove(f) catch { _ => () }
  remove(basefile + ".tex")
  remove(basefile + ".log")
  remove(basefile + ".aux")
  remove(basefile + ".toc")
  remove(basefile + ".dvi")
  remove(basefile + ".ps")
  remove(basefile + ".pdf")
  remove(basefile + ".haux")
  remove(basefile + ".html")
}

///|
fn clean_and_exit(file : String, res : Int32) -> Unit {
  clean_temp_files(file)
  @boot.exit(res)
}

///|
fn cat(file : String) -> Unit raise {
  let c = open_in(file)
  while true {
    let ch = c.input_char() catch { EndOfFile => break }
    print_string(ch.to_string())
  }
}

///|
/// [LatexCompiler.compile ~otypes ~produce_document fl]
fn latex_compile(
  otypes : Array[OType],
  produce_document : (Array[FileT]) -> Unit raise,
  fl : Array[FileT],
) -> Unit raise {
  let texfile = bs(@sysio.temp_file("coqdoc", ".tex"))
  let basefile = bsub(texfile, 0, texfile.length() - 4)
  let final_out_to = prefs.val.out_to
  prefs.val = { ..prefs.val, out_to: File(texfile), }
  prefs.val = { ..prefs.val, output_dir: @boot.Filename::dirname(texfile), }
  produce_document(fl)
  let latexexe = if otypes.contains(Pdf) { "pdflatex" } else { "latex" }
  let latexcmd = {
    let file = @boot.Filename::basename(texfile)
    let file = if prefs.val.quiet {
      "'\\nonstopmode\\input{" + file + "}'"
    } else {
      file
    }
    latexexe +
    " " +
    file +
    " && " +
    latexexe +
    " " +
    file +
    " 1>&2 " +
    (if prefs.val.quiet { "> /dev/null" } else { "" })
  }
  let res = locally(
    @boot.Filename::dirname(texfile),
    cmd => @sysio.command(unbs(cmd)),
    latexcmd,
  )
  if res != 0 {
    eprint("Couldn't run LaTeX successfully\n")
    clean_and_exit(basefile, res)
  }
  let dvifile = basefile + ".dvi"
  if otypes.contains(Dvi) {
    match final_out_to {
      MultFiles | StdOut => cat(dvifile)
      File(f) => copy(dvifile, f)
    }
  }
  let pdffile = basefile + ".pdf"
  if otypes.contains(Pdf) {
    match final_out_to {
      MultFiles | StdOut => cat(pdffile)
      File(f) => copy(pdffile, f)
    }
  }
  if otypes.contains(Ps) {
    let psfile = basefile + ".ps"
    let command = "dvips " +
      dvifile +
      " -o " +
      psfile +
      " " +
      (if prefs.val.quiet { "> /dev/null 2>&1" } else { "" })
    let res = @sysio.command(unbs(command))
    if res != 0 {
      eprint("Couldn't run dvips successfully\n")
      clean_and_exit(basefile, res)
    }
    match final_out_to {
      MultFiles | StdOut => cat(psfile)
      File(f) => copy(psfile, f)
    }
  }
  clean_temp_files(basefile)
}
