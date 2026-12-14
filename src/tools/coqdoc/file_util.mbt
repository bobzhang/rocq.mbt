// Port of tools/coqdoc/fileUtil.ml (+ fileUtil.mli).
//
// Deviations: files are read whole (bytes_io.mbt); [exit] is [@boot.exit].

///|
/// [FileUtil.copy src dst] ([open_in src] is outside the handler: its
/// [Sys_error] escapes)
fn copy(src : String, dst : String) -> Unit raise @sysio.SysError {
  let cin = open_in(src)
  try {
    let cout = open_out(dst)
    cout.output_string(cin.data)
    cout.close()
  } catch {
    @sysio.SysError(e) => {
      eprint(e + "\n")
      @boot.exit(1)
    }
  }
}

///|
/// [FileUtil.check_if_file_exists f]
fn check_if_file_exists(f : String) -> Unit {
  if !sys_file_exists(f) {
    eprint("coqdoc: " + f + ": no such file\n")
    @boot.exit(1)
  }
}

///|
/// [FileUtil.files_from_file f]: the file names contained in the file
/// [f], separated by spaces, tabulations or newlines.
fn files_from_file(f : String) -> Array[String] {
  let files_from_channel = (ch : InChannel) => {
    let buf = StringBuilder()
    let l = []
    while true {
      let c = ch.input_char() catch { EndOfFile => break }
      match c {
        ' ' | '\t' | '\n' => {
          let s = buf.to_string()
          if s.length() > 0 {
            l.push(s)
          }
          buf.reset()
        }
        c => buf.write_char(c)
      }
    }
    l
  }
  try {
    check_if_file_exists(f)
    let ch = open_in(f)
    files_from_channel(ch)
  } catch {
    @sysio.SysError(s) => {
      eprint("coqdoc: cannot read from file " + f + " (" + s + ")\n")
      @boot.exit(1)
    }
  }
}
