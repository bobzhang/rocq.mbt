///|
test "sysio: getcwd, temp_file, command" {
  let cwd = @sysio.getcwd()
  assert_true(cwd.has_prefix("/"))
  let f = @sysio.temp_file("sysio", ".txt")
  assert_true(f.has_suffix(".txt"))
  assert_eq(@sysio.command("test -f " + f), 0)
  assert_eq(@sysio.command("rm " + f + " && test -f " + f), 1)
  let r = try {
    @sysio.chdir("/nonexistent-dir-sysio")
    false
  } catch {
    _ => true
  }
  assert_true(r)
}

///|
test "sysio: read_file errors are OCaml's Sys_error" {
  let f = @sysio.temp_file("sysio_read", ".txt")
  let dir = f + ".d"
  defer ignore(
    @sysio.command("chmod 755 '" + dir + "'; rm -rf '" + f + "' '" + dir + "'"),
  )
  assert_eq(
    @sysio.command(
      "printf 'a\\377b' > '" +
      f +
      "' && mkdir -p '" +
      dir +
      "/sub' && chmod 000 '" +
      dir +
      "/sub'",
    ),
    0,
  )
  // the bytes are read as they are (not UTF-8)
  assert_eq(@sysio.read_file(f), b"a\xffb")
  let err = (p : String) => {
    let r = try @sysio.read_file(p) catch {
      OpenError(m) => "open: " + m
      InputError(m) => "input: " + m
    } noraise {
      _ => "ok"
    }
    r.replace_all(old=f, new="F")
  }
  inspect(
    err(f + ".missing"),
    content="open: F.missing: No such file or directory",
  )
  inspect(err(f + "/x"), content="open: F/x: Not a directory")
  // open_in succeeds on a directory, input fails
  inspect(err(dir), content="input: Is a directory")
  // an unreadable directory (not when running as root)
  if @sysio.command("test -r '" + dir + "/sub'") != 0 {
    inspect(err(dir + "/sub"), content="open: F.d/sub: Permission denied")
    inspect(err(dir + "/sub/x"), content="open: F.d/sub/x: Permission denied")
  }
  let r = try @sysio.read_file_sys(f + ".missing") catch {
    @sysio.SysError(m) => m.replace_all(old=f, new="F")
  } noraise {
    _ => "ok"
  }
  inspect(r, content="F.missing: No such file or directory")
}
