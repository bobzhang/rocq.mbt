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

///|
test "sysio: read_dir" {
  let dir = @sysio.temp_file("sysio_dir", "")
  defer ignore(@sysio.command("rm -rf '" + dir + "'"))
  let sh = (cmd : String) => {
    assert_eq(@sysio.command("cd '" + dir + "' && " + cmd), 0)
  }
  assert_eq(@sysio.command("rm '" + dir + "' && mkdir '" + dir + "'"), 0)
  assert_eq(@sysio.read_dir(dir), [])
  sh("touch b.v .h 'é a.v' && mkdir d")
  let names = @sysio.read_dir(dir)
  names.sort()
  // shorter names first
  assert_eq(names, ["d", ".h", "b.v", "é a.v"])
  let err = (p : String) => {
    try @sysio.read_dir(p) catch {
      SysError(m) => m.replace_all(old=dir, new="D")
    } noraise {
      _ => "ok"
    }
  }
  inspect(err(dir + "/x"), content="D/x: No such file or directory")
  inspect(err(dir + "/b.v"), content="D/b.v: Not a directory")
  // files created while the directory is read
  sh(
    "{ i=0; while [ $i -lt 3000 ]; do : >\"file_$i.vo\"; i=$((i+1)); done; touch done; } >/dev/null 2>&1 &",
  )
  while true {
    let names = @sysio.read_dir(dir)
    for n in names {
      assert_true(
        n.has_prefix("file_") ||
        [".h", "b.v", "d", "é a.v", "done"].contains(n),
      )
    }
    if names.contains("done") {
      break
    }
  }
  assert_eq(@sysio.read_dir(dir).length(), 3005)
}
