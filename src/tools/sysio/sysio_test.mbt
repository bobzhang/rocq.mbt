///|
test "sysio: getcwd, temp_file, command" {
  let cwd = @sysio.getcwd()
  assert_true(cwd.has_prefix("/"))
  let f = @sysio.temp_file("sysio", ".txt")
  assert_true(f.has_suffix(".txt"))
  assert_eq(@sysio.command("test -f " + f), 0)
  assert_eq(@sysio.command("rm " + f + " && test -f " + f), 1)
  let r = try { @sysio.chdir("/nonexistent-dir-sysio"); false } catch { _ => true }
  assert_true(r)
}
