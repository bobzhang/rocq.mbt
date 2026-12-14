///|
/// A new empty temporary directory.
fn temp_dir() -> String raise {
  let d = @sysio.temp_file("rocqwc", ".d")
  @fs.remove_file(d)
  @fs.create_dir(d)
  d
}

///|
/// Run [main args] with fresh options and counters, returning the standard
/// output and error.
fn run(args : Array[String], stdin? : Bytes) -> (String, String) raise {
  spec_only.val = false
  proof_only.val = false
  percentage.val = false
  skip_header.val = true
  tslines.val = 0
  tplines.val = 0
  tdlines.val = 0
  let out = StringBuilder()
  let err = StringBuilder()
  wc_out.val = s => out.write_string(s)
  wc_err.val = s => err.write_string(s)
  wc_flush.val = () => ()
  match stdin {
    None => rocqwc_main(args)
    Some(b) => {
      // [main []] reads the standard input: run its two steps directly
      ignore(parse(args[:]))
      if !(spec_only.val || proof_only.val) {
        printf("     spec    proof comments\n")
      }
      process_channel(b)
      print_file(None)
    }
  }
  wc_out.val = @sysio.print_string
  wc_err.val = @sysio.prerr_string
  wc_flush.val = @sysio.flush_stdout
  (out.to_string(), err.to_string())
}

///|
fn write_file(path : String, contents : String) -> Unit raise {
  @fs.write_bytes_to_file(path, @utf8.encode(contents))
}

///|
test "rocq wc: test-suite/coqwc" {
  let dir = temp_dir()
  @fs.create_dir(dir + "/coqwc")
  for case in upstream_cases {
    let (name, v, expected) = case
    let f = dir + "/coqwc/" + name + ".v"
    write_file(f, v)
    let (out, err) = run([f])
    // the test suite runs [rocq wc coqwc/NAME.v] in test-suite/
    let out = out.replace_all(old=dir + "/", new="")
    assert_eq(err, "")
    assert_eq(out, expected)
  }
}

///|
test "rocq wc: several files, options, errors" {
  let dir = temp_dir()
  let a = dir + "/a.v"
  let b = dir + "/b.v"
  write_file(
    a, "(* header *)\n\nLemma l : True.\nProof.\n  trivial. (* c *)\nQed.\n",
  )
  write_file(b, "Definition x := 0.\n(* one\n   two *)\n")
  let (out, err) = run([a, b])
  assert_eq(err, "")
  assert_eq(
    out,
    "     spec    proof comments\n" +
    "        1        3        1 " +
    a +
    "\n" +
    "        1        0        2 " +
    b +
    "\n" +
    "        2        3        3 total\n",
  )
  // -e: do not skip the header comment
  let (out, _) = run(["-e", a])
  assert_eq(
    out,
    "     spec    proof comments\n        1        3        2 " + a + "\n",
  )
  // -p, -s, -r
  let (out, _) = run(["-p", b])
  assert_eq(
    out,
    "     spec    proof comments\n        1        0        2 " + b + " (66%)\n",
  )
  let (out, _) = run(["-s", b])
  assert_eq(out, "        1 " + b + "\n")
  let (out, _) = run(["-s", "-r", "-p", a])
  assert_eq(out, "        3 " + a + " (20%)\n")
  // errors: the file is skipped, the totals do not count it
  let missing = dir + "/missing.v"
  let (out, err) = run([missing, b])
  assert_eq(
    out,
    "     spec    proof comments\n        1        0        2 " +
    b +
    "\n        1        0        2 total\n",
  )
  assert_eq(
    err,
    "rocq wc: " + missing + ": " + missing + ": No such file or directory\n",
  )
  let (_, err) = run([dir])
  assert_eq(err, "rocq wc: " + dir + ": Is a directory\n")
  // [open_in]'s own errors: not a directory, permission denied
  let (_, err) = run([b + "/x.v"])
  assert_eq(err, "rocq wc: " + b + "/x.v: " + b + "/x.v: Not a directory\n")
  let locked = dir + "/locked"
  @fs.create_dir(locked)
  ignore(@sysio.command("chmod 000 '" + locked + "'"))
  if @sysio.command("test -r '" + locked + "'") != 0 {
    let (_, err) = run([locked])
    assert_eq(
      err,
      "rocq wc: " + locked + ": " + locked + ": Permission denied\n",
    )
  }
  ignore(@sysio.command("chmod 755 '" + locked + "'"))
}

///|
test "rocq wc: standard input" {
  let (out, err) = run(
    [],
    stdin=@utf8.encode("Goal True.\nProof.\nauto.\nQed.\n"),
  )
  assert_eq(err, "")
  assert_eq(out, "     spec    proof comments\n        1        3        0\n")
}

///|
/// The counts of a source (spec, proof, comments).
fn counts(src : String, header~ : Bool = true) -> (Int32, Int32, Int32) {
  skip_header.val = header
  process_channel(@utf8.encode(src))
  skip_header.val = true
  (slines.val, plines.val, dlines.val)
}

///|
test "rocq wc: lexer (ocamllex semantics)" {
  // a definition without body is followed by a proof
  assert_eq(counts("Definition f : nat.\nexact 0.\nDefined.\n"), (1, 2, 0))
  // [Instance] with a body
  assert_eq(counts("Instance i : C := {}.\nx.\n"), (2, 0, 0))
  // "Proof term." (proof_term); its [dot] consumes the newline, as does the
  // one of the statement: nothing is counted before the third newline
  assert_eq(counts("Lemma a : T.\nProof (fun x => x).\n"), (0, 0, 0))
  assert_eq(counts("Lemma a : T.\nProof (fun x => x).\nCheck a.\n"), (1, 1, 0))
  // "Proof." on the line of the statement
  assert_eq(counts("Lemma a : T. Proof.\nauto.\nQed.\n"), (1, 3, 0))
  // [dot] consumes the newline: the line of "Lemma ... ." is counted with the
  // next one only once
  assert_eq(counts("Goal True.\nProof using.\nQed.\n"), (1, 2, 0))
  // [proof_end] extends over newlines up to the next '.'
  assert_eq(counts("Goal True.\nauto.\nQed\n\n.\n"), (1, 2, 0))
  // stars "(**)" and "(***)" are not comments
  assert_eq(counts("(**) Definition x := 0. (***)\n", header=false), (1, 0, 0))
  // but [read_header] sees "(*" and skips the rest of the line
  assert_eq(counts("(**) Definition x := 0. (***)\n"), (0, 0, 0))
  // a character literal containing a newline does not count the newline
  assert_eq(counts("Definition c := '\n'.\n"), (1, 0, 0))
  // strings count their newlines, with escapes
  assert_eq(counts("Definition s := \"a\\\"\nb\n\".\n"), (3, 0, 0))
  // nested comments, and strings in comments
  assert_eq(
    counts("(* a (* b *)\n \"x\ny\" *) Definition y := 1.\n", header=false),
    (1, 0, 3),
  )
  // the header is skipped up to the first empty line or code
  assert_eq(counts("(* h *) junk\n(* c *)\n\nDefinition z := 0.\n"), (1, 0, 0))
  assert_eq(counts("  x.\n"), (1, 0, 0))
  // [Obligation N] and [Next Obligation] start proofs
  assert_eq(
    counts("Obligation 1.\nauto.\nQed.\nNext  Obligation.\nauto.\nQed.\n"),
    (2, 4, 0),
  )
  // keywords are matched inside identifiers (no word boundary)
  assert_eq(counts("Check myLemma.\nfoo.\nQed.\n"), (1, 2, 0))
  // end of file in the middle of a comment or string
  assert_eq(
    counts("Definition x := 0. (* unterminated\n", header=false),
    (1, 0, 1),
  )
  assert_eq(counts("Definition x := \"abc", header=false), (0, 0, 0))
}
