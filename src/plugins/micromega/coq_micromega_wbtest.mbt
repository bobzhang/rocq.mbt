// The certificates that the end-to-end tests (micromega_e2e_test.mbt) show
// in Rocq terms, checked against the extracted checker of micromega_core
// ([ZTautoChecker], an axiom in the prelude of those tests).

///|
fn cmw_atom(
  l : @micromega_core.Positive,
  op : @micromega_core.Op2,
  r : @micromega_core.Positive,
) -> @micromega_core.BFormula[@micromega_core.Formula[@micromega_core.Z]] {
  A(IsProp, { flhs: PEX(l), fop: op, frhs: PEX(r), }, Tt)
}

///|
fn cmw_impl(
  a : @micromega_core.BFormula[@micromega_core.Formula[@micromega_core.Z]],
  b : @micromega_core.BFormula[@micromega_core.Formula[@micromega_core.Z]],
) -> @micromega_core.BFormula[@micromega_core.Formula[@micromega_core.Z]] {
  IMPL(IsProp, a, None, b)
}

///|
/// "the reified goal": x2 <= x1 -> x1 <= x2 -> x1 = x2 with no witness
/// (the clauses are refuted by the CNF conversion itself).
test "e2e certificates: antisymmetry needs no witness" {
  let ff = cmw_impl(
    cmw_atom(XO(XH), OpLe, XH),
    cmw_impl(cmw_atom(XH, OpLe, XO(XH)), cmw_atom(XH, OpEq, XO(XH))),
  )
  assert_true(@micromega_core.z_tauto_checker(ff, @list.List([])))
  // a goal that does not hold is not accepted without a witness
  let ff2 = cmw_impl(
    cmw_atom(XO(XH), OpLe, XH),
    cmw_impl(cmw_atom(XH, OpLe, XO(XH)), cmw_atom(XH, OpLt, XO(XH))),
  )
  assert_false(@micromega_core.z_tauto_checker(ff2, @list.List([])))
}

///|
/// "the witness generators": x1 <= x2 -> x2 <= x3 -> x1 <= x3 with the
/// witness printed by [wlia].
test "e2e certificates: the witness of wlia" {
  let ff = cmw_impl(
    cmw_atom(XH, OpLe, XO(XH)),
    cmw_impl(cmw_atom(XO(XH), OpLe, XI(XH)), cmw_atom(XH, OpLe, XI(XH))),
  )
  let w : @micromega_core.ZArithProof = RatProof(
    PsatzAdd(PsatzIn(S(S(O))), PsatzAdd(PsatzIn(S(O)), PsatzIn(O))),
    DoneProof,
  )
  assert_true(@micromega_core.z_tauto_checker(ff, @list.List([w])))
  assert_false(@micromega_core.z_tauto_checker(ff, @list.List([])))
}

///|
/// Persistent caches: a corrupted record length close to the [Int] max
/// value must not overflow the bound checks ([open_in] rejects the table
/// and starts a new file; [find] skips the record).
test "persistent cache: corrupted record lengths" {
  let files : Map[String, Bytes] = Map([])
  let saved = pcache_fs.val
  defer {
    pcache_fs.val = saved
  }
  set_pcache_file_system({
    read: f => files.get(f).unwrap_or(b""),
    write: (f, b) => files[f] = b,
    append: (f, b) => {
      files[f] = Bytes::from_array([..files.get(f).unwrap_or(b""), ..b])
    },
    read_blob: (f, pos) => {
      let b = files.get(f).unwrap_or(b"")
      match pcache_read_int32(b, pos) {
        Some(len) if len >= 0 && len <= b.length() - pos - 4 =>
          Some(b[pos + 4:pos + 4 + len].to_owned())
        _ => None
      }
    },
  })
  let key : PCacheKey[Int32] = { equal: (x, y) => x == y, hash: x => x, }
  let header = [
    ..pcache_int32(@lib.obj_magic_number),
    ..pcache_int32(pcache_version),
  ]
  // [open_in]: hash 1, then a length of 0x7FFFFFF8 (pos + 8 + len wraps)
  files["c1"] = Bytes::from_array(
    [..header, ..pcache_int32(1), ..pcache_int32(0x7FFFFFF8)],
  )
  let t : PHashtable[Int32, Int32] = PHashtable::open_in("c1", key)
  assert_true(t.htbl.is_empty())
  assert_eq(files["c1"].length(), 8)
  // [find]: a valid table, whose record length is then corrupted
  let t : PHashtable[Int32, Int32] = PHashtable::open_in("c2", key)
  t.add(5, 50)
  let t : PHashtable[Int32, Int32] = PHashtable::open_in("c2", key)
  assert_eq(t.find(5), 50)
  let t : PHashtable[Int32, Int32] = PHashtable::open_in("c2", key)
  let b = files["c2"].to_array()
  let len = pcache_int32(0x7FFFFFFC)
  for i in 0..<4 {
    b[12 + i] = len[i]
  }
  files["c2"] = Bytes::from_array(b)
  let r = try t.find(5) catch {
    @clib.NotFound => "Not_found"
    e => raise e
  } noraise {
    _ => "found"
  }
  inspect(r, content="Not_found")
}
