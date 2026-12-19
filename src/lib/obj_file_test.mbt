// Robustness of ObjFile.open_in / get_segment: a truncated or corrupted
// .vo file is upstream's user error (corrupted file, bad magic or version
// number), never an abort or a misread.

///|
/// The message of the error raised by [f], or "ok".
fn oft_error(f : () -> Unit raise) -> String {
  try {
    f()
    "ok"
  } catch {
    @lib.UserError(_, pp) => @lib.string_of_ppcmds(pp)
    e => "unexpected error: " + @lib.string_of_ppcmds(@lib.CErrors::print(e))
  }
}

///|
fn oft_int32(buf : Array[Byte], n : Int32) -> Unit {
  buf.push((n >> 24).to_byte())
  buf.push((n >> 16).to_byte())
  buf.push((n >> 8).to_byte())
  buf.push(n.to_byte())
}

///|
fn oft_int64(buf : Array[Byte], n : Int64) -> Unit {
  for i in 0..<8 {
    buf.push((n >> (8 * (7 - i))).to_byte())
  }
}

///|
/// A file whose summary (at position 16, right after the header) is
/// [summary].
fn oft_file(summary : Array[Byte]) -> Bytes {
  let buf = []
  oft_int32(buf, @lib.obj_magic_number)
  oft_int32(buf, @lib.obj_vo_version)
  oft_int64(buf, 16L)
  for b in summary {
    buf.push(b)
  }
  Bytes::from_array(buf)
}

///|
/// A summary of one segment named "s".
fn oft_summary(nlen~ : Int32 = 1, spos : Int64, len : Int64) -> Array[Byte] {
  let buf = []
  oft_int32(buf, 1)
  oft_int32(buf, nlen)
  buf.push(b's')
  oft_int64(buf, spos)
  oft_int64(buf, len)
  for _ in 0..<16 {
    buf.push(b'\x00')
  }
  buf
}

///|
fn oft_open(data : Bytes) -> Unit raise {
  ignore(@lib.ObjFile::open_in(file="f.vo", data))
}

///|
test "ObjFile.open_in: malformed summaries are corrupted files" {
  let premature = "f.vo: premature end of file. Try to rebuild it."
  // a negative number of segments
  let buf = []
  oft_int32(buf, -1)
  inspect(oft_error(() => oft_open(oft_file(buf))) == premature, content="true")
  // a name length that overflows when added to the position
  inspect(
    oft_error(() => oft_open(oft_file(oft_summary(nlen=0x7FFFFFFF, 0L, 0L)))) ==
    premature,
    content="true",
  )
  inspect(
    oft_error(() => oft_open(oft_file(oft_summary(nlen=-1, 0L, 0L)))) ==
    premature,
    content="true",
  )
  // segment positions and lengths that overflow when added
  inspect(
    oft_error(() => oft_open(oft_file(oft_summary(0x7FFFFFFFFFFFFFF0L, 0L)))) ==
    premature,
    content="true",
  )
  inspect(
    oft_error(() => {
      oft_open(oft_file(oft_summary(0x4000000000000000L, 0x4000000000000000L)))
    }) ==
    premature,
    content="true",
  )
  inspect(
    oft_error(() => oft_open(oft_file(oft_summary(16L, -1L)))) == premature,
    content="true",
  )
  // a segment overlapping the header
  inspect(
    oft_error(() => oft_open(oft_file(oft_summary(0L, 0L)))) == premature,
    content="true",
  )
  // a summary position past the end, or negative
  let buf = []
  oft_int32(buf, @lib.obj_magic_number)
  oft_int32(buf, @lib.obj_vo_version)
  oft_int64(buf, 0x7FFFFFFFFFFFFFFFL)
  inspect(
    oft_error(() => oft_open(Bytes::from_array(buf))) == premature,
    content="true",
  )
  let buf = []
  oft_int32(buf, @lib.obj_magic_number)
  oft_int32(buf, @lib.obj_vo_version)
  oft_int64(buf, -8L)
  inspect(
    oft_error(() => oft_open(Bytes::from_array(buf))) == premature,
    content="true",
  )
  // (the version is read before the magic number is checked)
  inspect(oft_error(() => oft_open(b"Coq?")) == premature, content="true")
  // bad magic number: [BadMagicNumber], for [with_magic_number_check]
  let r = try {
    oft_open(b"Coq?\x00\x00\x00\x00")
    "ok"
  } catch {
    @lib.BadMagicNumber(..) => "bad magic number"
    _ => "other error"
  }
  inspect(r, content="bad magic number")
}

///|
test "ObjFile: every truncation and byte change of a file is an error or a valid read" {
  let out = @lib.ObjFile::open_out()
  ignore(out.marshal_out_segment("summary", b"abc"))
  ignore(out.marshal_out_segment("library", b"0123456789"))
  let data = out.contents()
  let read = (data : Bytes) => {
    @lib.ObjFile::with_magic_number_check(() => {
      let ch = @lib.ObjFile::open_in(file="f.vo", data)
      for s in ch.segments() {
        ignore(ch.get_segment(s.0))
      }
    })
  }
  inspect(oft_error(() => read(data)), content="ok")
  for i in 0..<data.length() {
    let msg = oft_error(() => read(data[0:i].to_owned()))
    assert_true(msg != "ok" && !msg.has_prefix("unexpected error"))
  }
  for i in 0..<data.length() {
    for x in [b'\x00', b'\x01', b'\x7f', b'\x80', b'\xff'] {
      if data[i] != x {
        let c = Bytes::makei(data.length(), j => {
          if j == i {
            x
          } else {
            data[j]
          }
        })
        let msg = oft_error(() => read(c))
        assert_true(!msg.has_prefix("unexpected error"))
      }
    }
  }
}

///|
test "ObjFile.with_magic_number_check looks through located errors" {
  let loc = @lib.Loc::make_loc(3, 7)
  inspect(
    oft_error(() => {
      @lib.ObjFile::with_magic_number_check(() => {
        raise @lib.LocatedError(
          loc,
          @lib.BadVersionNumber(filename="f.vo", actual=1, expected=2),
        )
      })
    }),
    content=(
      #|File f.vo has bad version number 1 (expected 2). It is corrupted or was
      #|compiled with another version of Rocq.
    ),
  )
}
