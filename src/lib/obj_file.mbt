// Port of lib/objFile.ml: the layout of compiled library files (.vo, .vos),
// and of the parts of lib/system.ml it uses (magic numbers, corrupted
// files).
//
// Layout (as upstream; integers big-endian):
//
//   -- string --       int32 length, then the bytes (UTF-8)
//   -- segment summary --
//     string           name
//     int64            absolute position
//     int64            length (without hash)
//     hash             MD5 (16 bytes)
//   -- segment --
//     ...              binary data
//     hash             MD5 (16 bytes)
//   -- summary --
//     int32            number of segment summaries, then the summaries
//                      (in name order, as CString.Map.iter)
//   -- vo --
//     int32            magic number ("Coq!")
//     int32            version
//     int64            absolute position of the summary
//     ...              segments
//     summary
//
// Deviations:
// - Core MoonBit has no file I/O: files are built and read as [Bytes]
//   ([ObjFileOut::contents], [ObjFile::open_in]); the caller (vernac's
//   Library, through its library store) writes and reads them.
// - The data of a segment is not OCaml's [Marshal] format but the
//   [@clib.VoCodec] encoding (src/clib/vo_codec.mbt). The version number is
//   therefore not [Coq_config.vo_version] but [obj_vo_version] (the magic
//   number is upstream's), so that a .vo file written by OCaml Rocq is
//   rejected with the "bad version number" error.
// - Reading a segment checks its MD5 against the data (upstream only
//   compares the two stored copies of the hash; a corrupted segment is then
//   detected by [Marshal]).

///|
/// [ObjFile.magic_number]: "Coq!".
pub let obj_magic_number : Int = 0x436F7121

///|
/// The version of the .vo format of this port: "MB" followed by the
/// revision of the format (incremented on each incompatible change of the
/// encoding of a stored type).
pub let obj_vo_version : Int = 0x4D420006

///|
/// [System.Bad_magic_number]
pub(all) suberror BadMagicNumber {
  BadMagicNumber(filename~ : String, actual~ : Int, expected~ : Int)
}

///|
/// [System.Bad_version_number]
pub(all) suberror BadVersionNumber {
  BadVersionNumber(filename~ : String, actual~ : Int, expected~ : Int)
}

///|
/// Namespace of OCaml's [ObjFile] and of the parts of [System] it uses.
pub enum ObjFile {}

///|
/// [System.error_corrupted] / [ObjFile.error_corrupted]
pub fn[T] ObjFile::error_corrupted(file : String, s : String) -> T raise {
  user_err(str(file) + str(": ") + str(s) + str(". Try to rebuild it."))
}

///|
/// [System.with_magic_number_check]: turn the magic and version number
/// errors of [f] into user errors.
pub fn[T] ObjFile::with_magic_number_check(
  loc? : Loc,
  f : () -> T raise,
) -> T raise {
  f() catch {
    e => obj_magic_number_error(loc?, e)
  }
}

///|
/// The user error of [with_magic_number_check] for [e] (looking through a
/// location), or [e] itself.
fn[T] obj_magic_number_error(loc? : Loc, e : Error) -> T raise {
  match Loc::strip(e) {
    BadMagicNumber(filename=fname, actual~, expected~) =>
      user_err(
        loc?,
        str("File ") +
        str(fname) +
        strbrk(" has bad magic number ") +
        str(actual.to_string()) +
        str(" (expected ") +
        str(expected.to_string()) +
        str(").") +
        spc() +
        strbrk("It is corrupted or was compiled with another version of Rocq."),
      )
    BadVersionNumber(filename=fname, actual~, expected~) =>
      user_err(
        loc?,
        str("File ") +
        str(fname) +
        strbrk(" has bad version number ") +
        str(actual.to_string()) +
        str(" (expected ") +
        str(expected.to_string()) +
        str(").") +
        spc() +
        strbrk("It is corrupted or was compiled with another version of Rocq."),
      )
    _ => raise e
  }
}

///|
/// [Digest.to_hex] of the MD5 of [b].
pub fn ObjFile::digest_hex(b : BytesView) -> String {
  obj_hex(@crypto.md5(b))
}

///|
fn obj_hex(d : FixedArray[Byte]) -> String {
  let hexd = "0123456789abcdef"
  let sb = StringBuilder()
  for x in d {
    sb.write_char(hexd[x.to_int() >> 4].unsafe_to_char())
    sb.write_char(hexd[x.to_int() & 15].unsafe_to_char())
  }
  sb.to_string()
}

///|
fn obj_put_int32(buf : Array[Byte], n : Int) -> Unit {
  buf.push((n >> 24).to_byte())
  buf.push((n >> 16).to_byte())
  buf.push((n >> 8).to_byte())
  buf.push(n.to_byte())
}

///|
fn obj_put_int64(buf : Array[Byte], n : Int64) -> Unit {
  for i in 0..<8 {
    buf.push((n >> (8 * (7 - i))).to_byte())
  }
}

///|
/// [ObjFile.out_handle]: a .vo file being written.
pub struct ObjFileOut {
  priv buf : Array[Byte]
  priv segments : Map[String, (Int, Int, FixedArray[Byte])]
}

///|
/// [ObjFile.open_out]: the magic number, the version and a placeholder for
/// the position of the summary.
pub fn ObjFile::open_out() -> ObjFileOut {
  let buf = []
  obj_put_int32(buf, obj_magic_number)
  obj_put_int32(buf, obj_vo_version)
  obj_put_int64(buf, 0L)
  { buf, segments: Map([]) }
}

///|
/// [ObjFile.marshal_out_segment]: append a segment (already encoded) and
/// return its digest (hexadecimal MD5).
pub fn ObjFileOut::marshal_out_segment(
  self : ObjFileOut,
  segment : String,
  data : Bytes,
) -> String {
  guard !self.segments.contains(segment) else {
    abort("ObjFile.marshal_out_segment: assertion failed")
  }
  let pos = self.buf.length()
  for b in data {
    self.buf.push(b)
  }
  let hash = @crypto.md5(data)
  for b in hash {
    self.buf.push(b)
  }
  self.segments[segment] = (pos, data.length(), hash)
  obj_hex(hash)
}

///|
/// [ObjFile.close_out]: the summary, then the bytes of the whole file.
pub fn ObjFileOut::contents(self : ObjFileOut) -> Bytes {
  let pos = self.buf.length()
  let names = self.segments.keys().collect()
  names.sort_by((a, b) => @clib.CString::compare(a, b))
  obj_put_int32(self.buf, names.length())
  for name in names {
    let (spos, len, hash) = self.segments.get(name).unwrap()
    let bytes = @utf8.encode(name)
    obj_put_int32(self.buf, bytes.length())
    for b in bytes {
      self.buf.push(b)
    }
    obj_put_int64(self.buf, spos.to_int64())
    obj_put_int64(self.buf, len.to_int64())
    for b in hash {
      self.buf.push(b)
    }
  }
  let res = FixedArray::from_array(self.buf)
  // overwrite the placeholder
  for i in 0..<8 {
    res[8 + i] = (pos.to_int64() >> (8 * (7 - i))).to_byte()
  }
  Bytes::from_array(res)
}

///|
/// [ObjFile.in_handle]: a .vo file being read.
pub struct ObjFileIn {
  priv filename : String
  priv data : Bytes
  priv segments : Map[String, (Int, Int, FixedArray[Byte])]
}

///|
priv suberror ObjEof

///|
fn obj_get_int32(data : Bytes, pos : Int) -> Int raise ObjEof {
  if pos < 0 || data.length() - pos < 4 {
    raise ObjEof
  }
  (data[pos].to_int() << 24) |
  (data[pos + 1].to_int() << 16) |
  (data[pos + 2].to_int() << 8) |
  data[pos + 3].to_int()
}

///|
fn obj_get_int64(data : Bytes, pos : Int) -> Int64 raise ObjEof {
  if pos < 0 || data.length() - pos < 8 {
    raise ObjEof
  }
  let mut n = 0L
  for i in 0..<8 {
    n = (n << 8) | data[pos + i].to_int64()
  }
  n
}

///|
/// [ObjFile.open_in]: check the magic and version numbers and read the
/// summary. Raises [BadMagicNumber] / [BadVersionNumber] (see
/// [with_magic_number_check]) or the user error of a corrupted file.
pub fn ObjFile::open_in(file~ : String, data : Bytes) -> ObjFileIn raise {
  let magic = obj_get_int32(data, 0) catch {
    _ => ObjFile::error_corrupted(file, "premature end of file")
  }
  let version = obj_get_int32(data, 4) catch {
    _ => ObjFile::error_corrupted(file, "premature end of file")
  }
  if magic != obj_magic_number {
    raise BadMagicNumber(filename=file, actual=magic, expected=obj_magic_number)
  }
  if version != obj_vo_version {
    raise BadVersionNumber(
      filename=file,
      actual=version,
      expected=obj_vo_version,
    )
  }
  let segments = Map([])
  try {
    let summary_pos = obj_get_int64(data, 8)
    if summary_pos < 16L || summary_pos > data.length().to_int64() {
      raise ObjEof
    }
    let mut pos = summary_pos.to_int()
    let nsum = obj_get_int32(data, pos)
    pos += 4
    // upstream reads summaries until the count reaches 0: a negative count
    // reads past the end of the file
    if nsum < 0 {
      raise ObjEof
    }
    for _ in 0..<nsum {
      let nlen = obj_get_int32(data, pos)
      pos += 4
      // (bounds are compared by differences, which cannot overflow)
      if nlen < 0 || nlen > data.length() - pos {
        raise ObjEof
      }
      let name = @utf8.decode(data[pos:pos + nlen]) catch { _ => raise ObjEof }
      pos += nlen
      let spos = obj_get_int64(data, pos)
      let len = obj_get_int64(data, pos + 8)
      pos += 16
      if data.length() - pos < 16 {
        raise ObjEof
      }
      let hash = FixedArray::make(16, b'\x00')
      for i in 0..<16 {
        hash[i] = data[pos + i]
      }
      pos += 16
      // the segment and its hash lie before the summary
      if spos < 16L ||
        len < 0L ||
        spos > summary_pos ||
        len > summary_pos - spos ||
        summary_pos - spos - len < 16L {
        raise ObjEof
      }
      segments[name] = (spos.to_int(), len.to_int(), hash)
    }
  } catch {
    _ => ObjFile::error_corrupted(file, "premature end of file")
  }
  { filename: file, data, segments }
}

///|
/// [ObjFile.marshal_in_segment]: the data of a segment and its digest.
pub fn ObjFileIn::get_segment(
  self : ObjFileIn,
  segment : String,
) -> (Bytes, String) raise {
  let d = self.get_segment_delayed(segment)
  (d.force(), d.digest())
}

///|
/// A segment read but whose digest is not checked yet (as
/// [Library.in_delayed] records where a segment is, to read it on demand).
pub struct ObjDelayedSegment {
  priv filename : String
  priv name : String
  priv data : Bytes
  priv stored : Bytes
  priv hash : FixedArray[Byte]
  priv mut checked : Bool
}

///|
/// The segment [segment] of [self], whose digest [ObjDelayedSegment::force]
/// checks.
pub fn ObjFileIn::get_segment_delayed(
  self : ObjFileIn,
  segment : String,
) -> ObjDelayedSegment raise {
  match self.segments.get(segment) {
    None => ObjFile::error_corrupted(self.filename, "missing segment " + segment)
    Some((pos, len, hash)) =>
      {
        filename: self.filename,
        name: segment,
        data: self.data[pos:pos + len].to_owned(),
        stored: self.data[pos + len:pos + len + 16].to_owned(),
        hash,
        checked: false,
      }
  }
}

///|
/// The data of the segment, once its digest is checked: the digest after
/// the segment and the one of its summary must be the MD5 of its data.
pub fn ObjDelayedSegment::force(self : ObjDelayedSegment) -> Bytes raise {
  if !self.checked {
    let actual = @crypto.md5(self.data)
    for i in 0..<16 {
      if self.stored[i] != self.hash[i] || actual[i] != self.hash[i] {
        ObjFile::error_corrupted(
          self.filename,
          "the digest of segment " + self.name + " does not match",
        )
      }
    }
    self.checked = true
  }
  self.data
}

///|
/// The name of the file of the segment.
pub fn ObjDelayedSegment::filename(self : ObjDelayedSegment) -> String {
  self.filename
}

///|
/// The digest of the segment (in hexadecimal), as recorded in the file.
pub fn ObjDelayedSegment::digest(self : ObjDelayedSegment) -> String {
  obj_hex(self.hash)
}

///|
/// The file name of [self].
pub fn ObjFileIn::filename(self : ObjFileIn) -> String {
  self.filename
}

///|
/// [ObjFile.segments]: the names of the segments, with their position,
/// length and digest.
pub fn ObjFileIn::segments(self : ObjFileIn) -> Array[(String, Int, Int, String)] {
  let res = []
  for name, s in self.segments {
    res.push((name, s.0, s.1, obj_hex(s.2)))
  }
  res.sort_by((a, b) => @clib.CString::compare(a.0, b.0))
  res
}
