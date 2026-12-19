// The protocol between Rocq and its native-compiler worker process
// (src/nativepipe, src/nativeworker; not upstream): the WebAssembly engine
// runs in a separate process, which keeps it out of the address space of
// Rocq (see PORTING.md). Messages are framed by the transport (a 32-bit
// little-endian length, then the payload); payloads:
// - request Instantiate: 1, name, module bytes;
// - request Call: 2, instance (i32), export name, number of arguments
//   (i32), the arguments (i64 each);
// - reply: 0 and the result (i64), or 1 and an error message.
// Strings and byte strings are a 32-bit length followed by the bytes
// (UTF-8 for strings); integers are little-endian.

///|
pub(all) enum WorkerRequest {
  Instantiate(String, Bytes)
  Call(Int32, String, Array[Int64])
}

///|
fn proto_write_string(b : @buffer.Buffer, s : String) -> Unit {
  let u = @utf8.encode(s)
  b.write_int_le(u.length())
  b.write_bytesview(u[:])
}

///|
pub fn encode_request(r : WorkerRequest) -> Bytes {
  let b = @buffer.new()
  match r {
    Instantiate(name, bytes) => {
      b.write_byte(1)
      proto_write_string(b, name)
      b.write_int_le(bytes.length())
      b.write_bytesview(bytes[:])
    }
    Call(inst, name, args) => {
      b.write_byte(2)
      b.write_int_le(inst)
      proto_write_string(b, name)
      b.write_int_le(args.length())
      for a in args {
        b.write_int64_le(a)
      }
    }
  }
  b.to_bytes()
}

///|
pub fn encode_reply(r : Result[Int64, String]) -> Bytes {
  let b = @buffer.new()
  match r {
    Ok(v) => {
      b.write_byte(0)
      b.write_int64_le(v)
    }
    Err(s) => {
      b.write_byte(1)
      proto_write_string(b, s)
    }
  }
  b.to_bytes()
}

///|
priv struct ProtoReader {
  b : Bytes
  mut pos : Int32
}

///|
fn ProtoReader::byte(self : ProtoReader) -> Int32 raise NativeError {
  guard self.pos < self.b.length() else {
    raise NativeError("native worker: truncated message")
  }
  let v = self.b[self.pos].to_int()
  self.pos += 1
  v
}

///|
fn ProtoReader::int(self : ProtoReader) -> Int32 raise NativeError {
  let mut v = 0
  for i in 0..<4 {
    v = v | (self.byte() << (8 * i))
  }
  v
}

///|
fn ProtoReader::int64(self : ProtoReader) -> Int64 raise NativeError {
  let mut v = 0L
  for i in 0..<8 {
    v = v | (self.byte().to_int64() << (8 * i))
  }
  v
}

///|
fn ProtoReader::bytes(self : ProtoReader) -> Bytes raise NativeError {
  let n = self.int()
  guard n >= 0 && n <= self.b.length() - self.pos else {
    raise NativeError("native worker: truncated message")
  }
  let r = self.b[self.pos:self.pos + n].to_owned()
  self.pos += n
  r
}

///|
fn ProtoReader::string(self : ProtoReader) -> String raise NativeError {
  @utf8.decode(self.bytes()) catch {
    _ => raise NativeError("native worker: malformed string")
  }
}

///|
fn ProtoReader::finish(self : ProtoReader) -> Unit raise NativeError {
  guard self.pos == self.b.length() else {
    raise NativeError("native worker: trailing bytes in a message")
  }
}

///|
pub fn decode_request(b : Bytes) -> WorkerRequest raise NativeError {
  let r = { b, pos: 0, }
  let req = match r.byte() {
    1 => {
      let name = r.string()
      Instantiate(name, r.bytes())
    }
    2 => {
      let inst = r.int()
      let name = r.string()
      let n = r.int()
      // each argument takes 8 bytes
      guard n >= 0 && n <= (r.b.length() - r.pos) / 8 else {
        raise NativeError("native worker: bad number of arguments")
      }
      let args = []
      for _ in 0..<n {
        args.push(r.int64())
      }
      Call(inst, name, args)
    }
    k => raise NativeError("native worker: unknown request \{k}")
  }
  r.finish()
  req
}

///|
pub fn decode_reply(b : Bytes) -> Result[Int64, String] raise NativeError {
  let r = { b, pos: 0, }
  let rep = match r.byte() {
    0 => Ok(r.int64())
    1 => Err(r.string())
    k => raise NativeError("native worker: unknown reply \{k}")
  }
  r.finish()
  rep
}
