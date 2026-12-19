// The worker process of the native compiler (not upstream): a loop
// answering the requests of src/nativepipe (see nativeproto.mbt) with the
// Wasmoon engine of src/nativewasmoon. It exits at the end of its input.

///|
#borrow(buf)
extern "C" fn nw_read(buf : FixedArray[Byte], len : Int32) -> Int32 = "rocq_nw_read"

///|
#borrow(buf)
extern "C" fn nw_write(buf : Bytes, len : Int32) -> Int32 = "rocq_nw_write"

///|
fn read_message() -> Bytes? {
  let h = FixedArray::make(4, b'\x00')
  if nw_read(h, 4) != 0 {
    return None
  }
  let n = h[0].to_int() |
    (h[1].to_int() << 8) |
    (h[2].to_int() << 16) |
    (h[3].to_int() << 24)
  // a request is at most a module (bounded by Rocq's arrays)
  guard n > 0 && n <= 0x40000000 else { return None }
  let b = FixedArray::make(n, b'\x00')
  if nw_read(b, n) != 0 {
    return None
  }
  Some(Bytes::from_array(b))
}

///|
fn write_message(b : Bytes) -> Bool {
  let msg = @buffer.new(size_hint=b.length() + 4)
  msg.write_int_le(b.length())
  msg.write_bytesview(b[:])
  let msg = msg.to_bytes()
  nw_write(msg, msg.length()) == 0
}

///|
fn handle(b : Bytes) -> Result[Int64, String] {
  try {
    match @nativecomp.decode_request(b) {
      Instantiate(name, bytes) =>
        Ok(@nativewasmoon.instantiate(name, bytes).to_int64())
      Call(inst, name, args) => Ok(@nativewasmoon.call(inst, name, args))
    }
  } catch {
    @nativecomp.NativeError(s) => Err(s)
    e => Err("\{e}")
  }
}

///|
extern "C" fn nw_init() -> Unit = "rocq_nw_init"

///|
fn main {
  nw_init()
  while read_message() is Some(b) {
    if !write_message(@nativecomp.encode_reply(handle(b))) {
      break
    }
  }
}
