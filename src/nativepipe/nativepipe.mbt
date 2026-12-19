// The runner of the native compiler in the native driver (not upstream):
// Wasmoon runs in the worker process src/nativeworker (a separate
// executable: linked into the driver it would make the generated C file
// too large for clang, and the process boundary keeps the young JIT out of
// Rocq's address space). The worker is started by the first query and
// answers the requests of src/nativecomp/nativeproto.mbt on two pipes.
//
// The worker is found at $ROCQ_NATIVE_WORKER, else next to the driver
// (its real path, then argv[0] as found in PATH): rocq-native-worker, or in
// the build tree of the driver
// (../nativeworker/nativeworker.exe, as built by
// `moon build --target native src/topbin src/nativeworker`).

///|
#borrow(path)
extern "C" fn np_is_file(path : Bytes) -> Int32 = "rocq_np_is_file"

///|
#borrow(path, buf)
extern "C" fn np_realpath(
  path : Bytes,
  buf : FixedArray[Byte],
  len : Int32,
) -> Int32 = "rocq_np_realpath"

///|
#borrow(buf)
extern "C" fn np_exe_path(buf : FixedArray[Byte], len : Int32) -> Int32 = "rocq_np_exe_path"

///|
/// The NUL-terminated string in [buf].
fn c_string(buf : FixedArray[Byte]) -> String? {
  let mut n = 0
  while n < buf.length() && buf[n] != b'\x00' {
    n += 1
  }
  let b = @buffer.new(size_hint=n)
  for i in 0..<n {
    b.write_byte(buf[i])
  }
  try @utf8.decode(b.to_bytes()) catch {
    _ => None
  } noraise {
    s => Some(s)
  }
}

///|
/// The absolute path of [p] (the worker is started lazily, possibly after
/// a change of the current directory).
fn absolute(p : String) -> String {
  let buf = FixedArray::make(4096, b'\x00')
  if np_realpath(c_path(p), buf, 4096) != 0 {
    return p
  }
  c_string(buf).unwrap_or(p)
}

///|
/// The directory of the running executable, symbolic links resolved.
fn exe_dir() -> String? {
  let buf = FixedArray::make(4096, b'\x00')
  if np_exe_path(buf, 4096) != 0 {
    return None
  }
  guard c_string(buf) is Some(p) else { return None }
  Some(dirname(absolute(p)))
}

///|
#borrow(path)
extern "C" fn np_spawn(path : Bytes) -> Int32 = "rocq_np_spawn"

///|
extern "C" fn np_close() -> Unit = "rocq_np_close"

///|
#borrow(buf)
extern "C" fn np_write(buf : Bytes, len : Int32) -> Int32 = "rocq_np_write"

///|
#borrow(buf)
extern "C" fn np_read(buf : FixedArray[Byte], len : Int32) -> Int32 = "rocq_np_read"

///|
fn c_path(s : String) -> Bytes {
  let b = @buffer.new()
  b.write_bytesview(@utf8.encode(s)[:])
  b.write_byte(0)
  b.to_bytes()
}

///|
fn is_file(s : String) -> Bool {
  np_is_file(c_path(s)) != 0
}

///|
fn dirname(p : String) -> String {
  match p.rev_find("/") {
    Some(0) => "/"
    Some(i) => p[:i].to_owned()
    None => "."
  }
}

///|
/// The directory of the running program (argv[0], or its PATH entry).
fn program_dir() -> String? {
  let args = @env.args()
  guard args.length() > 0 else { return None }
  let a0 = args[0]
  if a0.contains("/") {
    return Some(dirname(a0))
  }
  let path = @env.get_env_var("PATH").unwrap_or("")
  for d in path.split(":") {
    // an empty entry is the current directory
    let d = if d.is_empty() { "." } else { d.to_owned() }
    if is_file(d + "/" + a0) {
      return Some(d)
    }
  }
  None
}

///|
/// The path of the worker executable, if there is one.
pub fn find_worker() -> String? {
  if @env.get_env_var("ROCQ_NATIVE_WORKER") is Some(p) && p != "" {
    return if is_file(p) { Some(p) } else { None }
  }
  // next to the executable (its real path, then as invoked)
  let dirs = []
  if exe_dir() is Some(d) {
    dirs.push(d)
  }
  if program_dir() is Some(d) {
    dirs.push(d)
  }
  for dir in dirs {
    for
      c in [
        dir + "/rocq-native-worker",
        dir + "/../nativeworker/nativeworker.exe",
      ] {
      if is_file(c) {
        return Some(c)
      }
    }
  }
  None
}

///|
let worker_path : Ref[String] = Ref("")

///|
let started : Ref[Bool] = Ref(false)

///|
fn fail(what : String) -> @nativecomp.NativeError {
  // the modules lived in the worker (this also stops it)
  @nativecomp.reset_session()
  np_close()
  started.val = false
  @nativecomp.NativeError(
    "The worker process of the native compiler (\{worker_path.val}) \{what}.",
  )
}

///|
/// The largest reply accepted (bytes).
let max_reply : Int32 = 1 << 24

///|
fn ensure_started() -> Unit raise @nativecomp.NativeError {
  if !started.val {
    let r = np_spawn(c_path(worker_path.val))
    if r != 0 {
      raise fail("could not be started (error \{r})")
    }
    started.val = true
  }
}

///|
fn request(
  r : @nativecomp.WorkerRequest,
) -> Int64 raise @nativecomp.NativeError {
  ensure_started()
  let b = @nativecomp.encode_request(r)
  let msg = @buffer.new(size_hint=b.length() + 4)
  msg.write_int_le(b.length())
  msg.write_bytesview(b[:])
  let msg = msg.to_bytes()
  if np_write(msg, msg.length()) != 0 {
    raise fail("died")
  }
  let h = FixedArray::make(4, b'\x00')
  if np_read(h, 4) != 0 {
    raise fail("died")
  }
  let m = h[0].to_int() |
    (h[1].to_int() << 8) |
    (h[2].to_int() << 16) |
    (h[3].to_int() << 24)
  // a reply is at most a result or an error message
  guard m > 0 && m <= max_reply else { raise fail("sent a malformed reply") }
  let rb = FixedArray::make(m, b'\x00')
  if m > 0 && np_read(rb, m) != 0 {
    raise fail("died")
  }
  let rb = Bytes::from_array(rb)
  let reply = @nativecomp.decode_reply(rb) catch {
    _ => raise fail("sent a malformed reply")
  }
  match reply {
    Ok(v) => v
    Err(s) => raise @nativecomp.NativeError(s)
  }
}

///|
/// Installs the worker process as the runner of the native compiler, if
/// its executable is found.
pub fn install() -> Unit {
  guard find_worker() is Some(p) else { return }
  worker_path.val = absolute(p)
  @nativecomp.set_runner({
    name: "Wasmoon (worker process)",
    instantiate: (name, bytes) => request(Instantiate(name, bytes)).to_int(),
    call: (inst, name, args) => request(Call(inst, name, args)),
    // the modules live in the worker, which registers them at
    // instantiation
    done: (_, _) => (),
    reset: () => {
      np_close()
      started.val = false
    },
  })
}
