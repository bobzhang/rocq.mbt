///|
extern "js" fn native_available() -> Int32 =
  #|() => (globalThis.__rocq_native ? globalThis.__rocq_native.available() : 0)

///|
extern "js" fn native_instantiate(name : String, bytes : String) -> Int32 =
  #|(name, bytes) => globalThis.__rocq_native.instantiate(name, bytes)

///|
extern "js" fn native_call(
  inst : Int32,
  name : String,
  nargs : Int32,
  a0 : Int32,
  a1 : Int32,
  a2 : Int32,
) -> Int32 =
  #|(inst, name, nargs, a0, a1, a2) => globalThis.__rocq_native.call(inst, name, nargs, a0, a1, a2)

///|
extern "js" fn native_result_hi() -> Int32 =
  #|() => globalThis.__rocq_native.hi()

///|
extern "js" fn native_error() -> String =
  #|() => globalThis.__rocq_native.error()

///|
extern "js" fn native_done(inst : Int32, keep : Int32) -> Unit =
  #|(inst, keep) => globalThis.__rocq_native.done(inst, keep)

///|
extern "js" fn native_reset() -> Unit =
  #|() => globalThis.__rocq_native.reset()
