///|
extern "js" fn native_available() -> Int =
  #|() => (globalThis.__rocq_native ? globalThis.__rocq_native.available() : 0)

///|
extern "js" fn native_instantiate(name : String, bytes : String) -> Int =
  #|(name, bytes) => globalThis.__rocq_native.instantiate(name, bytes)

///|
extern "js" fn native_call(
  inst : Int,
  name : String,
  nargs : Int,
  a0 : Int,
  a1 : Int,
  a2 : Int,
) -> Int =
  #|(inst, name, nargs, a0, a1, a2) => globalThis.__rocq_native.call(inst, name, nargs, a0, a1, a2)

///|
extern "js" fn native_result_hi() -> Int =
  #|() => globalThis.__rocq_native.hi()

///|
extern "js" fn native_error() -> String =
  #|() => globalThis.__rocq_native.error()

///|
extern "js" fn native_done(inst : Int, keep : Int) -> Unit =
  #|(inst, keep) => globalThis.__rocq_native.done(inst, keep)

///|
extern "js" fn native_reset() -> Unit =
  #|() => globalThis.__rocq_native.reset()
