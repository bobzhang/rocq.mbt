///|
fn native_available() -> Int32 = "rocq_native" "available"

///|
fn native_instantiate(name : String, bytes : String) -> Int32 = "rocq_native" "instantiate"

///|
fn native_call(
  inst : Int32,
  name : String,
  nargs : Int32,
  a0 : Int32,
  a1 : Int32,
  a2 : Int32,
) -> Int32 = "rocq_native" "call"

///|
fn native_result_hi() -> Int32 = "rocq_native" "hi"

///|
fn native_error() -> String = "rocq_native" "error"

///|
fn native_done(inst : Int32, keep : Int32) -> Unit = "rocq_native" "done"

///|
fn native_reset() -> Unit = "rocq_native" "reset"
