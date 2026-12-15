///|
fn native_available() -> Int = "rocq_native" "available"

///|
fn native_instantiate(name : String, bytes : String) -> Int = "rocq_native" "instantiate"

///|
fn native_call(
  inst : Int,
  name : String,
  nargs : Int,
  a0 : Int,
  a1 : Int,
  a2 : Int,
) -> Int = "rocq_native" "call"

///|
fn native_result_hi() -> Int = "rocq_native" "hi"

///|
fn native_error() -> String = "rocq_native" "error"

///|
fn native_done(inst : Int, keep : Int) -> Unit = "rocq_native" "done"

///|
fn native_reset() -> Unit = "rocq_native" "reset"
