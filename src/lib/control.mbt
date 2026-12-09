// Port of the runtime-independent parts of lib/control.ml.
// Timeouts and allocation limits rely on signals/threads and are not ported.

///|
/// Raised when a computation exceeds its time budget.
pub(all) suberror Timeout

///|
/// Raised when an interruption was requested ([Sys.Break] in OCaml).
pub(all) suberror Break

///|
/// Namespace for the functions of the [Control] module.
pub enum Control {}

///|
/// Set this to request an interruption: the next call to
/// [Control::check_for_interrupt] raises [Break].
pub let interrupt : Ref[Bool] = Ref(false)

///|
/// Potential yield point: raises [Break] if [interrupt] has been set.
pub fn Control::check_for_interrupt() -> Unit raise Break {
  if interrupt.val {
    interrupt.val = false
    raise Break
  }
}
