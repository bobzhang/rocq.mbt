// Port of lib/flags.ml: truly global flags.

///|
/// Namespace for the functions of the [Flags] module.
pub enum Flags {}

///|
pub let async_proofs_worker_id : Ref[String] = Ref("master")

///|
pub fn Flags::async_proofs_is_worker() -> Bool {
  async_proofs_worker_id.val != "master"
}

///|
pub let in_debugger : Ref[Bool] = Ref(false)

///|
pub let in_ml_toplevel : Ref[Bool] = Ref(false)

///|
pub let in_synterp_phase : Ref[Bool?] = Ref(None)

///|
/// Quiet mode (normal mode is called "verbose").
pub let quiet : Ref[Bool] = Ref(false)

///|
/// Flag set when the test-suite is called.
pub let test_mode : Ref[Bool] = Ref(false)

///|
/// [with_modified_ref(r, nf, f, x)] temporarily modifies a reference during
/// the call [f(x)], restoring it afterwards (even on error).
pub fn[C, A, B] Flags::with_modified_ref(
  r : Ref[C],
  nf : (C) -> C,
  f : (A) -> B raise?,
  x : A,
) -> B raise? {
  let old = r.val
  r.val = nf(r.val)
  defer {
    r.val = old
  }
  f(x)
}

///|
/// Temporarily activate an option.
pub fn[A, B] Flags::with_option(
  o : Ref[Bool],
  f : (A) -> B raise?,
  x : A,
) -> B raise? {
  Flags::with_modified_ref(o, _ => true, f, x)
}

///|
/// Temporarily deactivate an option.
pub fn[A, B] Flags::without_option(
  o : Ref[Bool],
  f : (A) -> B raise?,
  x : A,
) -> B raise? {
  Flags::with_modified_ref(o, _ => false, f, x)
}

///|
/// Temporarily activate several options.
pub fn[A, B] Flags::with_options(
  os : ArrayView[Ref[Bool]],
  f : (A) -> B raise?,
  x : A,
) -> B raise? {
  let olds = os.map(o => o.val)
  for o in os {
    o.val = true
  }
  defer {
    for i, o in os {
      o.val = olds[i]
    }
  }
  f(x)
}

///|
pub fn[A, B] Flags::silently(f : (A) -> B raise?, x : A) -> B raise? {
  Flags::with_option(quiet, f, x)
}

///|
pub fn[A, B] Flags::verbosely(f : (A) -> B raise?, x : A) -> B raise? {
  Flags::without_option(quiet, f, x)
}

///|
pub fn[A] Flags::if_silent(f : (A) -> Unit, x : A) -> Unit {
  if quiet.val {
    f(x)
  }
}

///|
pub fn[A] Flags::if_verbose(f : (A) -> Unit, x : A) -> Unit {
  if !quiet.val {
    f(x)
  }
}
