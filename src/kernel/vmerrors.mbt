// Port of kernel/vmerrors.ml: the errors of the bytecode compiler.
//
// Deviations:
// - The exception [CompileError of error] is the suberror [CompileError]
//   carrying a [VmError] (upstream's type [error]); its printer is
//   registered with [CErrors] by [init_vmerrors] (init_order.mbt).
// - [Obj.last_non_constant_constructor_tag] is
//   [LAST_NON_CONSTANT_CONSTRUCTOR_TAG] (vmvalues.mbt).

///|
/// Vmerrors.error
pub(all) enum VmError {
  TooLargeInductive(String)
  TooLargeCode
}

///|
/// Vmerrors.CompileError
pub(all) suberror CompileError {
  CompileError(VmError)
}

///|
/// Vmerrors.too_large_code
pub fn too_large_code() -> Unit raise CompileError {
  raise CompileError(TooLargeCode)
}

///|
/// Vmerrors.max_nb_const: limit needed to make SWITCH work. The specific
/// limit is arbitrary but nobody needs more than 0x1000000 constructors.
pub let max_nb_const : Int32 = 0x1000000

///|
/// Vmerrors.max_nb_block
pub let max_nb_block : Int32 = 0x1000000 + LAST_NON_CONSTANT_CONSTRUCTOR_TAG - 1

///|
/// Vmerrors.str_max_constructors
fn str_max_constructors() -> String {
  " which has more than \{max_nb_const} constant constructors or more than \{max_nb_block} non-constant constructors"
}

///|
/// Vmerrors.check_compilable_ind. NB: as upstream, the needed fields of the
/// [one_inductive_body] are passed rather than the body itself.
pub fn check_compilable_ind(
  name~ : String,
  mind_nb_args~ : Int32,
  mind_nb_constant~ : Int32,
) -> Unit raise CompileError {
  if !(mind_nb_args <= max_nb_block && mind_nb_constant <= max_nb_const) {
    raise CompileError(TooLargeInductive(name))
  }
}

///|
/// Vmerrors.pr_error
pub fn vm_pr_error(e : VmError) -> @lib.Pp {
  match e {
    TooLargeCode =>
      @lib.str(
        "Cannot compile code for virtual machine as it exceeds string size limits.",
      )
    TooLargeInductive(name) =>
      @lib.str("Cannot compile code for virtual machine as it uses inductive ") +
      @lib.str(name) +
      @lib.str(str_max_constructors())
  }
}

///|
/// The module-level [CErrors.register_handler] of Vmerrors.
fn init_vmerrors() -> Unit {
  @lib.CErrors::register_handler(e => {
    match e {
      CompileError(e) => Some(vm_pr_error(e))
      _ => None
    }
  })
}
