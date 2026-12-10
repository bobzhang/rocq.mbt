// OCaml's standard noncritical exceptions (see PORTING.md, "Errors").
//
// OCaml's [Failure msg] is MoonBit's builtin [Failure(msg)]. The other
// standard exceptions that the OCaml sources raise and that a handler
// ([try ... with Not_found], [with _], [CErrors.noncritical], the tactic
// monad, the vernac toplevel) may observe are defined here, in the lowest
// package, and re-exported by the higher packages that historically defined
// them ([@library.NotFound], [@engine.DestKO] is [@kernel.DestKO]).

///|
/// OCaml's [Not_found].
#derive(Debug)
pub(all) suberror NotFound

///|
/// OCaml's [Invalid_argument msg].
#derive(Debug)
pub(all) suberror InvalidArgument {
  InvalidArgument(String)
}

///|
/// OCaml's [Exit] (Stdlib.Exit), where it escapes the function raising it.
#derive(Debug)
pub(all) suberror Exit
