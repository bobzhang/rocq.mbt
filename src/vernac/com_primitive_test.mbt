// Tests of com_primitive.mbt (vernac/comPrimitive.ml): [Primitive]
// declarations of primitive types and operations, with and without a
// type, and their errors. The commands are called as
// Vernacentries.vernac_primitive does.

///|
fn cprimt_run(s : String) -> Unit raise {
  guard cdeft_parse(s).v.expr
    is VernacSynPure(VernacPrimitive((id, udecl), prim, typopt)) else {
    fail("\{s}: not a primitive")
  }
  @vernac.do_primitive(id, udecl, prim, typopt)
}

///|
/// Whether the body of the constant [s] is a primitive operation (the
/// primitive types are axioms, with an [Undef] body, registered in the
/// retroknowledge).
fn cprimt_body_is_primitive(s : String) -> Bool raise {
  guard cdeft_global(s) is ConstRef(kn) else { fail("\{s}: not a constant") }
  @library.Global::lookup_constant(kn).const_body is Primitive(_)
}

///|
test "Primitive types and operations" {
  let _ = cit_setup("CprimtInt")
  let msgs = cdeft_msgs(() => cprimt_run("Primitive int := #int63_type."))
  inspect(
    msgs,
    content=(
      #|Info: int is declared
    ),
  )
  inspect(cdeft_type("int"), content="Set")
  inspect(cprimt_body_is_primitive("int"), content="false")
  // without a type, the type of the primitive is used
  cprimt_run("Primitive add := #int63_add.")
  inspect(cdeft_type("add"), content="int -> int -> int")
  inspect(cprimt_body_is_primitive("add"), content="true")
  // with a type convertible with the one of the primitive
  let msgs = cdeft_msgs(() => {
    cprimt_run("Primitive sub : int -> int -> int := #int63_sub.")
  })
  inspect(
    msgs,
    content=(
      #|Info: sub is declared
    ),
  )
  inspect(cdeft_type("sub"), content="int -> int -> int")
  inspect(cprimt_body_is_primitive("sub"), content="true")
}

///|
test "Primitive errors" {
  let _ = cit_setup("CprimtErr")
  cprimt_run("Primitive int := #int63_type.")
  inspect(
    cdeft_err(() => cprimt_run("Primitive mul : int -> int := #int63_mul.")),
    content=(
      #|Unable to unify "int -> int" with "int -> int -> int".
    ),
  )
  inspect(
    cdeft_err(() => cprimt_run("Primitive mul@{u} := #int63_mul.")),
    content=(
      #|Cannot use a universe declaration without a type when declaring primitives.
    ),
  )
  inspect(cdeft_exists("mul"), content="false")
}
