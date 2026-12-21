// Port of plugins/micromega/sos_types.ml (+ sos_types.mli): the terms and
// the Positivstellensatz refutations exchanged with the SOS code (sos.ml)
// by csdpcert.
//
// Deviations:
// - [out_channel] is [&Logger] (e.g. a [StringBuilder]): [output_term] and
//   [output_psatz] write the same text as upstream.
// - [Q.t] is [@zarith.Q] (see numcompat.mbt).
// - Not in upstream: [Term] and [Positivstellensatz] implement [Show] with
//   [output_term] and [output_psatz].

///|
/// [Sos_types.vname]
pub type Vname = String

///|
/// [Sos_types.term]
#derive(Debug)
pub(all) enum Term {
  Zero
  Const(@zarith.Q)
  Var(Vname)
  Opp(Term)
  Add((Term, Term))
  Sub((Term, Term))
  Mul((Term, Term))
  Pow((Term, Int32))
}

///|
/// [Sos_types.output_term]
pub fn output_term(o : &Logger, t : Term) -> Unit {
  match t {
    Zero => o.write_string("0")
    Const(n) => o.write_string(n.to_string())
    Var(n) => {
      o.write_string("v")
      o.write_string(n)
    }
    Opp(t) => {
      o.write_string("- (")
      output_term(o, t)
      o.write_string(")")
    }
    Add((t1, t2)) => output_term_binop(o, t1, "+", t2)
    Sub((t1, t2)) => output_term_binop(o, t1, "-", t2)
    Mul((t1, t2)) => output_term_binop(o, t1, "*", t2)
    Pow((t1, i)) => {
      o.write_string("(")
      output_term(o, t1)
      o.write_string(")^(")
      o.write_string(i.to_string())
      o.write_string(")")
    }
  }
}

///|
/// ["(%a)OP(%a)"]
fn output_term_binop(o : &Logger, t1 : Term, op : String, t2 : Term) -> Unit {
  o.write_string("(")
  output_term(o, t1)
  o.write_string(")")
  o.write_string(op)
  o.write_string("(")
  output_term(o, t2)
  o.write_string(")")
}

///|
/// [Sos_types.positivstellensatz]
#derive(Debug)
pub(all) enum Positivstellensatz {
  Axiom_eq(Int32)
  Axiom_le(Int32)
  Axiom_lt(Int32)
  Rational_eq(@zarith.Q)
  Rational_le(@zarith.Q)
  Rational_lt(@zarith.Q)
  Square(Term)
  Monoid(@list.List[Int32])
  Eqmul(Term, Positivstellensatz)
  Sum(Positivstellensatz, Positivstellensatz)
  Product(Positivstellensatz, Positivstellensatz)
}

///|
/// [Sos_types.output_psatz]
pub fn output_psatz(o : &Logger, p : Positivstellensatz) -> Unit {
  match p {
    Axiom_eq(i) => o.write_string("Aeq(\{i})")
    Axiom_le(i) => o.write_string("Ale(\{i})")
    Axiom_lt(i) => o.write_string("Alt(\{i})")
    Rational_eq(n) => o.write_string("eq(\{n.to_string()})")
    Rational_le(n) => o.write_string("le(\{n.to_string()})")
    Rational_lt(n) => o.write_string("lt(\{n.to_string()})")
    Square(t) => {
      o.write_string("(")
      output_term(o, t)
      o.write_string(")^2")
    }
    Monoid(_) => o.write_string("monoid")
    Eqmul(t, ps) => {
      output_term(o, t)
      o.write_string(" * ")
      output_psatz(o, ps)
    }
    Sum(t1, t2) => {
      output_psatz(o, t1)
      o.write_string(" + ")
      output_psatz(o, t2)
    }
    Product(t1, t2) => {
      output_psatz(o, t1)
      o.write_string(" * ")
      output_psatz(o, t2)
    }
  }
}

///|
/// Not in upstream: [Show] prints as [output_term].
pub impl Show for Term with fn output(self, logger) {
  output_term(logger, self)
}

///|
/// Not in upstream: [Show] prints as [output_psatz].
pub impl Show for Positivstellensatz with fn output(self, logger) {
  output_psatz(logger, self)
}
