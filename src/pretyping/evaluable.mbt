// Port of pretyping/evaluable.ml: evaluable references (whose transparency
// can be controlled).
//
// The type is [EvaluableRef] (OCaml [Evaluable.t]) to keep it apart from
// the kernel's [@kernel.Evaluable] ([Conv_oracle.evaluable]); its
// constructors are those of OCaml. Since kernel names have no
// user/canonical pair (see PORTING.md), [Environ.QConstant.equal] and
// [QProjection.Repr.equal] are structural equalities.

///|
/// [Evaluable.t]
#derive(Eq, Compare, Debug)
pub(all) enum EvaluableRef {
  EvalVarRef(String)
  EvalConstRef(@kernel.KerName)
  EvalProjectionRef(@kernel.ProjRepr)
}

///|
/// [Evaluable.map]
pub fn evaluable_map(
  fvar : (String) -> String,
  fcst : (@kernel.KerName) -> @kernel.KerName,
  fprj : (@kernel.ProjRepr) -> @kernel.ProjRepr,
  e : EvaluableRef,
) -> EvaluableRef {
  match e {
    EvalVarRef(v) => EvalVarRef(fvar(v))
    EvalConstRef(c) => EvalConstRef(fcst(c))
    EvalProjectionRef(p) => EvalProjectionRef(fprj(p))
  }
}

///|
/// [Evaluable.equal]
pub fn evaluable_equal(
  _env : @kernel.Env,
  er1 : EvaluableRef,
  er2 : EvaluableRef,
) -> Bool {
  physical_equal(er1, er2) ||
  (match (er1, er2) {
    (EvalVarRef(v1), EvalVarRef(v2)) => v1 == v2
    (EvalConstRef(c1), EvalConstRef(c2)) => c1 == c2
    (EvalProjectionRef(p1), EvalProjectionRef(p2)) => p1 == p2
    _ => false
  })
}

///|
/// [Evaluable.to_kevaluable]
pub fn evaluable_to_kevaluable(er : EvaluableRef) -> @kernel.Evaluable {
  match er {
    EvalVarRef(v) => @kernel.EvalVarRef(v)
    EvalConstRef(c) => @kernel.EvalConstRef(c)
    EvalProjectionRef(p) => @kernel.EvalProjectionRef(p)
  }
}
