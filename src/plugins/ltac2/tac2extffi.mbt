// Port of plugins/ltac2/tac2extffi.ml: more ML representations (over the
// types of tac2types.mbt).
//
// Deviations:
// * [make_to_repr f] builds a representation whose [of] function aborts
//   (OCaml: [assert false]); the [assert false] of the [to_*] functions
//   (values of unexpected shape) abort.
// * [val_format = Tac2dyn.Val.create "format"] is the registering
//   top-level [t2extffi_val_format].

///|
/// [make_to_repr f]: make a representation with a dummy from function.
fn[A] t2extffi_make_to_repr(f : (Valexpr) -> A) -> FfiRepr[A] {
  make_repr(_ => abort("Tac2extffi: no conversion to an Ltac2 value"), f)
}

///|
/// [to_qhyp v]
fn t2extffi_to_qhyp(v : Valexpr) -> @proofs.QuantifiedHypothesis {
  match to_block(v) {
    (0, [i]) => AnonHyp(to_int(i))
    (1, [id]) => NamedHyp(@lib.CAst::make(to_ident(id)))
    _ => abort("Tac2extffi.to_qhyp: assertion failed")
  }
}

///|
/// [qhyp]
pub let qhyp : FfiRepr[@proofs.QuantifiedHypothesis] = t2extffi_make_to_repr(
  t2extffi_to_qhyp,
)

///|
/// [to_bindings v]
fn t2extffi_to_bindings(v : Valexpr) -> Bindings {
  match v {
    ValInt(0) => NoBindings
    ValBlk(0, [vl]) => ImplicitBindings(to_list(to_constr, vl))
    ValBlk(1, [vl]) =>
      ExplicitBindings(
        to_list(p => to_pair(t2extffi_to_qhyp, to_constr, p), vl),
      )
    _ => abort("Tac2extffi.to_bindings: assertion failed")
  }
}

///|
/// [bindings]
pub let bindings : FfiRepr[Bindings] = t2extffi_make_to_repr(
  t2extffi_to_bindings,
)

///|
/// [to_constr_with_bindings v]
fn t2extffi_to_constr_with_bindings(v : Valexpr) -> ConstrWithBindings {
  match to_tuple(v) {
    [c, bnd] => (to_constr(c), t2extffi_to_bindings(bnd))
    _ => abort("Tac2extffi.to_constr_with_bindings: assertion failed")
  }
}

///|
/// [constr_with_bindings]
pub let constr_with_bindings : FfiRepr[ConstrWithBindings] = t2extffi_make_to_repr(
  t2extffi_to_constr_with_bindings,
)

///|
/// [val_format = Tac2dyn.Val.create "format"]
let t2extffi_val_format : @clib.DynTag[@list.List[Format]] = val_create(
  "format",
)

///|
/// [format]
pub let format : FfiRepr[@list.List[Format]] = repr_ext(t2extffi_val_format)
