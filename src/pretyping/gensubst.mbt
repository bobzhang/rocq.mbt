// Port of pretyping/gensubst.ml: substitution functions for generic
// arguments.
//
// Deviations:
// * [Gensubst] is a namespace type ([Gensubst.substitute] is
//   [Gensubst::substitute], ...).
// * The [Subst] registry stores erased functions on globalized generic
//   arguments; [register_subst0] / [substitute] convert with the witness
//   (see genarg.mbt). As in OCaml, both only accept base ([ExtraArg])
//   types, and [generic_substitute] aborts on a composite generic argument
//   ([get_arg_tag] is [assert false]).
// * The [CSubst] registry stores erased functions on [GenConstrGlb].

///|
/// Namespace for the functions of OCaml's [Gensubst] module.
pub enum Gensubst {}

///|
/// ['glb subst_fun]
pub type SubstFun[G] = (@kernel.Substitution, G) -> G

///|
/// [Subst = Register (SubstObj)], with erased objects.
let subst_register : GenRegister[
  (@kernel.Substitution, GenericArgument[GLevel]) -> GenericArgument[GLevel],
] = GenRegister::new("subst")

///|
/// [substitute wit]: the substitution function of a base generic type.
pub fn[R, G, T] Gensubst::substitute(
  wit : GenargType[R, G, T],
) -> (@kernel.Substitution, G) -> G raise {
  let f = subst_register.obj(wit)
  let w = Genarg::glbwit(wit)
  (s, x) => Genarg::out_gen(w, f(s, Genarg::in_gen(w, x)))
}

///|
/// [register_subst0 wit f]
pub fn[R, G, T] Gensubst::register_subst0(
  wit : GenargType[R, G, T],
  f : (@kernel.Substitution, G) -> G,
) -> Unit {
  let w = Genarg::glbwit(wit)
  subst_register.register0(wit, (s, g) => {
    Genarg::in_gen(
      w,
      // kept: non-raising closure type (the registered function cannot raise)
      f(s, Genarg::out_gen(w, g) catch { _ => abort("Failure: out_gen") }),
    )
  })
}

///|
/// [generic_substitute]
pub fn Gensubst::generic_substitute(
  subs : @kernel.Substitution,
  g : GenericArgument[GLevel],
) -> GenericArgument[GLevel] {
  match g.repr {
    ExtraArgType(s) => subst_register.obj_of_tag(s)(subs, g)
    _ => abort("Assert_failure: Genarg.get_arg_tag on a non-base type")
  }
}

///|
/// [CSubst = GenConstr.Register(CSubstObj)], with erased objects.
let csubst_register : GenConstrRegister[
  (@kernel.Substitution, GenConstrGlb) -> GenConstrGlb,
] = GenConstrRegister::new()

///|
/// [register_constr_subst tag f]
pub fn[R, G] Gensubst::register_constr_subst(
  tag : GenConstrTag[R, G],
  f : (@kernel.Substitution, G) -> G,
) -> Unit {
  csubst_register.register(tag.any, (subst, o) => {
    let v = match o.prj(tag) {
      Some(v) => v
      None => abort("Anomaly: Gensubst.constr_subst: ill-typed term")
    }
    let v2 = f(subst, v)
    if physical_equal(v, v2) {
      o
    } else {
      GenConstr::glb(tag, v2)
    }
  })
}

///|
/// [constr_subst]
pub fn Gensubst::constr_subst(
  subst : @kernel.Substitution,
  o : GenConstrGlb,
) -> GenConstrGlb {
  let substf = csubst_register.get(o.tag)
  substf(subst, o)
}
