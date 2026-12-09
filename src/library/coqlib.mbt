// Port of library/coqlib.ml: deprecated alias of Rocqlib (since 9.0).
//
// OCaml's [Coqlib] includes [Rocqlib]; the functions of rocqlib.mbt live in
// the same package, so only the renamed types and builders are defined here.

///|
/// Coqlib.coq_sigma_data (deprecated): use [RocqSigmaData].
pub type CoqSigmaData = RocqSigmaData

///|
/// Coqlib.coq_eq_data (deprecated): use [RocqEqData].
pub type CoqEqData = RocqEqData

///|
/// Coqlib.build_coq_eq_data (deprecated): use [build_rocq_eq_data].
#deprecated("(9.0) Use build_rocq_eq_data")
pub fn build_coq_eq_data() -> RocqEqData raise NotFoundRef {
  build_rocq_eq_data()
}

///|
/// Coqlib.build_coq_identity_data (deprecated): use
/// [build_rocq_identity_data].
#deprecated("(9.0) Use build_rocq_identity_data")
pub fn build_coq_identity_data() -> RocqEqData raise NotFoundRef {
  build_rocq_identity_data()
}

///|
/// Coqlib.build_coq_jmeq_data (deprecated): use [build_rocq_jmeq_data].
#deprecated("(9.0) Use build_rocq_jmeq_data")
pub fn build_coq_jmeq_data() -> RocqEqData raise NotFoundRef {
  build_rocq_jmeq_data()
}
