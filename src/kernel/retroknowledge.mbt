// Port of kernel/retroknowledge.ml

///|
/// Retroknowledge.retroknowledge: registered primitive types/inductives.
#derive(Eq, Debug)
pub(all) struct Retroknowledge {
  retro_int63 : Constant?
  retro_float64 : Constant?
  retro_string : Constant?
  retro_array : Constant?
  retro_bool : (Constructor, Constructor)?
  retro_carry : (Constructor, Constructor)?
  retro_pair : Constructor?
  retro_cmp : (Constructor, Constructor, Constructor)?
  retro_f_cmp : (Constructor, Constructor, Constructor, Constructor)?
  /// PNormal, NNormal, PSubn, NSubn, PZero, NZero, PInf, NInf, NaN
  retro_f_class : Array[Constructor]?
}

///|
pub let retroknowledge_empty : Retroknowledge = {
  retro_int63: None,
  retro_float64: None,
  retro_string: None,
  retro_array: None,
  retro_bool: None,
  retro_carry: None,
  retro_pair: None,
  retro_cmp: None,
  retro_f_cmp: None,
  retro_f_class: None,
}

///|
/// CPrimitives.prim_type (erased)
#derive(Eq, Debug)
pub(all) enum PrimType {
  PT_int63
  PT_float64
  PT_string
  PT_array
}

///|
/// CPrimitives.prim_ind (erased)
#derive(Eq, Debug)
pub(all) enum PrimInd {
  PIT_bool
  PIT_carry
  PIT_pair
  PIT_cmp
  PIT_f_cmp
  PIT_f_class
}

///|
/// Retroknowledge.action
#derive(Eq, Debug)
pub(all) enum RetroAction {
  Register_ind(PrimInd, Inductive)
  Register_type(PrimType, Constant)
}
