// Port of kernel/cPrimitives.ml (operations; typing info in primitives_typing.mbt).

///|
/// CPrimitives.t
#derive(Eq, Compare, Hash, Debug)
pub(all) enum CPrimitive {
  Int63head0
  Int63tail0
  Int63add
  Int63sub
  Int63mul
  Int63div
  Int63mod
  Int63divs
  Int63mods
  Int63lsr
  Int63lsl
  Int63asr
  Int63land
  Int63lor
  Int63lxor
  Int63addc
  Int63subc
  Int63addCarryC
  Int63subCarryC
  Int63mulc
  Int63diveucl
  Int63div21
  Int63addMulDiv
  Int63eq
  Int63lt
  Int63le
  Int63lts
  Int63les
  Int63compare
  Int63compares
  Float64opp
  Float64abs
  Float64eq
  Float64lt
  Float64le
  Float64compare
  Float64equal
  Float64classify
  Float64add
  Float64sub
  Float64mul
  Float64div
  Float64sqrt
  Float64ofUint63
  Float64normfr_mantissa
  Float64frshiftexp
  Float64ldshiftexp
  Float64next_up
  Float64next_down
  Arraymake
  Arrayget
  Arraydefault
  Arrayset
  Arraycopy
  Arraylength
  Stringmake
  Stringlength
  Stringget
  Stringsub
  Stringcat
  Stringcompare
}

///|
/// CPrimitives.parse
pub fn CPrimitive::parse(s : String) -> CPrimitive? {
  match s {
    "int63_head0" => Some(Int63head0)
    "int63_tail0" => Some(Int63tail0)
    "int63_add" => Some(Int63add)
    "int63_sub" => Some(Int63sub)
    "int63_mul" => Some(Int63mul)
    "int63_div" => Some(Int63div)
    "int63_mod" => Some(Int63mod)
    "int63_divs" => Some(Int63divs)
    "int63_mods" => Some(Int63mods)
    "int63_lsr" => Some(Int63lsr)
    "int63_lsl" => Some(Int63lsl)
    "int63_asr" => Some(Int63asr)
    "int63_land" => Some(Int63land)
    "int63_lor" => Some(Int63lor)
    "int63_lxor" => Some(Int63lxor)
    "int63_addc" => Some(Int63addc)
    "int63_subc" => Some(Int63subc)
    "int63_addcarryc" => Some(Int63addCarryC)
    "int63_subcarryc" => Some(Int63subCarryC)
    "int63_mulc" => Some(Int63mulc)
    "int63_diveucl" => Some(Int63diveucl)
    "int63_div21" => Some(Int63div21)
    "int63_addmuldiv" => Some(Int63addMulDiv)
    "int63_eq" => Some(Int63eq)
    "int63_lt" => Some(Int63lt)
    "int63_le" => Some(Int63le)
    "int63_lts" => Some(Int63lts)
    "int63_les" => Some(Int63les)
    "int63_compare" => Some(Int63compare)
    "int63_compares" => Some(Int63compares)
    "float64_opp" => Some(Float64opp)
    "float64_abs" => Some(Float64abs)
    "float64_eq" => Some(Float64eq)
    "float64_lt" => Some(Float64lt)
    "float64_le" => Some(Float64le)
    "float64_compare" => Some(Float64compare)
    "float64_equal" => Some(Float64equal)
    "float64_classify" => Some(Float64classify)
    "float64_add" => Some(Float64add)
    "float64_sub" => Some(Float64sub)
    "float64_mul" => Some(Float64mul)
    "float64_div" => Some(Float64div)
    "float64_sqrt" => Some(Float64sqrt)
    "float64_of_uint63" => Some(Float64ofUint63)
    "float64_normfr_mantissa" => Some(Float64normfr_mantissa)
    "float64_frshiftexp" => Some(Float64frshiftexp)
    "float64_ldshiftexp" => Some(Float64ldshiftexp)
    "float64_next_up" => Some(Float64next_up)
    "float64_next_down" => Some(Float64next_down)
    "array_make" => Some(Arraymake)
    "array_get" => Some(Arrayget)
    "array_default" => Some(Arraydefault)
    "array_set" => Some(Arrayset)
    "array_length" => Some(Arraylength)
    "array_copy" => Some(Arraycopy)
    "string_make" => Some(Stringmake)
    "string_length" => Some(Stringlength)
    "string_get" => Some(Stringget)
    "string_sub" => Some(Stringsub)
    "string_cat" => Some(Stringcat)
    "string_compare" => Some(Stringcompare)
    _ => None
  }
}

///|
/// CPrimitives.to_string
pub fn CPrimitive::to_string(self : CPrimitive) -> String {
  match self {
    Int63head0 => "head0"
    Int63tail0 => "tail0"
    Int63add => "add"
    Int63sub => "sub"
    Int63mul => "mul"
    Int63div => "div"
    Int63mod => "rem"
    Int63divs => "divs"
    Int63mods => "rems"
    Int63lsr => "l_sr"
    Int63lsl => "l_sl"
    Int63asr => "a_sr"
    Int63land => "l_and"
    Int63lor => "l_or"
    Int63lxor => "l_xor"
    Int63addc => "addc"
    Int63subc => "subc"
    Int63addCarryC => "addCarryC"
    Int63subCarryC => "subCarryC"
    Int63mulc => "mulc"
    Int63diveucl => "diveucl"
    Int63div21 => "div21"
    Int63addMulDiv => "addMulDiv"
    Int63eq => "eq"
    Int63lt => "lt"
    Int63le => "le"
    Int63lts => "lts"
    Int63les => "les"
    Int63compare => "compare"
    Int63compares => "compares"
    Float64opp => "fopp"
    Float64abs => "fabs"
    Float64eq => "feq"
    Float64lt => "flt"
    Float64le => "fle"
    Float64compare => "fcompare"
    Float64equal => "fequal"
    Float64classify => "fclassify"
    Float64add => "fadd"
    Float64sub => "fsub"
    Float64mul => "fmul"
    Float64div => "fdiv"
    Float64sqrt => "fsqrt"
    Float64ofUint63 => "float_of_int"
    Float64normfr_mantissa => "normfr_mantissa"
    Float64frshiftexp => "frshiftexp"
    Float64ldshiftexp => "ldshiftexp"
    Float64next_up => "next_up"
    Float64next_down => "next_down"
    Arraymake => "arraymake"
    Arrayget => "arrayget"
    Arraydefault => "arraydefault"
    Arrayset => "arrayset"
    Arraycopy => "arraycopy"
    Arraylength => "arraylength"
    Stringmake => "string_make"
    Stringlength => "string_length"
    Stringget => "string_get"
    Stringsub => "string_sub"
    Stringcat => "string_cat"
    Stringcompare => "string_compare"
  }
}

///|
/// CPrimitives.const
#derive(Eq, Compare, Hash, Debug)
pub(all) enum CPrimConst {
  Arraymaxlength
  Stringmaxlength
}
