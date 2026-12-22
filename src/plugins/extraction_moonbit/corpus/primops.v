(* The signed, bit and two-word operations of the primitive integers, the
   operations on the representation of the primitive floats. *)
Require Corelib.extraction.Extraction.
Require Import Corelib.extraction.ExtrMoonBitBasic Corelib.extraction.ExtrMoonBitInt63
  Corelib.extraction.ExtrMoonBitFloats Corelib.extraction.ExtrMoonBitString.
From Corelib Require Import PrimInt63 FloatClass PrimFloat PrimString.
Open Scope uint63_scope.

Inductive ints := I0 | I1 : int -> ints -> ints.
Definition m1 := 9223372036854775807. (* -1 *)
Definition m7 := 9223372036854775801. (* -7 *)
Definition minint := 4611686018427387904.
Definition b2i (b : bool) := if b then 1 else 0.
Definition c2i (c : comparison) := match c with Eq => 0 | Lt => 1 | Gt => 2 end.
Definition p2 (p : int * int) l := match p with (a, b) => I1 a (I1 b l) end.

Definition t_signed :=
  I1 (asr m7 1) (I1 (asr 7 1) (I1 (asr minint 62) (I1 (asr m1 63) (I1 (asr m1 minint)
  (I1 (divs m7 2) (I1 (divs minint m1) (I1 (divs 5 0) (I1 (mods m7 2) (I1 (mods 7 m1) (I1 (mods m7 0)
  (I1 (b2i (ltsb m1 0)) (I1 (b2i (ltsb 0 minint)) (I1 (b2i (lesb m1 m1))
  (I1 (c2i (compares m1 1)) (I1 (c2i (compares 1 m1)) (I1 (c2i (compares m7 m7)) I0)))))))))))))))).
Definition t_bits :=
  I1 (head0 0) (I1 (head0 1) (I1 (head0 minint) (I1 (tail0 0) (I1 (tail0 1) (I1 (tail0 minint) (I1 (tail0 40)
  (I1 (addmuldiv 0 5 m1) (I1 (addmuldiv 3 5 m1) (I1 (addmuldiv 63 5 9) (I1 (addmuldiv 64 5 9) (I1 (addmuldiv 62 3 6)
  (p2 (mulc m1 m1) (p2 (mulc 3 4) (p2 (diveucl m1 10) (p2 (diveucl 5 0)
  (p2 (diveucl_21 3 7 10) (p2 (diveucl_21 9 m1 m1) (p2 (diveucl_21 10 3 10) I0)))))))))))))))))).

Definition fc (c : float_comparison) := match c with FEq => 0 | FLt => 1 | FGt => 2 | FNotComparable => 3 end.
Definition cl (c : float_class) :=
  match c with PNormal => 0 | NNormal => 1 | PSubn => 2 | NSubn => 3 | PZero => 4 | NZero => 5
  | PInf => 6 | NInf => 7 | NaN => 8 end.
Definition inf := (1 / 0)%float.
Definition nan := (0 / 0)%float.
Definition mzero := (- 0)%float.
Definition tiny := next_up 0%float.
Definition huge := next_down inf.
(* a float as integers: its class, its mantissa and exponent *)
Definition fl (f : float) l :=
  let (m, e) := frshiftexp f in I1 (cl (classify f)) (I1 (normfr_mantissa m) (I1 e l)).
Definition t_fcmp :=
  I1 (fc (PrimFloat.compare 1 2)) (I1 (fc (PrimFloat.compare 2 1)) (I1 (fc (PrimFloat.compare 0 mzero)) (I1 (fc (PrimFloat.compare nan nan))
  (I1 (b2i (Leibniz.eqb 0 mzero)) (I1 (b2i (Leibniz.eqb nan nan)) (I1 (b2i (Leibniz.eqb 3 3))
  (I1 (normfr_mantissa 0.75) (I1 (normfr_mantissa 1) (I1 (normfr_mantissa (-0.5)) I0)))))))))%float.
Definition t_fl :=
  fl 1 (fl (-3) (fl 0 (fl mzero (fl inf (fl (- inf) (fl nan (fl tiny (fl (- tiny) (fl huge
  (fl (next_up 1) (fl (next_down 1) (fl (next_up (-1)) (fl (next_down mzero) (fl (next_up huge) (fl (next_up (- inf))
  (fl (next_down nan) (fl (next_down tiny) I0)))))))))))))))))%float.
Definition ld f (e : int) l := fl (ldshiftexp f e) l.
Definition t_ld :=
  ld 1%float 2101 (ld 1%float 2104 (ld 0.75%float 0 (ld 1%float 1027 (ld 1%float 1026 (ld 1.5%float 1026
  (ld 0.1%float 1031 (ld 0.3%float 1058 (ld 0.7%float 1070 (ld tiny 4201 (ld tiny m1 (ld huge 3 (ld huge 60 (ld (-1)%float 4000 (ld inf 5 (ld 1.1%float 3124 I0))))))))))))))).

Definition s0 : string := "abcdef"%pstring.
Definition t_str :=
  I1 (PrimString.length (PrimString.sub s0 4 9)) (I1 (PrimString.get (PrimString.sub s0 2 3) 1)
  (I1 (PrimString.length (PrimString.sub s0 9 1)) (I1 (c2i (PrimString.compare s0 "abd"%pstring))
  (I1 (c2i (PrimString.compare "b"%pstring s0)) (I1 (c2i (PrimString.compare (PrimString.sub s0 0 2) "ab"%pstring)) I0))))).

Extraction "primops.mbt" t_signed t_bits t_fcmp t_fl t_ld t_str.
