(* Primitive strings (Bytes). *)
Require Corelib.extraction.Extraction.
Require Import Corelib.extraction.ExtrMoonBitBasic Corelib.extraction.ExtrMoonBitInt63
  Corelib.extraction.ExtrMoonBitString.
From Corelib Require Import PrimInt63 PrimString.
Open Scope pstring_scope.

Definition hello : string := "Hello".
Definition t_cat := PrimString.cat hello (PrimString.cat ", " "world!").
Definition t_len := PrimString.length t_cat.
Definition t_sub := PrimString.sub t_cat 7%uint63 5%uint63.
Definition t_get := PrimString.get hello 1%uint63.
Definition t_cmp := (PrimString.compare "abc" "abd", PrimString.compare "abc" "ab", PrimString.eqb "x" "x").
Definition t_make := PrimString.make 3%uint63 65%uint63.
Definition t_esc := "tab	quote"" backslash\".

Example e_len : t_len = 13%uint63 := eq_refl.

Extraction "strings.mbt" t_cat t_len t_sub t_get t_cmp t_make t_esc.
