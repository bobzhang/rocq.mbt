(* Closed constructor terms (shared top-level constants), constants
   computed once, and matches on options and pairs in universal code. *)
Require Corelib.extraction.Extraction.
Require Import Corelib.extraction.ExtrMoonBitBasic Corelib.extraction.ExtrMoonBitInt63
  Corelib.extraction.ExtrMoonBitString.
From Corelib Require Import PrimInt63 PrimString.
Open Scope pstring_scope.

(* literals that contain the delimiters of the printed code *)
Inductive tok := Lit : string -> tok | Two : tok -> tok -> tok | Num : nat -> tok | End.
Definition toks : list tok :=
  cons (Two (Lit "a, b(") (Lit ")]"""))
    (cons (Two (Lit "\") (Num 3)) (cons (Lit "'(") (cons (Lit "a, b(") nil))).
Fixpoint size (t : tok) : nat :=
  match t with Two a b => S (size a + size b) | Num n => n | _ => 1 end.
Fixpoint show (t : tok) : string :=
  match t with
  | Lit s => s
  | Two a b => PrimString.cat (show a) (show b)
  | Num _ => "#"
  | End => ""
  end.
Fixpoint concat (l : list tok) : string :=
  match l with nil => "" | cons t l => PrimString.cat (show t) (PrimString.cat "|" (concat l)) end.
Fixpoint sizes (l : list tok) : nat :=
  match l with nil => 0 | cons t l => size t + sizes l end.
Definition t_show := concat toks.
Definition t_size := sizes toks.

(* the same term at two types; one term inside another *)
Definition same_nat : list nat := cons 2 (cons 2 nil).
Definition same_opt : list (option nat) := cons (Some 2) (cons None (cons (Some 2) nil)).
Fixpoint sum (l : list nat) := match l with nil => 0 | cons x l => x + sum l end.
Definition t_same := sum same_nat + match same_opt with cons (Some n) (cons None _) => n | _ => 0 end.

(* casts: universal code, with options and pairs built and matched there *)
Definition ty (b : bool) : Type := if b then nat else bool.
Definition val (b : bool) : ty b := match b with true => 5 | false => true end.
Definition cast (b : bool) (o : option (ty b * nat)) : option (nat * ty b) :=
  match o with
  | Some (x, S n) => Some (n, x)
  | Some (_, O) => None
  | None => Some (9, val b)
  end.
Definition fst_or (d : nat) (o : option (nat * ty true)) : nat :=
  match o with Some (S n, x) => n + x | Some (O, x) => x | None => d end.
Definition t_cast1 := fst_or 100 (cast true (Some (3, 4))).
Definition t_cast2 := fst_or 100 (cast true (Some (3, 0))).
Definition t_cast3 := fst_or 100 (cast true None).
Definition t_cast4 : bool := match cast false None with Some (_, b) => b | None => false end.

(* an enumeration computed once; coinductive constants that use themselves *)
Inductive color := Red | Green | Blue.
Definition next (c : color) := match c with Red => Green | Green => Blue | Blue => Red end.
Definition c0 : color := next (next Red).
Definition color_nat (c : color) := match c with Red => 0 | Green => 1 | Blue => 2 end.
Definition t_color := color_nat c0 + color_nat (next c0).
CoInductive str := Cons : color -> str -> str.
CoFixpoint rgb : str := Cons Red (Cons Green (Cons Blue rgb)).
Fixpoint nth (n : nat) (s : str) : color :=
  match s with Cons c s => match n with O => c | S n => nth n s end end.
Definition t_nth := color_nat (nth 5 rgb) + color_nat (nth 7 rgb).

Fixpoint to_int (n : nat) : int :=
  match n with O => 0%uint63 | S n => PrimInt63.add 1%uint63 (to_int n) end.
Definition ints := (to_int t_size, to_int t_same, to_int t_cast1, to_int t_cast2).
Definition ints2 := (to_int t_cast3, t_cast4, to_int t_color, to_int t_nth).

Example e1 : ints = (10%uint63, 6%uint63, 5%uint63, 100%uint63) := eq_refl.
Example e2 : ints2 = (13%uint63, true, 2%uint63, 3%uint63) := eq_refl.

Extraction "closed.mbt" t_show ints ints2.
