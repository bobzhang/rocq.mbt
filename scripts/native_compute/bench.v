(** Timings of native_compute, vm_compute and lazy (run by
    scripts/native_compute.sh bench). The native_compute timings include
    the compilation of the dependencies (once per session) and, for the
    first query, the instantiation of the runtime. *)
From Corelib Require Import PrimInt63 BinNums PosDef IntDef.

Definition pow2 k := Nat.iter k xO xH.

(** Int63 arithmetic: a loop of 2^18 iterations *)
Definition step (p : int * int) : int * int :=
  let (i, acc) := p in
  (PrimInt63.add i 1, PrimInt63.mod (PrimInt63.add acc (PrimInt63.mul i i)) 1000000007).
Definition int_loop k := snd (Pos.iter step (0, 0)%uint63 (pow2 k)).
Time Eval native_compute in int_loop 18.
Time Eval vm_compute in int_loop 18.
Time Eval lazy in int_loop 18.

(** Binary integers: 3^3000 modulo a prime *)
Definition z n := Z.of_nat n.
Definition zpow := Z.modulo (Z.pow (z 3) (z 3000)) (Z.sub (Z.pow (z 2) (z 61)) (z 1)).
Time Eval native_compute in zpow.
Time Eval vm_compute in zpow.
Time Eval lazy in zpow.

(** Unary naturals: building and consuming a list *)
Fixpoint upto n := match n with O => nil | S m => cons n (upto m) end.
Fixpoint sum l := match l with nil => 0 | cons x l => x + sum l end.
Definition nat_sum := Nat.modulo (sum (upto 2000)) 1000.
Time Eval native_compute in nat_sum.
Time Eval vm_compute in nat_sum.
Time Eval lazy in nat_sum.

(** Higher-order functions: Church numerals *)
Definition church := forall A : Type, (A -> A) -> A -> A.
Definition cmul (m n : church) : church := fun A f => m A (n A f).
Definition c2 : church := fun A f x => f (f x).
Definition c16 := cmul c2 (cmul c2 (cmul c2 c2)).
Definition church_count := c16 int (fun i => PrimInt63.add i 1) 0%uint63.
Definition church_big := cmul c16 (cmul c16 (cmul c16 c16)) int (fun i => PrimInt63.add i 1) 0%uint63.
Time Eval native_compute in church_big.
Time Eval vm_compute in church_big.
Time Eval lazy in church_big.
