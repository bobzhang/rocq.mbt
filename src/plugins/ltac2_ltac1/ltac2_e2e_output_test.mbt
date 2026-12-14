// Tests generated from upstream's test-suite/output/ltac2*.v and their
// .out files (verbatim; see ltac2_e2e_test.mbt).

///|
/// test-suite/output/ltac2_abstract.v (verbatim), expected output from ltac2_abstract.out
test "ltac2 e2e: output/ltac2_abstract.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|
    #|Module AbstractType.
    #|  (* redundant, maybe should be an error? *)
    #|  #[abstract] Ltac2 Type t.
    #|End AbstractType.
    #|
    #|Module DefinedType.
    #|  Module M.
    #|    #[abstract] Ltac2 Type t := int.
    #|
    #|    Ltac2 foo (x:t) : t := Int.add x 1.
    #|
    #|    Ltac2 make (x:int) : t := x.
    #|    Ltac2 repr (x:t) : int := x.
    #|
    #|    Ltac2 three : t := 3.
    #|  End M.
    #|
    #|  Fail Ltac2 nope : M.t := 0.
    #|
    #|  Ltac2 ok () : M.t := M.make 0.
    #|
    #|  Ltac2 Eval ok ().
    #|
    #|  Import M.
    #|
    #|  Fail Ltac2 nope : M.t := 0.
    #|
    #|  Ltac2 Eval repr (foo (make 1)).
    #|
    #|  Print foo.
    #|  Print three.
    #|
    #|  Ltac2 Eval three.
    #|End DefinedType.
    #|
    #|Module AlgebraicType.
    #|  Module M.
    #|    #[abstract] Ltac2 Type t := [ A | B (int option) ].
    #|
    #|    Ltac2 a := A.
    #|    Ltac2 is_b x := match x with B _ => true | _ => false end.
    #|    Ltac2 get_b def x := match x with B (Some x) => x | _ => def end.
    #|  End M.
    #|
    #|  Fail Ltac2 Eval M.A.
    #|
    #|  Fail Ltac2 Eval fun x => match x with M.A => true | _ => false end.
    #|
    #|  Ltac2 Eval M.a.
    #|
    #|  Ltac2 Eval M.is_b M.a.
    #|
    #|  Print M.a.
    #|  Print M.is_b.
    #|  Print M.get_b.
    #|End AlgebraicType.
    #|
    #|Module RecordType.
    #|  Module M.
    #|    #[abstract] Ltac2 Type 'a t := { mutable p : 'a }.
    #|
    #|    Ltac2 make x := { p := x }.
    #|    Ltac2 set x v := x.(p) := v.
    #|    Ltac2 p x := x.(p).
    #|  End M.
    #|
    #|  Ltac2 Eval M.make 0.
    #|
    #|  Import M.
    #|
    #|  Fail Ltac2 Eval { p := 0 }.
    #|
    #|  Fail Ltac2 Eval fun x => x.(p).
    #|
    #|  Ltac2 Eval make 42.
    #|
    #|  Ltac2 Eval p (make 42).
    #|
    #|  Fail Ltac2 Eval Int.add (p (make true)) 0.
    #|
    #|  Print make.
    #|  Print p.
    #|  Print set.
    #|End RecordType.
    #|
    #|Module ExtensibleType.
    #|  Module M.
    #|    (* TODO figure out what this should do, error until then. *)
    #|    Fail #[abstract] Ltac2 Type t := [ .. ].
    #|
    #|    (* Ltac2 Type t ::= [ E | E' ]. *)
    #|
    #|    (* Fail #[abstract] Ltac2 Type t ::= [ F ]. *)
    #|
    #|    (* Ltac2 e := E. *)
    #|
    #|    (* Ltac2 is_e x := match x with E => true | _ => false end. *)
    #|  End M.
    #|
    #|  (* Import M. *)
    #|  (* Ltac2 Eval E. *)
    #|
    #|  (* Ltac2 Eval match E with E => true | _ => false end. *)
    #|
    #|  (* Fail Ltac2 Type t ::= [ F ]. *)
    #|
    #|  (* add more tests once we have something to test *)
    #|End ExtensibleType.
  let expected =
    #|File "./output/ltac2_abstract.v", line 20, characters 27-28:
    #|The command has indeed failed with message:
    #|This expression has type int but an expression was expected of type 
    #|M.t
    #|- : M.t = <abstr>
    #|File "./output/ltac2_abstract.v", line 28, characters 27-28:
    #|The command has indeed failed with message:
    #|This expression has type int but an expression was expected of type 
    #|t
    #|- : int = 2
    #|Ltac2 foo : t -> t
    #|      foo := fun x => Int.add x 1
    #|Ltac2 three : t
    #|      three := 3
    #|- : t = <abstr>
    #|File "./output/ltac2_abstract.v", line 47, characters 18-21:
    #|The command has indeed failed with message:
    #|Unbound constructor M.A
    #|File "./output/ltac2_abstract.v", line 49, characters 40-43:
    #|The command has indeed failed with message:
    #|Unbound constructor M.A
    #|- : M.t = <abstr>
    #|- : bool = false
    #|Ltac2 M.a : M.t
    #|      M.a := <abstr>
    #|Ltac2 M.is_b : M.t -> bool
    #|      M.is_b := fun x => match x with
    #|                         <abstr>
    #|                         end
    #|Ltac2 M.get_b : int -> M.t -> int
    #|      M.get_b := fun def x => match x with
    #|                              | <abstr> => x
    #|                              | _ => def
    #|                              end
    #|- : int M.t = <abstr>
    #|File "./output/ltac2_abstract.v", line 73, characters 20-21:
    #|The command has indeed failed with message:
    #|p is not a projection
    #|File "./output/ltac2_abstract.v", line 75, characters 30-31:
    #|The command has indeed failed with message:
    #|p is not a projection
    #|- : int t = <abstr>
    #|- : int = 42
    #|File "./output/ltac2_abstract.v", line 81, characters 27-40:
    #|The command has indeed failed with message:
    #|This expression has type bool but an expression was expected of type 
    #|int
    #|Ltac2 make : 'a -> 'a t
    #|      make := fun x => <abstr>
    #|Ltac2 p : 'a t -> 'a
    #|      p := fun x => <abstr>
    #|Ltac2 set : 'a t -> 'a -> unit
    #|      set := fun x v => <abstr>
    #|File "./output/ltac2_abstract.v", line 91, characters 32-33:
    #|The command has indeed failed with message:
    #|Open types currently do not support #[abstract].
  l2e2e_output("ltac2_abstract", src, expected)
}

///|
/// test-suite/output/ltac2_anomaly_backtrace.v (verbatim), expected output from ltac2_anomaly_backtrace.out
test "ltac2 e2e: output/ltac2_anomaly_backtrace.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|Ltac2 foo () := let v := Constr.Unsafe.make (Constr.Unsafe.Rel -1) in
    #|                let x := Constr.Binder.make None 'True in
    #|                let vv := Constr.Unsafe.make (Constr.Unsafe.App v (Array.of_list [v])) in
    #|                let f := Constr.Unsafe.make (Constr.Unsafe.Lambda x vv) in
    #|                let ff := Constr.Unsafe.make (Constr.Unsafe.App f (Array.of_list [f])) in
    #|                Std.eval_hnf ff.
    #|Set Ltac2 Backtrace.
    #|Ltac2 Eval foo ().
    #|(* Error: Anomaly "Uncaught exception Not_found."
    #|Please report at http://coq.inria.fr/bugs/.
    #|*)
  let expected =
    #|File "./output/ltac2_anomaly_backtrace.v", line 9, characters 0-18:
    #|Error: Anomaly "Uncaught exception Not_found."
    #|Please report at http://rocq-prover.org/bugs/.
    #|Backtrace:
    #|Call foo
    #|Call Std.eval_hnf
    #|Prim <rocq-runtime.plugins.ltac2:reduce_constr>
    #|
    #|
    #|
    #|coqc exited with code 129
  l2e2e_output("ltac2_anomaly_backtrace", src, expected)
}

///|
/// test-suite/output/ltac2_bt.v (verbatim), expected output from ltac2_bt.out
test "ltac2 e2e: output/ltac2_bt.v" {
  let src =
    #|From Ltac2 Require Import Ltac2.
    #|Set Ltac2 Backtrace.
    #|
    #|Ltac2 f () := Control.zero (Invalid_argument None).
    #|
    #|Goal True.
    #|Proof.
    #|  Fail Control.plus f (fun e => Control.zero e).
    #|  Fail Control.plus f (fun e => Control.throw e).
    #|  Fail Control.plus_bt f (fun e bt => Control.zero_bt e bt).
    #|  Fail Control.plus_bt f (fun e bt => Control.throw_bt e bt).
    #|Abort.
    #|
    #|(* based on #21312 *)
    #|Ltac2 print_stack () := Message.print (Message.of_exninfo (Control.current_exninfo())).
    #|
    #|Ltac2 g () := print_stack ().
    #|Ltac2 h () := g ().
    #|
    #|Goal True.
    #|Proof.
    #|  h ().
    #|Abort.
  let expected =
    #|File "./output/ltac2_bt.v", line 8, characters 2-48:
    #|The command has indeed failed with message:
    #|Uncaught Ltac2 exception: Invalid_argument None
    #|Backtrace:
    #|Prim <rocq-runtime.plugins.ltac2:plus>
    #|Call <fun>
    #|Prim <rocq-runtime.plugins.ltac2:zero>
    #|
    #|File "./output/ltac2_bt.v", line 9, characters 2-49:
    #|The command has indeed failed with message:
    #|Uncaught Ltac2 exception: Invalid_argument None
    #|Backtrace:
    #|Prim <rocq-runtime.plugins.ltac2:plus>
    #|Call <fun>
    #|Prim <rocq-runtime.plugins.ltac2:throw>
    #|
    #|File "./output/ltac2_bt.v", line 10, characters 2-60:
    #|The command has indeed failed with message:
    #|Uncaught Ltac2 exception: Invalid_argument None
    #|Backtrace:
    #|Prim <rocq-runtime.plugins.ltac2:plus_bt>
    #|Call f
    #|Prim <rocq-runtime.plugins.ltac2:zero>
    #|
    #|File "./output/ltac2_bt.v", line 11, characters 2-61:
    #|The command has indeed failed with message:
    #|Uncaught Ltac2 exception: Invalid_argument None
    #|Backtrace:
    #|Prim <rocq-runtime.plugins.ltac2:plus_bt>
    #|Call f
    #|Prim <rocq-runtime.plugins.ltac2:zero>
    #|
    #|
    #|Backtrace:
    #|Call h
    #|Call g
    #|Call print_stack
    #|Prim <rocq-runtime.plugins.ltac2:current_exninfo>
    #|
  l2e2e_output("ltac2_bt", src, expected)
}

///|
/// test-suite/output/ltac2_check_globalize.v (verbatim), expected output from ltac2_check_globalize.out
test "ltac2 e2e: output/ltac2_check_globalize.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|
    #|Unset Ltac2 Typed Notations.
    #|
    #|Ltac2 Notation "foo" := ().
    #|
    #|Ltac2 Globalize foo.
    #|
    #|Ltac2 Check foo.
    #|
    #|Ltac2 Check (fun x => x : 'a -> 'a).
    #|
    #|Ltac2 Globalize (() ()).
    #|
    #|Ltac2 Notation "bar" := (1,2).
    #|
    #|(* check that CTacApp nodes don't get merged or that we handle merging them correctly. *)
    #|Ltac2 Globalize bar 3.
    #|
    #|Ltac2 Globalize let x := () in x ().
    #|
    #|Fail Ltac2 Check let x := () in x ().
    #|
    #|Ltac2 Notation "complicated_typing" x(tactic) :=
    #|  let _ := x 1 in
    #|  let _ := x "" in
    #|  ().
    #|
    #|Ltac2 Globalize complicated_typing (fun x => x).
    #|
    #|Ltac2 Check complicated_typing (fun x => x).
    #|
    #|Ltac2 Globalize
    #|  let accu := { contents := [] } in
    #|  complicated_typing (fun x => accu.(contents) := x :: accu.(contents));
    #|  accu.(contents).
    #|
    #|Fail Ltac2 Check
    #|  let accu := { contents := [] } in
    #|  complicated_typing (fun x => accu.(contents) := x :: accu.(contents));
    #|  accu.(contents).
    #|
    #|Ltac2 Globalize lazy_match! goal with
    #|  | [h: _ |- _] => (* lots of code... *) Std.clear h (* more code... *)
    #|  | [|- _] => (* lots of code... *) ()
    #|  end.
    #|
    #|Ltac2 Globalize constr:(ltac2:(foo)).
  let expected =
    #|()
    #|() : unit
    #|fun x => x : 'a -> 'a
    #|() ()
    #|(1, 2) 3
    #|let x := () in
    #|x ()
    #|File "./output/ltac2_check_globalize.v", line 22, characters 32-33:
    #|The command has indeed failed with message:
    #|This expression has type unit. It is not a function and cannot be applied.
    #|let x := fun x => x in
    #|let _ := x 1 in
    #|let _ := x "" in
    #|()
    #|let x := fun x => x in
    #|let _ := x 1 in
    #|let _ := x "" in
    #|() : unit
    #|let accu := { contents := [] } in
    #|let _ :=
    #|  let x := fun x => accu.(contents) := (x :: accu.(contents)) in
    #|  let _ := x 1 in
    #|  let _ := x "" in
    #|  ()
    #|in
    #|accu.(contents)
    #|File "./output/ltac2_check_globalize.v", line 38, characters 0-144:
    #|The command has indeed failed with message:
    #|This expression has type string but an expression was expected of type 
    #|int
    #|let m :=
    #|  [(([(None, (Pattern.MatchPattern, pat:(_)))],
    #|      (Pattern.MatchPattern, pat:(_))),
    #|     (fun h =>
    #|      let h := Array.get h 0 in
    #|      fun _ => fun _ => fun _ => fun _ => Std.clear h));
    #|    (([], (Pattern.MatchPattern, pat:(_))),
    #|      (fun _ => fun _ => fun _ => fun _ => fun _ => ()))]
    #|in
    #|Pattern.lazy_goal_match0 false m
    #|constr:(ltac2:(()))
  l2e2e_output("ltac2_check_globalize", src, expected)
}

///|
/// test-suite/output/ltac2_deprecated.v (verbatim), expected output from ltac2_deprecated.out
test "ltac2 e2e: output/ltac2_deprecated.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|
    #|#[deprecated(note="test_definition")]
    #|Ltac2 foo := ().
    #|
    #|#[deprecated(note="test_notation")]
    #|Ltac2 Abbreviation bar := ().
    #|
    #|#[deprecated(note="test_external")]
    #|Ltac2 @ external qux : 'a array -> int := "rocq-runtime.plugins.ltac2" "array_length".
    #|(* Randomly picked external function *)
    #|
    #|Ltac2 Eval foo.
    #|Ltac2 Eval bar.
    #|Ltac2 Eval qux.
  let expected =
    #|File "./output/ltac2_deprecated.v", line 13, characters 11-14:
    #|Warning: Ltac2 definition foo is deprecated. test_definition
    #|[deprecated-ltac2-definition,deprecated,default]
    #|- : unit = ()
    #|File "./output/ltac2_deprecated.v", line 14, characters 11-14:
    #|Warning: Ltac2 abbreviation bar is deprecated. test_notation
    #|[deprecated-ltac2-abbreviation,deprecated,default]
    #|- : unit = ()
    #|File "./output/ltac2_deprecated.v", line 15, characters 11-14:
    #|Warning: Ltac2 definition qux is deprecated. test_external
    #|[deprecated-ltac2-definition,deprecated,default]
    #|- : 'a array -> int = <fun>
  l2e2e_output("ltac2_deprecated", src, expected)
}

///|
/// test-suite/output/ltac2_hyp_var.v (verbatim), expected output from ltac2_hyp_var.out
test "ltac2 e2e: output/ltac2_hyp_var.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|
    #|Fail Check $hyp:id.
    #|
    #|Ltac2 Eval let id := @x in '(fun (x:nat) (x : bool) => eq_refl : (x, &x) = (x, $hyp:id)).
    #|
    #|Fail Ltac2 Eval let id := @x in '$hyp:id.
    #|Fail Ltac2 Eval let id := @x in '(fun x : nat => $hyp:id : bool).
    #|
    #|Ltac2 Eval let id := @x in constr:(fun x => $hyp:id : nat).
    #|
    #|Section S.
    #|  Variable x : nat.
    #|
    #|  Ltac2 Eval let id := @x in '(fun x : bool => eq_refl : (x, &x) = (x, $hyp:id)).
    #|
    #|  Ltac2 Eval let id := @x in '($hyp:id : nat).
    #|  Fail Ltac2 Eval let id := @x in '($hyp:id : bool).
    #|End S.
    #|
    #|Set Mangle Names.
    #|
    #|Ltac2 Eval let id := @x in '(fun (x:nat) (x:bool) => eq_refl : &x = $hyp:id :> bool).
    #|
    #|Ltac2 Eval let id := @_1 in '(fun (x:nat) (x:bool) => eq_refl : &_1 = $hyp:id :> nat).
  let expected =
    #|File "./output/ltac2_hyp_var.v", line 3, characters 16-18:
    #|The command has indeed failed with message:
    #|Unbound value id
    #|- : constr = constr:(fun (_ : nat) (x : bool) => eq_refl : (x, x) = (x, x))
    #|File "./output/ltac2_hyp_var.v", line 7, characters 33-40:
    #|The command has indeed failed with message:
    #|Hypothesis "x" (value of ltac2 variable "id") not found.
    #|File "./output/ltac2_hyp_var.v", line 8, characters 49-56:
    #|The command has indeed failed with message:
    #|In environment
    #|x : nat
    #|The term "x" has type "nat" while it is expected to have type "bool".
    #|- : constr = constr:(fun x : nat => x : nat)
    #|- : constr = constr:(fun x0 : bool => eq_refl : (x0, x) = (x0, x))
    #|- : constr = constr:(x : nat)
    #|File "./output/ltac2_hyp_var.v", line 18, characters 36-43:
    #|The command has indeed failed with message:
    #|In environment
    #|x : nat
    #|The term "x" has type "nat" while it is expected to have type "bool".
    #|- : constr = constr:(fun (_ : nat) (_0 : bool) => eq_refl : _0 = _0)
    #|- : constr = constr:(fun (_0 : nat) (_ : bool) => eq_refl : _0 = _0)
  l2e2e_output("ltac2_hyp_var", src, expected)
}

///|
/// test-suite/output/ltac2_match.v (verbatim), expected output from ltac2_match.out
test "ltac2 e2e: output/ltac2_match.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|
    #|Ltac2 Type rec autre :=
    #|[  C | D | E (autre) | F (autre, autre) | H (autre) | I | J | K (string) ].
    #|
    #|Ltac2 rec autre x := match x with
    #|| C,_,_ => 1
    #|| _,C,_ => 2
    #|| D,D,_ => 3
    #|| (D|(F _ _)|(H _)|K _),_,_ => 4
    #|| (_, (D|I|E _|F _ _|H _|K _), _) => 8
    #|| (J,J,((C|D) as x |E x|F _ x)) | (J,_,((C|J) as x)) => autre (x,x,x)
    #|| (J, J, (I|H _|K _)) => 9
    #|| I,_,_ => 6
    #|| E _,_,_ => 7
    #|end.
    #|
    #|
    #|
    #|Ltac2 Type t_l := [A | B].
    #|
    #|Ltac2 f x := match x with
    #|  |  _, _, _, _, _, _, _, _, _, _, _, _, _, B, _, _ => "0"
    #|  |  _, _, _, B, A, _, _, _, _, _, _, _, _, _, _, _ => "1"
    #|  |  _, _, _, B, _, A, _, _, A, _, _, _, _, _, _, _ => "2"
    #|  |  _, _, _, _, _, _, _, _, _, _, B, A, _, A, _, _ => "3"
    #|  |  _, _, _, _, _, _, _, B, _, _, _, _, B, _, A, A => "4"
    #|  |  A, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => "5"
    #|  |  _, _, _, _, _, _, _, B, _, B, _, _, _, _, _, _ => "6"
    #|  |  _, B, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => "7"
    #|  |  _, A, A, _, A, _, B, _, _, _, _, _, _, _, _, B => "8"
    #|  |  _, _, _, _, B, _, _, _, _, _, _, _, _, _, B, _ => "9"
    #|  |  _, _, _, _, _, _, _, _, _, _, _, B, _, _, _, _ => "10"
    #|  |  _, _, _, _, _, A, _, _, _, _, B, _, _, _, _, _ => "11"
    #|  |  B, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => "12"
    #|  |  _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => "13"
    #|end.
    #|
    #|Ltac2 Eval f (B, A, A, A, A, A, A, A, A, A, A, B, A, A, A, A).
    #|Ltac2 Eval f (B, A, A, A, A, A, A, A, A, A, A, A, A, A, A, A).
  let expected =
    #|File "./output/ltac2_match.v", line 12, characters 41-42:
    #|Warning: This pattern is redundant. [redundant-pattern,ltac2,default]
    #|File "./output/ltac2_match.v", line 34, characters 5-51:
    #|Warning: This clause is redundant. [redundant-pattern,ltac2,default]
    #|File "./output/ltac2_match.v", line 36, characters 5-51:
    #|Warning: This clause is redundant. [redundant-pattern,ltac2,default]
    #|- : string = "10"
    #|- : string = "12"
  l2e2e_output("ltac2_match", src, expected)
}

///|
/// test-suite/output/ltac2_notations_eval_in.v (verbatim), expected output from ltac2_notations_eval_in.out
test "ltac2 e2e: output/ltac2_notations_eval_in.v" {
  let src =
    #|From Ltac2 Require Import Ltac2.
    #|From Corelib Require Import BinNums PosDef IntDef.
    #|
    #|(** * Test eval ... in / reduction tactics *)
    #|
    #|(** The below test cases test if the notation syntax works - not the tactics as such *)
    #|
    #|Ltac2 Eval (eval red in (1+2+3)).
    #|
    #|Ltac2 Eval (eval hnf in (1+2+3)).
    #|
    #|Ltac2 Eval (eval simpl in (1+2+3)).
    #|
    #|Ltac2 Eval (eval simpl Z.add in (1+2+3)).
    #|
    #|Ltac2 Eval (eval cbv in (1+2+3)).
    #|
    #|Ltac2 Eval (eval cbv delta [Z.add] beta iota in (1+2+3)).
    #|
    #|Ltac2 Eval (eval cbv delta [Z.add Pos.add] beta iota in (1+2+3)).
    #|
    #|Ltac2 Eval (eval cbn in (1+2+3)).
    #|
    #|Ltac2 Eval (eval cbn delta [Z.add] beta iota in (1+2+3)).
    #|
    #|Ltac2 Eval (eval cbn delta [Z.add Pos.add] beta iota in (1+2+3)).
    #|
    #|Ltac2 Eval (eval lazy in (1+2+3)).
    #|
    #|Ltac2 Eval (eval lazy delta [Z.add] beta iota in (1+2+3)).
    #|
    #|Ltac2 Eval (eval lazy delta [Z.add Pos.add] beta iota in (1+2+3)).
    #|
    #|(* The example for [fold] in the reference manual *)
    #|
    #|Ltac2 Eval (
    #|  let t1 := '(~0=0) in
    #|  let t2 := eval unfold not in $t1 in
    #|  let t3 := eval pattern (0=0) in $t2 in
    #|  let t4 := eval fold not in $t3 in
    #|  [t1; t2; t3; t4]
    #|).
  let expected =
    #|- : constr =
    #|constr:((fix add (n m : nat) {struct n} : nat :=
    #|           match n with
    #|           | 0 => m
    #|           | S p => S (add p m)
    #|           end)
    #|          (1 + 2) 3)
    #|- : constr = constr:(S (0 + 2 + 3))
    #|- : constr = constr:(6)
    #|- : constr = constr:(1 + 2 + 3)
    #|- : constr = constr:(6)
    #|- : constr = constr:(1 + 2 + 3)
    #|- : constr = constr:(1 + 2 + 3)
    #|- : constr = constr:(6)
    #|- : constr = constr:(1 + 2 + 3)
    #|- : constr = constr:(1 + 2 + 3)
    #|- : constr = constr:(6)
    #|- : constr = constr:(1 + 2 + 3)
    #|- : constr = constr:(1 + 2 + 3)
    #|- : constr list =
    #|[constr:(0 <> 0); constr:(0 = 0 -> False);
    #| constr:((fun P : Prop => P -> False) (0 = 0)); constr:(0 <> 0)]
  l2e2e_output("ltac2_notations_eval_in", src, expected)
}

///|
/// test-suite/output/ltac2_pr_ctor.v (verbatim), expected output from ltac2_pr_ctor.out
test "ltac2 e2e: output/ltac2_pr_ctor.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|
    #|(* cf bug #18556 *)
    #|
    #|Ltac2 Type pair := [ C (int, int) ].
    #|
    #|Ltac2 Eval C 0 0.
    #|(* prints "C (0, 0)", should be "C 0 0" *)
    #|
    #|Ltac2 Type pair' := [ C' (int * int) ].
    #|
    #|Ltac2 Eval C' (0, 0).
    #|(* prints "C' ((0, 0))", sound but over-parenthesized *)
    #|
    #|Ltac2 Type ppair := [ D (pair) ].
    #|
    #|Ltac2 Eval D (C 0 0).
  let expected =
    #|- : pair = C 0 0
    #|- : pair' = C' (0, 0)
    #|- : ppair = D (C 0 0)
  l2e2e_output("ltac2_pr_ctor", src, expected)
}

///|
/// test-suite/output/ltac2_print_exn.v (verbatim), expected output from ltac2_print_exn.out
test "ltac2 e2e: output/ltac2_print_exn.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|Import Printf.
    #|
    #|(** basic test, we also check that the backtrace isn't forgotten when
    #|    using the custom printer *)
    #|
    #|Set Ltac2 Backtrace.
    #|
    #|Ltac2 foo () := Control.zero (Tactic_failure (Some (Message.of_string "hello"))).
    #|
    #|Fail Ltac2 Eval foo ().
    #|
    #|Unset Ltac2 Backtrace.
    #|
    #|(** Test printing constr even though we have a bad evar map *)
    #|
    #|Ltac2 Type exn ::= [ WithTerm (constr) ].
    #|
    #|Ltac2 bar () :=
    #|  let c := open_constr:(_ :> nat) in
    #|  Control.zero (WithTerm c).
    #|
    #|(* default printer doesn't have the evar map but doesn't fail *)
    #|Fail Ltac2 Eval bar ().
    #|
    #|Ltac2 Set Control.print_exn := fun e =>
    #|  match e with
    #|  |  WithTerm c => Some (fprintf "test %t" c)
    #|  | _ => None
    #|  end.
    #|
    #|(* custom printer also doesn't have the evar map but doesn't fail *)
    #|Fail Ltac2 Eval bar ().
    #|
    #|(** Test custom printer producing an error *)
    #|Ltac2 Set Control.print_exn := fun _ => Control.throw Assertion_failure.
    #|
    #|Fail Ltac2 Eval foo ().
  let expected =
    #|File "./output/ltac2_print_exn.v", line 11, characters 0-23:
    #|The command has indeed failed with message:
    #|hello
    #|Backtrace:
    #|Call foo
    #|Prim <rocq-runtime.plugins.ltac2:zero>
    #|
    #|File "./output/ltac2_print_exn.v", line 24, characters 0-23:
    #|The command has indeed failed with message:
    #|Uncaught Ltac2 exception: WithTerm constr:(?X1)
    #|File "./output/ltac2_print_exn.v", line 33, characters 0-23:
    #|The command has indeed failed with message:
    #|test ?X1
    #|File "./output/ltac2_print_exn.v", line 38, characters 0-23:
    #|The command has indeed failed with message:
    #|Uncaught Ltac2 exception: Tactic_failure (Some message:(hello))
    #|Custom Ltac2 printer failed: Uncaught Ltac2 exception: Assertion_failure
  l2e2e_output("ltac2_print_exn", src, expected)
}

///|
/// test-suite/output/ltac2_printabout.v (verbatim), expected output from ltac2_printabout.out
test "ltac2 e2e: output/ltac2_printabout.v" {
  let src =
    #|Require Import Ltac2.Init.
    #|
    #|Ltac2 @ external type : constr -> constr := "rocq-runtime.plugins.ltac2" "constr_type".
    #|
    #|Print Ltac2 Signatures.
    #|
    #|Print type.
    #|
    #|Locate type.
    #|
    #|About type.
    #|
    #|(* constructors *)
    #|
    #|Print Ltac2 None.
    #|Print Ltac2 Some.
    #|
    #|Print Err.
    #|
    #|Ltac2 Type ('a,'b) either := [ Inl ('a) | Inr ('b) ].
    #|
    #|Print Ltac2 Inl.
    #|Print Ltac2 Inr.
    #|
    #|Ltac2 Type ('a,'b,'c) triple := [ Triple ('c, 'b, 'a) ].
    #|
    #|Print Ltac2 Triple.
    #|
    #|Print Ltac2 Not_found.
    #|Print Ltac2 Out_of_bounds.
    #|
    #|(* alias *)
    #|
    #|Ltac2 Abbreviation nota := fun thunk => thunk ().
    #|
    #|Print nota.
    #|
    #|(* types *)
    #|
    #|Print constr.
    #|
    #|Ltac2 Type constr := constr.
    #|
    #|Print constr.
    #|
    #|Ltac2 Type ('a,'b) thing := 'b option.
    #|
    #|Print Ltac2 Type thing.
    #|
    #|Ltac2 Type empty := [].
    #|
    #|Print empty.
    #|
    #|Print Ltac2 Type option.
    #|
    #|Print Ltac2 Type bool.
    #|
    #|Print triple.
    #|
    #|Print ref.
    #|
    #|Ltac2 Type ('a,'b,'c) trirecord := { cproj : 'c; mutable bproj : 'b; aproj : 'a }.
    #|
    #|Print trirecord.
    #|
    #|Ltac2 Type extensible := [ .. ].
    #|
    #|Print extensible.
    #|
    #|Ltac2 Type extensible ::= [ Thing (string) ].
    #|Ltac2 Type extensible ::= [ OtherThing (bool) ].
    #|
    #|Print extensible.
  let expected =
    #|fst : 'a * 'b -> 'a
    #|snd : 'b * 'a -> 'a
    #|type : constr -> constr
    #|Ltac2 type : constr -> constr
    #|      type := @external "rocq-runtime.plugins.ltac2" "constr_type"
    #|Ltac2 ltac2_printabout.type
    #|Ltac2 type : constr -> constr
    #|None : 'a option
    #|Some : 'a -> 'a option
    #|Ltac2 constructor Err : exn -> 'a result
    #|Inl : 'a -> ('a, 'b) either
    #|Inr : 'b -> ('a, 'b) either
    #|Triple : 'c -> 'b -> 'a -> ('a, 'b, 'c) triple
    #|Not_found : exn
    #|Out_of_bounds : message option -> exn
    #|Ltac2 Notation nota := fun thunk => thunk ()
    #|Ltac2 Type constr
    #|Ltac2 Type constr := Init.constr
    #|('a, 'b) thing := 'b option
    #|Ltac2 Type empty := [ ]
    #|'a option := [ None | Some ('a) ]
    #|bool := [ true | false ]
    #|Ltac2 Type ('a, 'b, 'c) triple := [ Triple ('c, 'b, 'a) ]
    #|Ltac2 Type 'a ref := { mutable contents : 'a; }
    #|Ltac2 Type
    #|('a, 'b, 'c) trirecord := { cproj : 'c; mutable bproj : 'b; aproj : 'a; }
    #|Ltac2 Type extensible := [ .. ]
    #|Ltac2 Type extensible := [ .. | OtherThing (bool) | Thing (string) ]
  l2e2e_output("ltac2_printabout", src, expected)
}

///|
/// test-suite/output/ltac2_printf.v (verbatim), expected output from ltac2_printf.out
test "ltac2 e2e: output/ltac2_printf.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|Require Import Ltac2.Printf.
    #|
    #|(* Check that the arguments have type unit *)
    #|Ltac2 ignore (x : unit) := ().
    #|
    #|Ltac2 dummy0 (_ : int) := Message.of_string "dummy".
    #|Ltac2 dummy (_ : unit) (_ : int) := Message.of_string "dummy".
    #|
    #|(** Simple test for all specifications *)
    #|
    #|Ltac2 Eval ignore (printf "%i" 42).
    #|Ltac2 Eval ignore (printf "%s" "abc").
    #|Ltac2 Eval ignore (printf "%I" @Foo).
    #|Ltac2 Eval ignore (printf "%t" '(1 + 1 = 0)).
    #|Ltac2 Eval ignore (printf "%%").
    #|Ltac2 Eval ignore (printf "%a" dummy 18).
    #|Ltac2 Eval ignore (printf "%A" dummy0 18).
    #|Ltac2 Eval ignore (printf "%m!" (fprintf "%s %s" "hello" "world")).
    #|
    #|(** More complex tests *)
    #|
    #|Ltac2 Eval ignore (printf "%I foo%a bar %s" @ok dummy 18 "yes").
    #|Ltac2 Eval ignore (printf "%I foo%A bar %s" @ok dummy0 18 "yes").
    #|
    #|Ltac2 Eval Message.print (fprintf "%I foo%a bar %s" @ok dummy 18 "yes").
    #|Ltac2 Eval Message.print (fprintf "%I foo%A bar %s" @ok dummy0 18 "yes").
    #|
    #|(** Failure tests *)
    #|
    #|Fail Ltac2 Eval printf "%i" "foo".
    #|Fail Ltac2 Eval printf "%s" 0.
    #|Fail Ltac2 Eval printf "%I" "foo".
    #|Fail Ltac2 Eval printf "%t" "foo".
    #|Fail Ltac2 Eval printf "%a" (fun _ _ => ()).
    #|Fail Ltac2 Eval printf "%A" (fun _ => ()).
    #|Fail Ltac2 Eval printf "%a" (fun _ i => Message.of_int i) "foo".
    #|Fail Ltac2 Eval printf "%A" Message.of_int "foo".
    #|Fail Ltac2 Eval printf "%m" 0.
    #|
    #|Import Message.
    #|
    #|Ltac2 Eval
    #|  Control.assert_true (
    #|    String.equal
    #|      (Message.to_string Message.empty)
    #|      (Message.to_string (Message.of_string ""))
    #|  ).
    #|
    #|Ltac2 print_if b fmt :=
    #|  if b then Format.kfprintf Message.to_string fmt
    #|  else Format.ikfprintf Message.to_string (Message.of_string "") fmt.
    #|
    #|Ltac2 Notation "print_if" b(tactic(0)) fmt(format) := print_if b fmt.
    #|
    #|Ltac2 Eval Control.assert_true (String.equal "hello friend" (print_if true "hello %s" "friend")).
    #|
    #|Ltac2 Eval Control.assert_true (String.equal "" (print_if false "hello %s" "friend")).
    #|
    #|Fail Ltac2 Eval print_if true "%a" (fun _ => Control.throw Assertion_failure) ().
    #|Fail Ltac2 Eval print_if true "%A" (fun _ => Control.throw Assertion_failure) ().
    #|
    #|(* ikfprintf doesn't run the closure *)
    #|Ltac2 Eval print_if false "%a" (fun _ => Control.throw Assertion_failure) ().
    #|Ltac2 Eval print_if false "%A" (fun _ => Control.throw Assertion_failure) ().
  let expected =
    #|File "./output/ltac2_printf.v", line 5, characters 6-29:
    #|Warning: Unused variable: x. [ltac2-unused-variable,ltac2,default]
    #|42
    #|- : unit = ()
    #|abc
    #|- : unit = ()
    #|Foo
    #|- : unit = ()
    #|(1 + 1 = 0)
    #|- : unit = ()
    #|%
    #|- : unit = ()
    #|dummy
    #|- : unit = ()
    #|dummy
    #|- : unit = ()
    #|hello world!
    #|- : unit = ()
    #|ok foodummy bar yes
    #|- : unit = ()
    #|ok foodummy bar yes
    #|- : unit = ()
    #|ok foodummy bar yes
    #|- : unit = ()
    #|ok foodummy bar yes
    #|- : unit = ()
    #|File "./output/ltac2_printf.v", line 31, characters 28-33:
    #|The command has indeed failed with message:
    #|This expression has type string but an expression was expected of type 
    #|int
    #|File "./output/ltac2_printf.v", line 32, characters 28-29:
    #|The command has indeed failed with message:
    #|This expression has type int but an expression was expected of type 
    #|string
    #|File "./output/ltac2_printf.v", line 33, characters 28-33:
    #|The command has indeed failed with message:
    #|This expression has type string but an expression was expected of type 
    #|ident
    #|File "./output/ltac2_printf.v", line 34, characters 28-33:
    #|The command has indeed failed with message:
    #|This expression has type string but an expression was expected of type 
    #|constr
    #|File "./output/ltac2_printf.v", line 35, characters 40-42:
    #|The command has indeed failed with message:
    #|This expression has type unit but an expression was expected of type 
    #|message
    #|File "./output/ltac2_printf.v", line 36, characters 38-40:
    #|The command has indeed failed with message:
    #|This expression has type unit but an expression was expected of type 
    #|message
    #|File "./output/ltac2_printf.v", line 37, characters 58-63:
    #|The command has indeed failed with message:
    #|This expression has type string but an expression was expected of type 
    #|int
    #|File "./output/ltac2_printf.v", line 38, characters 43-48:
    #|The command has indeed failed with message:
    #|This expression has type string but an expression was expected of type 
    #|int
    #|File "./output/ltac2_printf.v", line 39, characters 28-29:
    #|The command has indeed failed with message:
    #|This expression has type int but an expression was expected of type 
    #|message
    #|- : unit = ()
    #|- : unit = ()
    #|- : unit = ()
    #|File "./output/ltac2_printf.v", line 60, characters 0-81:
    #|The command has indeed failed with message:
    #|Uncaught Ltac2 exception: Assertion_failure
    #|File "./output/ltac2_printf.v", line 61, characters 0-81:
    #|The command has indeed failed with message:
    #|Uncaught Ltac2 exception: Assertion_failure
    #|- : string = ""
    #|- : string = ""
  l2e2e_output("ltac2_printf", src, expected)
}

///|
/// test-suite/output/ltac2_typed_notations.v (verbatim), expected output from ltac2_typed_notations.out
test "ltac2 e2e: output/ltac2_typed_notations.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|
    #|Fail Ltac2 foo(b: bool): bool :=
    #|  let c := b in
    #|  match! c with
    #|  | true => true
    #|  | false => false
    #|  end.
    #|(* error used to be on the whole command *)
    #|
    #|Ltac2 Globalize fun (b: bool) =>
    #|  (let c := b in
    #|  match! c with
    #|  | true => true
    #|  | false => false
    #|  end : bool).
    #|
    #|Fail Ltac2 Abbreviation bar := 0 0.
  let expected =
    #|File "./output/ltac2_typed_notations.v", line 5, characters 9-10:
    #|The command has indeed failed with message:
    #|This expression has type bool but an expression was expected of type 
    #|constr
    #|fun b =>
    #|let c := b in
    #|let m :=
    #|  [(Pattern.MatchPattern, pat:(true), (fun _ => fun _ => true));
    #|    (Pattern.MatchPattern, pat:(false), (fun _ => fun _ => false))]
    #|with t := c in
    #|Pattern.one_match0 t m
    #|File "./output/ltac2_typed_notations.v", line 18, characters 31-32:
    #|The command has indeed failed with message:
    #|This expression has type int. It is not a function and cannot be applied.
  l2e2e_output("ltac2_typed_notations", src, expected)
}

///|
/// test-suite/output/ltac2_unused_var.v (verbatim), expected output from ltac2_unused_var.out
test "ltac2 e2e: output/ltac2_unused_var.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|
    #|Ltac2 foo1 x := ().
    #|
    #|Ltac2 foo2 x := fun y => ().
    #|
    #|(* we don't warn on _ prefixed variable *)
    #|Ltac2 foo3 _x := ().
    #|
    #|Ltac2 Notation "foo4" x(constr) := ().
    #|
    #|(* questionable behaviour: unused variable in untyped notation warns at notation use time *)
    #|Unset Ltac2 Typed Notations.
    #|Ltac2 Notation "foo5" x(constr) := ().
    #|Set Ltac2 Typed Notations.
    #|Ltac2 foo6 () := foo5 1.
    #|
    #|Ltac2 foo7 x := match x with y => () end.
    #|
    #|Ltac2 foo8 x := match x with Some x => 1 | None => 2 end.
    #|
    #|Ltac2 foo9 x := match x with (a,b) => a end.
    #|
    #|Ltac2 foo10 := let x := () in ().
    #|
    #|Ltac2 foo11 () := let (x,y) := (1,2) in ().
    #|
    #|Ltac2 foo12 () := let (x,y) := (1,2) in x.
    #|
    #|Ltac2 foo13 () := let rec x () := 1 with y () := 2 in x.
    #|
    #|Ltac2 foo14 () := let rec x () := y () with y () := 2 in x.
    #|
    #|(* missing warning for unused letrec (bug?) *)
    #|Ltac2 foo15 () := let rec x () := y () with y () := x () in ().
    #|
    #|Ltac2 mutable bar () := ().
    #|
    #|(* missing warning for unused "Set as" (bug?) *)
    #|Ltac2 Set bar as bar0 := fun () => ().
    #|
    #|Ltac2 foo16 () := ltac1:(ltac2:(x |- ())).
    #|
    #|(* no warning for y even though it's bound in the ltac2 context
    #|   (ltac2 can't tell that the notation isn't eg "ltac2:(...) + y") *)
    #|Abbreviation foo17 x y := ltac2:(exact $preterm:x) (only parsing).
    #|
    #|(* the usage of the second "a" binder should not prevent warning for the first "a" *)
    #|Ltac2 foo18 a a := a.
  let expected =
    #|File "./output/ltac2_unused_var.v", line 3, characters 6-18:
    #|Warning: Unused variable: x. [ltac2-unused-variable,ltac2,default]
    #|File "./output/ltac2_unused_var.v", line 5, characters 16-27:
    #|Warning: Unused variable: y. [ltac2-unused-variable,ltac2,default]
    #|File "./output/ltac2_unused_var.v", line 5, characters 6-27:
    #|Warning: Unused variable: x. [ltac2-unused-variable,ltac2,default]
    #|File "./output/ltac2_unused_var.v", line 10, characters 0-38:
    #|Warning: Unused variable: x. [ltac2-unused-variable,ltac2,default]
    #|File "./output/ltac2_unused_var.v", line 16, characters 17-23:
    #|Warning: Unused variable: x. [ltac2-unused-variable,ltac2,default]
    #|File "./output/ltac2_unused_var.v", line 18, characters 16-40:
    #|Warning: Unused variable: y. [ltac2-unused-variable,ltac2,default]
    #|File "./output/ltac2_unused_var.v", line 20, characters 16-56:
    #|Warning: Unused variable: x. [ltac2-unused-variable,ltac2,default]
    #|File "./output/ltac2_unused_var.v", line 22, characters 16-43:
    #|Warning: Unused variable: b. [ltac2-unused-variable,ltac2,default]
    #|File "./output/ltac2_unused_var.v", line 24, characters 15-32:
    #|Warning: Unused variable: x. [ltac2-unused-variable,ltac2,default]
    #|File "./output/ltac2_unused_var.v", line 26, characters 23-26:
    #|Warning: Unused variables: x y. [ltac2-unused-variable,ltac2,default]
    #|File "./output/ltac2_unused_var.v", line 28, characters 23-26:
    #|Warning: Unused variable: y. [ltac2-unused-variable,ltac2,default]
    #|File "./output/ltac2_unused_var.v", line 30, characters 18-55:
    #|Warning: Unused variable: y. [ltac2-unused-variable,ltac2,default]
    #|File "./output/ltac2_unused_var.v", line 42, characters 37-39:
    #|Warning: Unused variable: x. [ltac2-unused-variable,ltac2,default]
    #|File "./output/ltac2_unused_var.v", line 49, characters 6-20:
    #|Warning: Unused variable: a. [ltac2-unused-variable,ltac2,default]
  l2e2e_output("ltac2_unused_var", src, expected)
}
