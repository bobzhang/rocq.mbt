// Tests generated from upstream's test-suite/ltac2/*.v (verbatim; see
// ltac2_e2e_test.mbt): each file must run to the end without error.

///|
/// test-suite/ltac2/array_lib.v (verbatim)
test "ltac2 e2e: ltac2/array_lib.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|Import Ltac2.Message.
    #|Import Ltac2.Array.
    #|Require Ltac2.List.
    #|Require Ltac2.Int.
    #|
    #|(* Array/List comparison functions which throw an exception on unequal *)
    #|
    #|Ltac2 Type exn ::= [ Regression_Test_Failure ].
    #|
    #|Ltac2 check_eq_int a l :=
    #|  List.iter2
    #|    (fun a b => match Int.equal a b with true => () | false => Control.throw Regression_Test_Failure end)
    #|    (to_list a) l.
    #|
    #|Ltac2 check_eq_bool a l :=
    #|  List.iter2
    #|    (fun a b => match Bool.equal a b with true => () | false => Control.throw Regression_Test_Failure end)
    #|    (to_list a) l.
    #|
    #|Ltac2 check_eq_int_matrix m ll :=
    #|  List.iter2 (fun a b => check_eq_int a b) (to_list m) ll.
    #|
    #|Ltac2 check_eq_bool_matrix m ll :=
    #|  List.iter2 (fun a b => check_eq_bool a b) (to_list m) ll.
    #|
    #|(* The below printing functions are mostly for debugging below test cases *)
    #|
    #|Ltac2 print2 m1 m2 := print (Message.concat m1 m2).
    #|Ltac2 print3 m1 m2 m3 := print2 m1 (Message.concat m2 m3).
    #|
    #|Ltac2 print_int_array a :=
    #|  iteri (fun i x => print3 (of_int i) (of_string "=") (of_int x)) a.
    #|
    #|Ltac2 of_bool b := match b with true=>of_string "true" | false=>of_string "false" end.
    #|
    #|Ltac2 print_bool_array a :=
    #|  iteri (fun i x => print3 (of_int i) (of_string "=") (of_bool x)) a.
    #|
    #|Ltac2 print_int_list a :=
    #|  List.iteri (fun i x => print3 (of_int i) (of_string "=") (of_int x)) a.
    #|
    #|Goal True.
    #|  (* Test failure *)
    #|  Fail check_eq_int ((init 3 (fun i => (Int.add i 10)))) [10;11;13].
    #|
    #|  (* test empty with int *)
    #|  check_eq_int empty [].
    #|  check_eq_int (append empty (init 3 (fun i => (Int.add i 10)))) [10;11;12].
    #|  check_eq_int (append (init 3 (fun i => (Int.add i 10))) empty) [10;11;12].
    #|
    #|  (* test empty with bool *)
    #|  check_eq_bool empty [].
    #|  check_eq_bool (append empty (init 3 (fun i => (Int.ge i 2)))) [false;false;true].
    #|  check_eq_bool (append (init 3 (fun i => (Int.ge i 2))) empty) [false;false;true].
    #|
    #|  (* test init with int *)
    #|  check_eq_int (init 0 (fun i => (Int.add i 10))) [].
    #|  check_eq_int (init 4 (fun i => (Int.add i 10))) [10;11;12;13].
    #|
    #|  (* test init with bool *)
    #|  check_eq_bool (init 0 (fun i => (Int.ge i 2))) [].
    #|  check_eq_bool (init 4 (fun i => (Int.ge i 2))) [false;false;true;true].
    #|
    #|  (* test make_matrix, set, get *)
    #|  let a := make_matrix 4 3 1 in
    #|  Array.set (Array.get a 1) 2 0;
    #|  check_eq_int_matrix a [[1;1;1];[1;1;0];[1;1;1];[1;1;1]].
    #|
    #|  let a := make_matrix 3 4 false in
    #|  Array.set (Array.get a 2) 1 true;
    #|  check_eq_bool_matrix a [[false;false;false;false];[false;false;false;false];[false;true;false;false]].
    #|
    #|  (* test copy *)
    #|  let a := init 4 (fun i => (Int.add i 10)) in
    #|  let b := copy a in
    #|  check_eq_int b [10;11;12;13].
    #|
    #|  (* test append *)
    #|  let a := init 3 (fun i => (Int.add i 10)) in
    #|  let b := init 4 (fun i => (Int.add i 20)) in
    #|  check_eq_int (append a b) [10;11;12;20;21;22;23].
    #|
    #|  (* test concat *)
    #|  let a := init 3 (fun i => (Int.add i 10)) in
    #|  let b := init 4 (fun i => (Int.add i 20)) in
    #|  let c := init 5 (fun i => (Int.add i 30)) in
    #|  check_eq_int (concat (a::b::c::[])) [10;11;12;20;21;22;23;30;31;32;33;34].
    #|
    #|  (* test sub *)
    #|  let a := init 10 (fun i => (Int.add i 10)) in
    #|  let b := (sub a 3 0) in
    #|  let c := (append b (init 3 (fun i => (Int.add i 10)))) in
    #|  check_eq_int b [];
    #|  check_eq_int c [10;11;12].
    #|
    #|  let a := init 10 (fun i => (Int.add i 10)) in
    #|  let b := (sub a 3 4) in
    #|  check_eq_int b [13;14;15;16].
    #|
    #|  (* test fill *)
    #|  let a := init 10 (fun i => (Int.add i 10)) in
    #|  fill a 3 4 0;
    #|  check_eq_int a [10;11;12;0;0;0;0;17;18;19].
    #|
    #|  (* test blit *)
    #|  let a := init 10 (fun i => (Int.add i 10)) in
    #|  let b := init 10 (fun i => (Int.add i 20)) in
    #|  blit a 5 b 3 4;
    #|  check_eq_int b [20;21;22;15;16;17;18;27;28;29].
    #|
    #|  (* test iter *)
    #|  let a := init 4 (fun i => (Int.add i 3)) in
    #|  let b := init 10 (fun i => 10) in
    #|  iter (fun x => Array.set b x x) a;
    #|  check_eq_int b [10;10;10;3;4;5;6;10;10;10].
    #|
    #|  (* test iter2 *)
    #|  let a := init 4 (fun i => (Int.add i 2)) in
    #|  let b := init 4 (fun i => (Int.add i 4)) in
    #|  let c := init 8 (fun i => 10) in
    #|  iter2 (fun x y => Array.set c x y) a b;
    #|  check_eq_int c [10;10;4;5;6;7;10;10].
    #|
    #|  (* test map *)
    #|  let a := init 4 (fun i => (Int.add i 10)) in
    #|  check_eq_bool (map (fun i => (Int.ge i 12)) a) [false;false;true;true].
    #|
    #|  (* test map2 *)
    #|  let a := init 4 (fun i => (Int.add 10 i)) in
    #|  let b := init 4 (fun i => (Int.sub 13 i)) in
    #|  check_eq_bool (map2 (fun x y => (Int.ge x y)) a b) [false;false;true;true].
    #|
    #|  (* test iteri *)
    #|  let a := init 4 (fun i => (Int.add i 10)) in
    #|  let m := make_matrix 4 2 100 in
    #|  iteri (fun i x => Array.set (Array.get m i) 0 i; Array.set (Array.get m i) 1 x) a;
    #|  check_eq_int_matrix m [[0;10];[1;11];[2;12];[3;13]].
    #|
    #|  (* test mapi *)
    #|  let a := init 4 (fun i => (Int.sub 3 i)) in
    #|  check_eq_bool (mapi (fun i x => (Int.ge i x)) a) [false;false;true;true].
    #|
    #|  (* to_list is already tested in check_eq_... *)
    #|
    #|  (* test of_list *)
    #|  check_eq_int (of_list ([0;1;2;3])) [0;1;2;3].
    #|
    #|  (* test fold_left *)
    #|  let a := init 4 (fun i => (Int.add 10 i)) in
    #|  check_eq_int (of_list (fold_left (fun a b => b::a) [] a)) [13;12;11;10].
    #|
    #|  (* test fold_right *)
    #|  let a := init 4 (fun i => (Int.add 10 i)) in
    #|  check_eq_int (of_list (fold_right (fun a b => a::b) a [])) [10;11;12;13].
    #|
    #|  (* test exist *)
    #|  let a := init 4 (fun i => (Int.add 10 i)) in
    #|  let l := [
    #|    exist (fun x => Int.equal x 10) a;
    #|    exist (fun x => Int.equal x 13) a;
    #|    exist (fun x => Int.equal x 14) a] in
    #|  check_eq_bool (of_list l) [true;true;false].
    #|
    #|  (* test for_all *)
    #|  let a := init 4 (fun i => (Int.add 10 i)) in
    #|  let l := [
    #|    for_all (fun x => Int.lt x 14) a;
    #|    for_all (fun x => Int.lt x 13) a] in
    #|  check_eq_bool (of_list l) [true;false].
    #|
    #|  (* test mem *)
    #|  let a := init 4 (fun i => (Int.add 10 i)) in
    #|  let l := [
    #|    mem Int.equal 10 a;
    #|    mem Int.equal 13 a;
    #|    mem Int.equal 14 a] in
    #|  check_eq_bool (of_list l) [true;true;false].
    #|
    #|exact I.
    #|Qed.
  l2e2e_suite("array_lib", src)
}

///|
/// test-suite/ltac2/array_notation.v (verbatim)
test "ltac2 e2e: ltac2/array_notation.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|
    #|Ltac2 Type exn ::= [ Regression_Test_Failure ].
    #|
    #|Ltac2 check_eq_int_array(a1: int array)(a2: int array) :=
    #|  if Array.equal Int.equal a1 a2 then () else Control.throw Regression_Test_Failure.
    #|
    #|Goal True.
    #|  check_eq_int_array [| 1; 22; 333 |] (Array.of_list [1; 22; 333]).
    #|  check_eq_int_array [| 22 |] (Array.of_list [22]).
    #|  check_eq_int_array [| |] (Array.of_list []). (* space between [| and |] is mandatory *)
    #|  constructor.
    #|Qed.
    #|
    #|(* Test that tactic dispatch where "[|" is two tokens still works: *)
    #|
    #|Goal True /\ True.
    #|Proof.
    #|  split > [|constructor]. constructor.
    #|Qed.
    #|
    #|Goal forall a b: nat, a = b -> True /\ a = b /\ True.
    #|Proof.
    #|  intros.
    #|  (split > [|split]) > [|exact H|].
    #|  all: constructor.
    #|Qed.
    #|
    #|Set Default Proof Mode "Classic".
    #|
    #|Goal True /\ True.
    #|Proof.
    #|  split; [|constructor]. constructor.
    #|Qed.
    #|
    #|Goal forall a b: nat, a = b -> True /\ a = b /\ True.
    #|Proof.
    #|  intros.
    #|  (split; [|split]); [|exact H|].
    #|  all: constructor.
    #|Qed.
  l2e2e_suite("array_notation", src)
}

///|
/// test-suite/ltac2/binder.v (verbatim)
test "ltac2 e2e: ltac2/binder.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|
    #|Ltac2 check () :=
    #|let t := Control.goal () in
    #|match Constr.Unsafe.kind t with
    #|| Constr.Unsafe.Prod b t =>
    #|  let na := Constr.Binder.name b in
    #|  let u := Constr.Binder.type b in
    #|  let b := Constr.Binder.make na u in
    #|  let c := Constr.Unsafe.make (Constr.Unsafe.Prod b t) in
    #|  pose (v := $c);
    #|  refine '(_ : &v);
    #|  unfold &v
    #|| _ => fail
    #|end.
    #|
    #|Goal forall x : nat, x = x.
    #|Proof.
    #|check (); intros; reflexivity.
    #|Qed.
    #|
    #|Goal forall x : Type, x = x.
    #|Proof.
    #|check (); intros; reflexivity.
    #|Qed.
    #|
    #|Goal forall x : Set, x = x.
    #|Proof.
    #|check (); intros; reflexivity.
    #|Qed.
    #|
    #|Inductive True : SProp := I.
    #|
    #|Goal forall x : True, True.
    #|Proof.
    #|check (); intros; constructor.
    #|Qed.
  l2e2e_suite("binder", src)
}

///|
/// test-suite/ltac2/bool_lib.v (verbatim)
test "ltac2 e2e: ltac2/bool_lib.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|Require Import Ltac2.Bool.
    #|
    #|
    #|(** * Lazy eval tests *)
    #|
    #|Require Import Ltac2.Notations.
    #|
    #|(** ** Lazy and tests *)
    #|
    #|Example lazy_and_true_true : exists n, n=1.
    #|Proof.
    #|  exists ltac2:(let val:= if (true && true) then '1 else '0 in exact $val).
    #|  reflexivity.
    #|Qed.
    #|
    #|Example lazy_and_true_false : exists n, n=0.
    #|Proof.
    #|  exists ltac2:(let val:= if (true && false) then '1 else '0 in exact $val).
    #|  reflexivity.
    #|Qed.
    #|
    #|Example lazy_and_false_throw : exists n, n=0.
    #|Proof.
    #|  exists ltac2:(let val:= if (false && Control.throw_invalid_argument "bad") then '1 else '0 in exact $val).
    #|  reflexivity.
    #|Qed.
    #|
    #|Example lazy_and_true_true_true : exists n, n=1.
    #|Proof.
    #|  exists ltac2:(let val:= if (true && true && true) then '1 else '0 in exact $val).
    #|  reflexivity.
    #|Qed.
    #|
    #|Example lazy_and_true_false_throw : exists n, n=0.
    #|Proof.
    #|  exists ltac2:(let val:= if (true && false && Control.throw_invalid_argument "bad") then '1 else '0 in exact $val).
    #|  reflexivity.
    #|Qed.
    #|
    #|Example lazy_and_false_throw_throw : exists n, n=0.
    #|Proof.
    #|  (* This shows that && is left recursive *)
    #|  exists ltac2:(let val:= if (false && Control.throw_invalid_argument "bad" && Control.throw_invalid_argument "bad") then '1 else '0 in exact $val).
    #|  reflexivity.
    #|Qed.
    #|
    #|Example lazy_and_fun_arg : exists n, n=1.
    #|Proof.
    #|  exists ltac2:(let val:= if (Bool.equal true true && Bool.equal false false) then '1 else '0 in exact $val).
    #|  reflexivity.
    #|Qed.
    #|
    #|(** ** Lazy or tests *)
    #|
    #|Example lazy_or_false_false : exists n, n=0.
    #|Proof.
    #|  exists ltac2:(let val:= if (false || false) then '1 else '0 in exact $val).
    #|  reflexivity.
    #|Qed.
    #|
    #|Example lazy_or_false_true : exists n, n=1.
    #|Proof.
    #|  exists ltac2:(let val:= if (false || true) then '1 else '0 in exact $val).
    #|  reflexivity.
    #|Qed.
    #|
    #|Example lazy_or_true_throw : exists n, n=1.
    #|Proof.
    #|  exists ltac2:(let val:= if (true || Control.throw_invalid_argument "bad") then '1 else '0 in exact $val).
    #|  reflexivity.
    #|Qed.
    #|
    #|Example lazy_or_false_false_false : exists n, n=0.
    #|Proof.
    #|  exists ltac2:(let val:= if (false || false || false) then '1 else '0 in exact $val).
    #|  reflexivity.
    #|Qed.
    #|
    #|Example lazy_or_false_true_throw : exists n, n=1.
    #|Proof.
    #|  exists ltac2:(let val:= if (false || true || Control.throw_invalid_argument "bad") then '1 else '0 in exact $val).
    #|  reflexivity.
    #|Qed.
    #|
    #|Example lazy_or_true_throw_throw : exists n, n=1.
    #|Proof.
    #|  exists ltac2:(let val:= if (true || Control.throw_invalid_argument "bad" || Control.throw_invalid_argument "bad") then '1 else '0 in exact $val).
    #|  reflexivity.
    #|Qed.
    #|
    #|Example lazy_or_fun_arg : exists n, n=1.
    #|Proof.
    #|  exists ltac2:(let val:= if (Bool.equal true true || Bool.equal true false) then '1 else '0 in exact $val).
    #|  reflexivity.
    #|Qed.
    #|
    #|(** ** Lazy or with and tests *)
    #|
    #|Example lazy_or_and_true_true_true : exists n, n=1.
    #|Proof.
    #|  exists ltac2:(let val:= if (true || true && true) then '1 else '0 in exact $val).
    #|  reflexivity.
    #|Qed.
    #|
    #|Example lazy_or_and_true_true_false : exists n, n=1.
    #|Proof.
    #|  exists ltac2:(let val:= if (true || true && false) then '1 else '0 in exact $val).
    #|  reflexivity.
    #|Qed.
    #|
    #|Example lazy_or_and_true_false_true : exists n, n=1.
    #|Proof.
    #|  exists ltac2:(let val:= if (true || false && true) then '1 else '0 in exact $val).
    #|  reflexivity.
    #|Qed.
    #|
    #|Example lazy_or_and_true_false_false : exists n, n=1.
    #|Proof.
    #|  exists ltac2:(let val:= if (true || false && false) then '1 else '0 in exact $val).
    #|  reflexivity.
    #|Qed.
    #|
    #|Example lazy_or_and_false_true_true : exists n, n=1.
    #|Proof.
    #|  exists ltac2:(let val:= if (false || true && true) then '1 else '0 in exact $val).
    #|  reflexivity.
    #|Qed.
    #|
    #|Example lazy_or_and_false_true_false : exists n, n=0.
    #|Proof.
    #|  exists ltac2:(let val:= if (false || true && false) then '1 else '0 in exact $val).
    #|  reflexivity.
    #|Qed.
    #|
    #|Example lazy_or_and_false_false_true : exists n, n=0.
    #|Proof.
    #|  exists ltac2:(let val:= if (false || false && true) then '1 else '0 in exact $val).
    #|  reflexivity.
    #|Qed.
    #|
    #|Example lazy_or_and_false_false_false : exists n, n=0.
    #|Proof.
    #|  exists ltac2:(let val:= if (false || false && false) then '1 else '0 in exact $val).
    #|  reflexivity.
    #|Qed.
    #|
    #|(* Lazy and with or tests *)
    #|
    #|Example lazy_and_or_true_true_true : exists n, n=1.
    #|Proof.
    #|  exists ltac2:(let val:= if (true && true || true) then '1 else '0 in exact $val).
    #|  reflexivity.
    #|Qed.
    #|
    #|Example lazy_and_or_true_true_false : exists n, n=1.
    #|Proof.
    #|  exists ltac2:(let val:= if (true && true || false) then '1 else '0 in exact $val).
    #|  reflexivity.
    #|Qed.
    #|
    #|Example lazy_and_or_true_false_true : exists n, n=1.
    #|Proof.
    #|  exists ltac2:(let val:= if (true && false || true) then '1 else '0 in exact $val).
    #|  reflexivity.
    #|Qed.
    #|
    #|Example lazy_and_or_true_false_false : exists n, n=0.
    #|Proof.
    #|  exists ltac2:(let val:= if (true && false || false) then '1 else '0 in exact $val).
    #|  reflexivity.
    #|Qed.
    #|
    #|Example lazy_and_or_false_true_true : exists n, n=1.
    #|Proof.
    #|  exists ltac2:(let val:= if (false && true || true) then '1 else '0 in exact $val).
    #|  reflexivity.
    #|Qed.
    #|
    #|Example lazy_and_or_false_true_false : exists n, n=0.
    #|Proof.
    #|  exists ltac2:(let val:= if (false && true || false) then '1 else '0 in exact $val).
    #|  reflexivity.
    #|Qed.
    #|
    #|Example lazy_and_or_false_false_true : exists n, n=1.
    #|Proof.
    #|  exists ltac2:(let val:= if (false && false || true) then '1 else '0 in exact $val).
    #|  reflexivity.
    #|Qed.
    #|
    #|Example lazy_and_or_false_false_false : exists n, n=0.
    #|Proof.
    #|  exists ltac2:(let val:= if (false && false || false) then '1 else '0 in exact $val).
    #|  reflexivity.
    #|Qed.
    #|
    #|(** * if then else tests *)
    #|
    #|(* these tests are from teh time when if was a notation, but it doesn't hurt to keep them *)
    #|
    #|Example if_then_else_true : exists n, n=1.
    #|Proof.
    #|  exists ltac2:(let val:=if true then '1 else '0 in exact $val).
    #|  reflexivity.
    #|Qed.
    #|
    #|Example if_then_else_false : exists n, n=0.
    #|Proof.
    #|  exists ltac2:(let val:=if false then '1 else '0 in exact $val).
    #|  reflexivity.
    #|Qed.
    #|
    #|Example if_then_else_nested_true : exists n, n=2.
    #|Proof.
    #|  exists ltac2:(let val:=if true then if true then '2 else '1 else '0 in exact $val).
    #|  reflexivity.
    #|Qed.
    #|
    #|Example if_then_else_nested_false : exists n, n=0.
    #|Proof.
    #|  exists ltac2:(let val:=if false then '2 else if false then '1 else '0 in exact $val).
    #|  reflexivity.
    #|Qed.
    #|
    #|Example if_then_else_match_cond : exists n, n=0.
    #|Proof.
    #|  exists ltac2:(let val:=if match true with true => false | false => true end then '1 else '0 in exact $val).
    #|  reflexivity.
    #|Qed.
    #|
    #|Example if_then_else_match_true : exists n, n=2.
    #|Proof.
    #|  exists ltac2:(let val:=if true then match true with true => '2 | false => '1 end else '0 in exact $val).
    #|  reflexivity.
    #|Qed.
    #|
    #|Example if_then_else_match_false : exists n, n=0.
    #|Proof.
    #|  exists ltac2:(let val:=if false then '2 else match false with true => '1 | false => '0 end in exact $val).
    #|  reflexivity.
    #|Qed.
    #|
    #|Example if_then_else_lazy_and : exists n, n=1.
    #|Proof.
    #|  exists ltac2:(let val:=if true && true then '1 else '0 in exact $val).
    #|  reflexivity.
    #|Qed.
    #|
    #|Example if_then_else_lazy_or : exists n, n=1.
    #|Proof.
    #|  exists ltac2:(let val:=if true || true then '1 else '0 in exact $val).
    #|  reflexivity.
    #|Qed.
  l2e2e_suite("bool_lib", src)
}

///|
/// test-suite/ltac2/compat.v (verbatim)
test "ltac2 e2e: ltac2/compat.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|
    #|Import Ltac2.Notations.
    #|
    #|(** Test calls to Ltac1 from Ltac2 *)
    #|
    #|Ltac2 foo () := ltac1:(discriminate).
    #|
    #|Goal true = false -> False.
    #|Proof.
    #|foo ().
    #|Qed.
    #|
    #|Goal true = false -> false = true.
    #|Proof.
    #|intros H; ltac1:(match goal with [ H : ?P |- _ ] => rewrite H end); reflexivity.
    #|Qed.
    #|
    #|Goal true = false -> false = true.
    #|Proof.
    #|intros H; ltac1:(rewrite H); reflexivity.
    #|Abort.
    #|
    #|(** Variables do not cross the compatibility layer boundary. *)
    #|Fail Ltac2 bar nay := ltac1:(discriminate nay).
    #|
    #|Fail Ltac2 pose1 (v : constr) :=
    #|  ltac1:(pose $v).
    #|
    #|(** Variables explicitly crossing the boundary must satisfy typing properties *)
    #|Goal True.
    #|Proof.
    #|(* Wrong type *)
    #|Fail ltac1:(x |- idtac) 0.
    #|(* OK, and runtime has access to variable *)
    #|ltac1:(x |- idtac x) (Ltac1.of_constr constr:(Type)).
    #|
    #|(* Same for ltac1val *)
    #|Fail Ltac1.run (ltac1val:(x |- idtac) 0).
    #|Ltac1.run (ltac1val:(x |- idtac x) (Ltac1.of_constr constr:(Type))).
    #|Abort.
    #|
    #|(** Check value-returning FFI *)
    #|
    #|(* A dummy CPS wrapper in Ltac1 *)
    #|Ltac arg k :=
    #|match goal with
    #|| [ |- ?P ] => k P
    #|end.
    #|
    #|Ltac2 testeval v :=
    #|  let r := { contents := None } in
    #|  let k c :=
    #|    let () := match Ltac1.to_constr c with
    #|    | None => ()
    #|    | Some c => r.(contents) := Some c
    #|    end in
    #|    (* dummy return value *)
    #|    ltac1val:(idtac)
    #|  in
    #|  let tac := ltac1val:(arg) in
    #|  let () := Ltac1.apply tac [Ltac1.lambda k] (fun _ => ()) in
    #|  match r.(contents) with
    #|  | None => fail
    #|  | Some c => if Constr.equal v c then () else fail
    #|  end.
    #|
    #|Goal True.
    #|Proof.
    #|testeval 'True.
    #|Abort.
    #|
    #|Goal nat.
    #|Proof.
    #|testeval 'nat.
    #|Abort.
    #|
    #|(* CPS towers *)
    #|Ltac2 testeval2 tac :=
    #|  let fail _ := Control.zero Not_found in
    #|  let cast c := match Ltac1.to_constr c with
    #|  | None => fail ()
    #|  | Some c => c
    #|  end in
    #|  let f x y z :=
    #|    let x := cast x in
    #|    let y := cast y in
    #|    let z := cast z in
    #|    Ltac1.of_constr constr:($x $y $z)
    #|  in
    #|  let f := Ltac1.lambda (fun x => Ltac1.lambda (fun y => Ltac1.lambda (fun z => f x y z))) in
    #|  Ltac1.apply tac [f] Ltac1.run.
    #|
    #|Goal False -> True.
    #|Proof.
    #|ltac1:(
    #|let ff := ltac2:(tac |- testeval2 tac) in
    #|ff ltac:(fun k =>
    #|  let c := k (fun (n : nat) (i : True) (e : False) => i) O I in
    #|  exact c)
    #|).
    #|Qed.
    #|
    #|(** Test calls to Ltac2 from Ltac1 *)
    #|
    #|Set Default Proof Mode "Classic".
    #|
    #|Ltac foo := ltac2:(foo ()).
    #|
    #|Goal true = false -> False.
    #|Proof.
    #|ltac2:(foo ()).
    #|Qed.
    #|
    #|Goal true = false -> False.
    #|Proof.
    #|foo.
    #|Qed.
    #|
    #|(** Variables do not cross the compatibility layer boundary. *)
    #|Fail Ltac bar x := ltac2:(foo x).
    #|
    #|Ltac mytac tac := idtac "wow".
    #|
    #|Goal True.
    #|Proof.
    #|(** Fails because quotation is evaluated eagerly *)
    #|Fail mytac ltac2:(fail).
    #|(** One has to thunk thanks to the idtac trick *)
    #|let t := idtac; ltac2:(fail) in mytac t.
    #|constructor.
    #|Qed.
  l2e2e_suite("compat", src)
}

///|
/// test-suite/ltac2/compat_tactics.v (verbatim)
test "ltac2 e2e: ltac2/compat_tactics.v" {
  let src =
    #|From Ltac2 Require Import Ltac2 Ltac1CompatNotations.
    #|
    #|(* rename *)
    #|Goal forall (x : nat), x = x.
    #|Proof.
    #|  intro x.
    #|  rename x into y.
    #|  exact (@eq_refl _ y).
    #|Qed.
  l2e2e_suite("compat_tactics", src)
}

///|
/// test-suite/ltac2/congruence.v (verbatim)
test "ltac2 e2e: ltac2/congruence.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|
    #|Ltac2 congruence_dev () := congruence.
    #|Ltac2 simpl_congruence_dev () := simple congruence.
    #|
    #|Lemma congruence_test_1 : (forall x:bool, x = true) -> False.
    #|Proof.
    #|    intros.
    #|    Fail congruence.
    #|    Fail congruence 0 with false.
    #|    Fail congruence 1 with true.
    #|    congruence 1 with false.
    #|Qed.
    #|
    #|Lemma congruence_test_2 : (forall x:bool, x = true) -> False.
    #|Proof.
    #|    intros.
    #|    Fail congruence.
    #|    congruence with false.
    #|Qed.
    #|
    #|Lemma congruence_test_3 {A B} (f: A->B->A) (a:A) (b:B): f a b = a -> f (f a b) b = a.
    #|Proof.
    #|congruence.
    #|Qed.
    #|
    #|Lemma congruence_test_4 {A} (f: A->A) (a:A): f (f (f a)) = a -> f (f (f (f (f a)))) = a -> f a = a.
    #|Proof.
    #|congruence.
    #|Qed.
    #|
    #|Lemma simple_congruence_test_1 : (forall x:bool, x = true) -> False.
    #|Proof.
    #|    intros.
    #|    Fail simple congruence.
    #|    Fail simple congruence 0 with false.
    #|    Fail simple congruence 1 with true.
    #|    simple congruence 1 with false.
    #|Qed.
    #|
    #|Lemma simple_congruence_test_2 : (forall x:bool, x = true) -> False.
    #|Proof.
    #|    intros.
    #|    Fail simple congruence.
    #|    simple congruence with false.
    #|Qed.
    #|
    #|Lemma simple_congruence_test_3 {A B} (f: A->B->A) (a:A) (b:B): f a b = a -> f (f a b) b = a.
    #|Proof.
    #|simple congruence.
    #|Qed.
    #|
    #|Lemma simple_congruence_test_4 {A} (f: A->A) (a:A): f (f (f a)) = a -> f (f (f (f (f a)))) = a -> f a = a.
    #|Proof.
    #|simple congruence.
    #|Qed.
  l2e2e_suite("congruence", src)
}

///|
/// test-suite/ltac2/constr.v (verbatim)
test "ltac2 e2e: ltac2/constr.v" {
  let src =
    #|Require Import Ltac2.Constr Ltac2.Init Ltac2.Control.
    #|Import Unsafe.
    #|
    #|Ltac2 Eval match (kind '(nat -> bool)) with
    #|           | Prod a c => a
    #|           | _ => throw Match_failure end.
    #|
    #|Set Allow StrictProp.
    #|Axiom something : SProp.
    #|Ltac2 Eval match (kind '(forall x : something, bool)) with
    #|           | Prod a c => a
    #|           | _ => throw Match_failure end.
    #|
    #|From Corelib Require Import PrimInt63 PrimArray.
    #|Open Scope array_scope.
    #|Ltac2 Eval match (kind '([|true|true|])) with
    #|  | Array _ _ _ ty => ty
    #|  | _ => throw Match_failure end.
  l2e2e_suite("constr", src)
}

///|
/// test-suite/ltac2/constr_is_kind.v (verbatim)
test "ltac2 e2e: ltac2/constr_is_kind.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|
    #|Ltac2 Type exn ::= [ Regression_Test_Failure ].
    #|Ltac2 check (b : bool) := if b then () else Control.throw Regression_Test_Failure.
    #|
    #|Ltac2 Eval check (Constr.is_prod constr:(nat -> nat)).
    #|Ltac2 Eval check (Constr.is_prod constr:(forall n : nat, n = n)).
    #|Ltac2 Eval check (Bool.neg (Constr.is_prod constr:(fun n : nat => n))).
    #|Ltac2 Eval check (Constr.is_lambda constr:(fun n : nat => n)).
    #|Ltac2 Eval check (Bool.neg (Constr.is_lambda constr:(nat -> nat))).
    #|Ltac2 Eval check (Constr.is_letin constr:(let x := 1 in x)).
    #|Ltac2 Eval check (Bool.neg (Constr.is_letin constr:(S 0))).
    #|Ltac2 Eval check (Constr.is_app constr:(S 0)).
    #|Ltac2 Eval check (Bool.neg (Constr.is_app constr:(S))).
    #|Ltac2 Eval check (Constr.is_case constr:(match 0 with 0 => 0 | S n => n end)).
    #|Ltac2 Eval check (Bool.neg (Constr.is_case constr:(S 0))).
    #|Ltac2 Eval check (Constr.is_rel (Constr.Unsafe.make (Constr.Unsafe.Rel 1))).
    #|Ltac2 Eval check (Bool.neg (Constr.is_rel constr:(0))).
    #|Ltac2 Eval check (Bool.neg (Constr.is_meta constr:(0))).
    #|Ltac2 Eval check (Bool.neg (Constr.is_cast constr:(S 0))).
  l2e2e_suite("constr_is_kind", src)
}

///|
/// test-suite/ltac2/control_tests.v (verbatim)
test "ltac2 e2e: ltac2/control_tests.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|
    #|(** Basic tests for external APIs from Ltac2.Control *)
    #|
    #|Import Ltac2.Control.
    #|Import Ltac2.Ref.
    #|
    #|Ltac2 Type exn ::= [ Error ].
    #|
    #|Fail Ltac2 Eval throw Error.
    #|Fail Ltac2 Eval plus_bt (fun _ => zero Error) throw_bt.
    #|Fail Ltac2 Eval plus_bt (fun _ => zero Error) zero_bt.
    #|Ltac2 Eval plus_bt (fun _ => ()) throw_bt.
    #|Ltac2 Eval plus_bt (fun _ => ()) zero_bt.
    #|
    #|Fail Ltac2 Eval zero Error.
    #|
    #|Fail Ltac2 Eval plus (fun () => throw Error) (fun _ => ()).
    #|
    #|Ltac2 Eval plus (fun () => zero Error) (fun _ => ()).
    #|Ltac2 Eval plus_bt (fun () => zero Error) (fun _ _ => ()).
    #|
    #|Fail Ltac2 Eval case (fun () => throw Error).
    #|
    #|Ltac2 Eval match case (fun () => zero Error) with
    #|  | Val _ => throw Error
    #|  | Err Error => ()
    #|  | Err _ => throw Error
    #|  end.
    #|
    #|Ltac2 Eval
    #|  let n := plus (fun () => 1) (fun _ => 2) in
    #|  if Int.equal n 1 then zero Error else ().
    #|
    #|Fail Ltac2 Eval
    #|  match case (fun () => plus (fun () => 1) (fun _ => 2)) with
    #|  | Val (n,k) =>
    #|      if Int.equal n 1 then zero Error else ()
    #|  | Err _ => throw Error
    #|  end.
    #|
    #|Ltac2 Eval
    #|  match case (fun () => plus (fun () => 1) (fun _ => 2)) with
    #|  | Val (n,k) =>
    #|      if Int.equal n 1 then k Error else throw Error
    #|  | Err _ => throw Error
    #|  end.
    #|
    #|Ltac2 Eval once (fun () => 1).
    #|
    #|Fail Ltac2 Eval
    #|  let n := once (fun () => plus (fun () => 1) (fun _ => 2)) in
    #|  if Int.equal n 1 then zero Error else ().
    #|
    #|Ltac2 Eval
    #|  if Int.equal (numgoals()) 0 then () else throw Error.
    #|
    #|Goal True /\ True.
    #|  if Int.equal (numgoals()) 1 then () else throw Error.
    #|  split.
    #|  if Int.equal (numgoals()) 1 then () else throw Error.
    #|  all:if Int.equal (numgoals()) 2 then () else throw Error.
    #|  all:shelve ().
    #|  all:if Int.equal (numgoals()) 0 then () else throw Error.
    #|Abort.
    #|
    #|Goal tt = tt /\ 2 = 2 /\ True /\ True /\ true = true.
    #|  repeat (match! goal with [ |- _ /\ _ ] => split end).
    #|
    #|  Fail all: dispatch [].
    #|  Fail all: dispatch [fun _ => ()].
    #|  1,2: dispatch [(fun _ => ()); (fun _ => exact (eq_refl 2))].
    #|  all: extend [fun _ => exact (eq_refl tt)] (fun _ => exact I) [fun _ => ()].
    #|
    #|  exact (eq_refl true).
    #|
    #|  all: if Int.equal (numgoals()) 0 then () else throw Error.
    #|
    #|  all: extend [] (fun _ => ()) [].
    #|  Fail all: extend [fun _ => ()] (fun _ => ()) [].
    #|Qed.
    #|
    #|Goal True /\ False.
    #|  split.
    #|  let r := ref 0 in
    #|  enter (fun () =>
    #|           if Int.equal (get r) 0 then (incr r; exact I)
    #|           else ()).
    #|  all: if Int.equal (numgoals()) 1 then () else throw Error.
    #|Abort.
    #|
    #|Goal 1 = 1 /\ 2 = 2 /\ 3 = 3.
    #|  repeat (match! goal with [ |- _ /\ _ ] => split end).
    #|  all:focus 2 3 (fun () => enter (fun () => plus (fun () => exact (eq_refl 2)) (fun _ => exact (eq_refl 3)))).
    #|  Fail focus 2 3 (fun _ => ()).
    #|
    #|  shelve ().
    #|  all: if Int.equal (numgoals()) 0 then () else throw Error.
    #|Abort.
    #|
    #|Goal exists n, n = 0.
    #|  shelve_unifiable ().
    #|  Notations.unshelve eexists.
    #|  all:shelve_unifiable ().
    #|  all: if Int.equal (numgoals()) 1 then () else throw Error.
    #|  exact (eq_refl 0).
    #|Qed.
    #|
    #|Goal True.
    #|  let c := '(_ :> nat) in
    #|  match Constr.Unsafe.kind c with
    #|  | Constr.Unsafe.Evar ev _ => new_goal ev
    #|  | _ => throw Error
    #|  end.
    #|  exact I.
    #|  exact 0.
    #|Qed.
    #|
    #|Goal True.
    #|  Fail progress (fun () => ()).
    #|  progress (fun () => exact I).
    #|Abort.
    #|
    #|Goal 3 = 3 -> 1 = 1 /\ 2 = 2.
    #|  intros H.
    #|  split.
    #|  Fail all: let _ := goal () in ().
    #|  Fail all: let _ := hyps () in ().
    #|  Fail all: let _ := hyp @H in ().
    #|
    #|  reflexivity.
    #|
    #|  if Constr.equal (goal()) '(2 = 2) then () else throw Error.
    #|  if Constr.equal (hyp @H) '&H then () else throw Error.
    #|  Fail let _ := hyp @X in ().
    #|  pose (X := 2).
    #|  if Constr.equal (hyp @X) '&X then () else throw Error.
    #|
    #|  if Option.equal Constr.equal (hyp_value @H) None then () else throw Error.
    #|  if Option.equal Constr.equal (hyp_value @X) (Some '2) then () else throw Error.
    #|
    #|  Ltac2 Eval hyps().
    #|  match hyps () with
    #|  | [ (h, None, hty); (x, Some xbdy, xty) ] =>
    #|      if Ident.equal h @H then () else throw Error;
    #|      if Constr.equal hty '(3 = 3) then () else throw Error;
    #|      if Ident.equal x @X then () else throw Error;
    #|      if Constr.equal xbdy '2 then () else throw Error;
    #|      if Constr.equal xty 'nat then () else throw Error
    #|  | _ => throw Error
    #|  end.
    #|
    #|  refine (fun () => '(eq_refl &X)).
    #|Qed.
    #|
    #|Goal True.
    #|  with_holes (fun _ => ()) (fun () => ()).
    #|  Fail with_holes (fun _ => '_) (fun _ => ()).
    #|  with_holes (fun _ => '_) (fun c => unify $c I).
    #|Abort.
    #|
    #|Ltac2 Eval time (Some "time") (fun () => ()).
    #|
    #|Goal True.
    #|  abstract (Some @subproof) (fun () => exact I).
    #|Qed.
    #|
    #|Ltac2 Eval check_interrupt ().
    #|
    #|Ltac2 Eval
    #|  match case (fun () => '(1 + tt)) with
    #|  | Err (Internal e) =>
    #|      let _ := clear_err_info e in ()
    #|  | _ => throw Error
    #|  end.
    #|
    #|Ltac2 Eval timeout 1 (fun () => ()).
    #|
    #|(* I don't think we can currently get values of type float
    #|   without going through constr primitive floats (no ltac2 parsing for float literals)
    #|   so skipping testing for timeoutf *)
  l2e2e_suite("control_tests", src)
}

///|
/// test-suite/ltac2/conv.v (verbatim)
test "ltac2 e2e: ltac2/conv.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|
    #|Definition foo : nat := 1.
    #|Opaque foo.
    #|
    #|Goal True /\ False.
    #|  (* conversion works *)
    #|  Control.assert_true (Unification.conv_full '4 '(2 + 2)).
    #|  (* conversion fails *)
    #|  Fail Control.assert_true (Unification.conv_full '4 '3).
    #|  (* at most one goal must be focussed *)
    #|  split. Fail all: Unification.conv_full '4 '(2 + 2).
    #|  (* constants are respected *)
    #|  Fail Control.assert_true (Unification.conv_current 'foo '1).
    #|  Control.assert_true (Unification.conv_full 'foo '1).
    #|  (* its the local env that is used *)
    #|  pose (x := 1); Control.assert_true (Unification.conv_full '&x '1).
    #|Abort.
  l2e2e_suite("conv", src)
}

///|
/// test-suite/ltac2/custom_constr.v (verbatim)
test "ltac2 e2e: ltac2/custom_constr.v" {
  let src =
    #|
    #|Require Import Ltac2.Ltac2.
    #|
    #|Module B13462.
    #|
    #|  Axiom plus: nat -> nat -> nat.
    #|
    #|  Declare Custom Entry foo.
    #|
    #|  Definition enter{T: Type}: T -> T := @id T.
    #|
    #|  Notation "a +++ b" := (plus a b) (in custom foo at level 5, a custom foo, b custom foo).
    #|  Notation "x" := x (in custom foo at level 0, x ident).
    #|  Notation "{{ x }}" := (enter x) (x custom foo at level 5).
    #|
    #|  Ltac2 Notation "go" "(" a(constr(custom(foo))) ")" := pose $a as x.
    #|
    #|  Goal forall (p q: nat), False.
    #|  Proof.
    #|    intros.
    #|    go (p +++ q).
    #|  Abort.
    #|
    #|End B13462.
    #|
    #|Declare Custom Entry bar.
    #|
    #|Fail Ltac2 Notation "foo" a(constr(custom(foo))) := a.
    #|Succeed Ltac2 Notation "foo" a(constr(custom(B13462.foo))) := a.
    #|
    #|Fail Ltac2 Notation "foo" a(constr(custom(foo,bar))) := a.
    #|
    #|Fail Ltac2 Notation "foo" a(constr(level(-10))) := a.
    #|Fail Ltac2 Notation "foo" a(constr(level(bar))) := a.
    #|
    #|Ltac2 Notation "foo" a(constr(level(10))) := a.
    #|Ltac2 Eval foo S 0.
    #|Ltac2 Eval (foo S : constr). (* ": constr" is a ltac2 cast not a term cast *)
    #|
    #|Fail Ltac2 Notation "bar" a(constr(level(10),level(10))) := a.
    #|Ltac2 Notation "bar" a(constr(custom(bar),level(0))) "!" := a.
    #|Ltac2 Notation "bar" a(constr) "!" := a.
    #|
    #|Notation "!! x" := (S x : bool) (in custom bar at level 10, x custom bar at level 0).
    #|Notation "##" := (0:bool) (in custom bar).
    #|
    #|Notation "!! x" := (S x) (at level 2).
    #|
    #|Ltac2 Eval bar !! 0 !. (* picked bar with argument in constr so succeeds *)
    #|Fail Ltac2 Eval bar ## !. (* picked bar with argument in custom bar so fails (nat <> bool) *)
  l2e2e_suite("custom_constr", src)
}

///|
/// test-suite/ltac2/custom_entry.v (verbatim)
test "ltac2 e2e: ltac2/custom_entry.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|
    #|Ltac2 Custom Entry mycustom.
    #|
    #|Ltac2 Notation "mycustom:(" x(mycustom) ")" := x.
    #|
    #|(* NB this test declares level not in order deliberately *)
    #|
    #|(* custom entries get autodeclared as RIGHTA, but we can still do left
    #|   associative notations *)
    #|Ltac2 Notation x(self) "+" y(next) : mycustom(2) := (x, y).
    #|
    #|(* we can also do right associative notations *)
    #|Ltac2 Notation x(self) "-" y(self) : mycustom(1) := (x, y).
    #|
    #|(* put back atomic tactics in mycustom *)
    #|Ltac2 Notation x(tactic(0)) : mycustom(0) := x.
    #|
    #|Ltac2 Eval (mycustom:("" + 1 + true) : (string * int) * bool).
    #|Ltac2 Eval (mycustom:("" - 1 - true) : string * (int * bool)).
    #|
    #|(* - (level 1) binds stronger than + (level 2) *)
    #|Ltac2 Eval (mycustom:("" + 1 - true) : string * (int * bool)).
    #|Ltac2 Eval (mycustom:("" - 1 + true) : (string * int) * bool).
    #|
    #|
    #|Ltac2 Custom Entry math.
    #|
    #|(* unspecified level means highest possible level *)
    #|Ltac2 Notation "math:(" x(math) ")" : 0 := x.
    #|Ltac2 Notation "(" x(math) ")" : math(0) := x.
    #|
    #|(* next on the right: these are all left associative *)
    #|Ltac2 Notation x(self) "<" y(next) : math(70) := (Int.lt x y).
    #|Ltac2 Notation x(self) "<=" y(next) : math(70) := (Int.le x y).
    #|Ltac2 Notation x(self) "=" y(next) : math(70) := (Int.equal x y).
    #|Ltac2 Notation x(self) "+" y(next) : math(50) := (Int.add x y).
    #|Ltac2 Notation x(self) "-" y(next) : math(50) := (Int.sub x y).
    #|Ltac2 Notation x(self) "*" y(next) : math(40) := (Int.mul x y).
    #|Ltac2 Notation x(self) "/" y(next) : math(40) := (Int.div x y).
    #|
    #|Ltac2 Notation "-" x(self) : math(35) := (Int.neg x).
    #|
    #|(* ltac2_atom and int aren't available as a custom entry (should it
    #|   be?) so we need to use tactic(0) to parse ltac2 references and
    #|   literal ints
    #|
    #|   Since tactic(0) includes parenthesized tactics we can't insert it
    #|   directly like we did for mycustom, so instead use the ' prefix *)
    #|Ltac2 Notation "'" x(tactic(0)) : math(0) := x.
    #|
    #|Ltac2 Eval Control.assert_true (Int.equal 14 math:('2 + '3 * '4)).
    #|Ltac2 Eval Control.assert_true (Int.equal 20 math:(('2 + '3) * '4)).
    #|
    #|Ltac2 Eval Control.assert_true math:('2 < '2 + '1).
    #|Ltac2 Eval Control.assert_false math:('2 < '2 - '1).
    #|
    #|Ltac2 Eval Control.assert_true math:('3 = '0 - - '3).
    #|Ltac2 Eval Control.assert_true math:('2 = '3 * '2 / '3).
    #|Ltac2 Eval Control.assert_true math:('0 = '3 * ('2 / '3)).
    #|
    #|Ltac2 Eval Control.assert_true math:(- - '1 = - - - - '1).
    #|
    #|(* future work: autodeclare unknown levels *)
    #|Fail Ltac2 Notation "bad" x(mycustom(3)) : mycustom(2) := x.
    #|(* Ltac2 Eval mycustom:(bad 0). *)
  l2e2e_suite("custom_entry", src)
}

///|
/// test-suite/ltac2/default_record.v (verbatim)
test "ltac2 e2e: ltac2/default_record.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|
    #|Ltac2 Type 'a foo := { a : 'a; b : 'a }.
    #|
    #|Ltac2 foo1 () := { { a := (); b := () } with a := () }.
    #|
    #|Fail Ltac2 foo2 () := { { a := (); b := () } with a := 2 }.
    #|
    #|Ltac2 Type ('a,'b) bar := { aa : 'a; bb : 'b }.
    #|
    #|Ltac2 bar1 () := { { aa := (); bb := () } with aa := () }.
    #|
    #|Ltac2 bar2 () := { { aa := (); bb := () } with aa := 2 }.
    #|
    #|Fail Ltac2 foobar () := { { a := (); b := () } with aa := () }.
    #|
    #|Ltac2 varvar v := { v with aa := () }.
    #|Print varvar.
    #|
    #|(* From #17764 *)
    #|Module Point.
    #|  Ltac2 Type t := { x : int ; y : int }.
    #|
    #|  Ltac2 origin : t := { x := 0; y := 0; }.
    #|
    #|End Point.
    #|
    #|Ltac2 Eval { Point.origin with Point.y := 1; }.
  l2e2e_suite("default_record", src)
}

///|
/// test-suite/ltac2/deprecation.v (verbatim)
test "ltac2 e2e: ltac2/deprecation.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|
    #|Set Warnings "+deprecated".
    #|
    #|Ltac2 Type foo := [
    #|  | #[deprecated(since="bar")] Bar
    #|  | #[deprecated(since="baz")] Baz
    #|  ].
    #|
    #|(* can still use foo even if its constructors are deprecated *)
    #|Ltac2 diagonal (x:foo) := (x, x).
    #|
    #|(* deprecated constructors warn when using them to construct values *)
    #|Fail Ltac2 nobuild := Bar.
    #|
    #|(* deprecated constructors also warn when matching on them *)
    #|Fail Ltac2 nomatch x :=
    #|  match x with
    #|  | Bar => 0
    #|  | _ => 1
    #|  end.
    #|
    #|(* warnings are per constructor so we can disable one and not the other
    #|   (because this test uses difference "since" annotations) *)
    #|Set Warnings "-deprecated-since-bar".
    #|
    #|Fail Ltac2 nobuild := Baz.
    #|
    #|Ltac2 build_warn_bar_disabled := Bar.
    #|
    #|(* warnings are per constructor, so we still can't match on Baz *)
    #|Fail Ltac2 nomatch x :=
    #|  match x with
    #|  | Baz => 0
    #|  | _ => 1
    #|  end.
    #|
    #|(* but we can match on Bar with its warning disabled *)
    #|Ltac2 match_warn_bar_disabled x :=
    #|  match x with
    #|  | Bar => 0
    #|  | _ => 1
    #|  end.
    #|
    #|(* the warning is at intern time *)
    #|Ltac2 Abbreviation bar_nota := Bar.
    #|
    #|Ltac2 Notation "isBar_nota" x(tactic) := match x with Bar => true | _ => false end.
    #|
    #|Set Warnings "+deprecated-since-bar".
    #|
    #|(* sanity check *)
    #|Fail Ltac2 nobuild := Bar.
    #|
    #|Ltac2 bar_def := bar_nota.
    #|
    #|Ltac2 isBar_def x := isBar_nota x.
    #|
    #|Ltac2 Eval Control.assert_true (isBar_def bar_def).
    #|
    #|#[warnings="-deprecated-since-baz"]
    #|  Ltac2 Eval Control.assert_false (isBar_def Baz).
  l2e2e_suite("deprecation", src)
}

///|
/// test-suite/ltac2/errors.v (verbatim)
test "ltac2 e2e: ltac2/errors.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|
    #|Goal True.
    #|Proof.
    #|let x := Control.plus
    #|  (fun () => let _ := constr:(nat -> 0) in 0)
    #|  (fun e => match e with Not_found => 1 | _ => 2 end) in
    #|match Int.equal x 2 with
    #|| true => ()
    #|| false => Control.throw (Tactic_failure None)
    #|end.
    #|Abort.
  l2e2e_suite("errors", src)
}

///|
/// test-suite/ltac2/evar.v (verbatim)
test "ltac2 e2e: ltac2/evar.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|
    #|Goal exists (a: nat), a = 1.
    #|Proof.
    #|  match! goal with
    #|  | [ |- ?g ] => Control.assert_false (Constr.has_evar g)
    #|  end.
    #|  eexists.
    #|  match! goal with
    #|  | [ |- ?g ] => Control.assert_true (Constr.has_evar g)
    #|  end.
    #|  match! goal with
    #|  | [ |- ?x = ?y ] =>
    #|    Control.assert_true (Constr.is_evar x);
    #|    Control.assert_false (Constr.is_evar y)
    #|  end.
    #|Abort.
  l2e2e_suite("evar", src)
}

///|
/// test-suite/ltac2/example1.v (verbatim)
test "ltac2 e2e: ltac2/example1.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|
    #|Import Ltac2.Control.
    #|
    #|(** Alternative implementation of the hyp primitive *)
    #|Ltac2 get_hyp_by_name x :=
    #|  let h := hyps () in
    #|  let rec find x l := match l with
    #|  | [] => zero Not_found
    #|  | p :: l =>
    #|    match p with
    #|    | (id, _, t) =>
    #|      match Ident.equal x id with
    #|      | true => t
    #|      | false => find x l
    #|      end
    #|    end
    #|  end in
    #|  find x h.
    #|
    #|Print Ltac2 get_hyp_by_name.
    #|
    #|Goal forall n m, n + m = 0 -> n = 0.
    #|Proof.
    #|refine (fun () => '(fun n m H => _)).
    #|let t := get_hyp_by_name @H in Message.print (Message.of_constr t).
    #|let t := get_hyp_by_name @H in Message.print (Message.of_lconstr t).
    #|Abort.
  l2e2e_suite("example1", src)
}

///|
/// test-suite/ltac2/example2.v (verbatim)
test "ltac2 e2e: ltac2/example2.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|
    #|Import Ltac2.Notations.
    #|
    #|Set Default Goal Selector "all".
    #|
    #|Goal exists n, n = 0.
    #|Proof.
    #|split with (x := 0).
    #|reflexivity.
    #|Qed.
    #|
    #|Goal exists n, n = 0.
    #|Proof.
    #|split with 0.
    #|split.
    #|Qed.
    #|
    #|Goal exists n, n = 0.
    #|Proof.
    #|let myvar := Std.NamedHyp @x in split with ($myvar := 0).
    #|split.
    #|Qed.
    #|
    #|Goal (forall n : nat, n = 0 -> False) -> True.
    #|Proof.
    #|intros H.
    #|eelim &H.
    #|split.
    #|Qed.
    #|
    #|Goal (forall n : nat, n = 0 -> False) -> True.
    #|Proof.
    #|intros H.
    #|elim &H with 0.
    #|split.
    #|Qed.
    #|
    #|Goal forall (P : nat -> Prop), (forall n m, n = m -> P n) -> P 0.
    #|Proof.
    #|intros P H.
    #|Fail apply &H.
    #|apply &H with (m := 0).
    #|split.
    #|Qed.
    #|
    #|Goal forall (P : nat -> Prop), (forall n m, n = m -> P n) -> (0 = 1) -> P 0.
    #|Proof.
    #|intros P H e.
    #|apply &H with (m := 1) in e.
    #|exact e.
    #|Qed.
    #|
    #|Goal forall (P : nat -> Prop), (forall n m, n = m -> P n) -> P 0.
    #|Proof.
    #|intros P H.
    #|eapply &H.
    #|split.
    #|Qed.
    #|
    #|Goal exists n, n = 0.
    #|Proof.
    #|Fail constructor 1.
    #|constructor 1 with (x := 0).
    #|split.
    #|Qed.
    #|
    #|Goal exists n, n = 0.
    #|Proof.
    #|econstructor 1.
    #|split.
    #|Qed.
    #|
    #|Goal forall n, 0 + n = n.
    #|Proof.
    #|intros n.
    #|induction &n as [|n] using nat_rect; split.
    #|Qed.
    #|
    #|Goal forall n, 0 + n = n.
    #|Proof.
    #|intros n.
    #|let n := @X in
    #|let q := Std.NamedHyp @P in
    #|induction &n as [|$n] using nat_rect with ($q := fun m => 0 + m = m); split.
    #|Qed.
    #|
    #|Goal forall n, 0 + n = n.
    #|Proof.
    #|intros n.
    #|destruct &n as [|n] using nat_rect; split.
    #|Qed.
    #|
    #|Goal forall n, 0 + n = n.
    #|Proof.
    #|intros n.
    #|let n := @X in
    #|let q := Std.NamedHyp @P in
    #|destruct &n as [|$n] using nat_rect with ($q := fun m => 0 + m = m); split.
    #|Qed.
    #|
    #|Goal forall b1 b2, andb b1 b2 = andb b2 b1.
    #|Proof.
    #|intros b1 b2.
    #|destruct &b1 as [|], &b2 as [|]; split.
    #|Qed.
    #|
    #|Goal forall n m, n = 0 -> n + m = m.
    #|Proof.
    #|intros n m Hn.
    #|rewrite &Hn; split.
    #|Qed.
    #|
    #|Goal forall n m p, n = m -> p = m -> 0 = n -> p = 0.
    #|Proof.
    #|intros n m p He He' Hn.
    #|rewrite &He, <- &He' in Hn.
    #|rewrite &Hn.
    #|split.
    #|Qed.
    #|
    #|Goal forall n m, (m = n -> n = m) -> m = n -> n = 0 -> m = 0.
    #|Proof.
    #|intros n m He He' He''.
    #|rewrite <- &He by assumption.
    #|Control.refine (fun () => &He'').
    #|Qed.
    #|
    #|Goal forall n (r := if true then n else 0), r = n.
    #|Proof.
    #|intros n r.
    #|hnf in r.
    #|split.
    #|Qed.
    #|
    #|Goal 1 = 0 -> 0 = 0.
    #|Proof.
    #|intros H.
    #|pattern 0 at 1.
    #|let occ := 2 in pattern 1 at 1, 0 at $occ in H.
    #|reflexivity.
    #|Qed.
    #|
    #|Goal 1 + 1 = 2.
    #|Proof.
    #|vm_compute.
    #|reflexivity.
    #|Qed.
    #|
    #|Goal 1 + 1 = 2.
    #|Proof.
    #|native_compute.
    #|reflexivity.
    #|Qed.
    #|
    #|Goal 1 + 1 = 2 - 0 -> True.
    #|Proof.
    #|intros H.
    #|vm_compute plus in H.
    #|reflexivity.
    #|Qed.
    #|
    #|Goal 1 = 0 -> True /\ True.
    #|Proof.
    #|intros H.
    #|split; fold (1 + 0) (1 + 0) in H.
    #|reflexivity.
    #|Qed.
    #|
    #|Goal 1 + 1 = 2.
    #|Proof.
    #|cbv [ Nat.add ].
    #|reflexivity.
    #|Qed.
    #|
    #|Goal 1 + 1 = 2.
    #|Proof.
    #|let x := reference:(Nat.add) in
    #|cbn beta iota delta [ $x ].
    #|reflexivity.
    #|Qed.
    #|
    #|Goal 1 + 1 = 2.
    #|Proof.
    #|simpl beta.
    #|reflexivity.
    #|Qed.
    #|
    #|Goal 1 + 1 = 2.
    #|Proof.
    #|lazy.
    #|reflexivity.
    #|Qed.
    #|
    #|Goal let x := 1 + 1 - 1 in x = x.
    #|Proof.
    #|intros x.
    #|unfold &x at 1.
    #|let x := reference:(Nat.sub) in unfold Nat.add, $x in x.
    #|reflexivity.
    #|Qed.
    #|
    #|Goal exists x y : nat, x = y.
    #|Proof.
    #|exists 0, 0; reflexivity.
    #|Qed.
    #|
    #|Goal exists x y : nat, x = y.
    #|Proof.
    #|eexists _, 0; reflexivity.
    #|Qed.
    #|
    #|Goal exists x y : nat, x = y.
    #|Proof.
    #|refine '(let x := 0 in _).
    #|eexists; exists &x; reflexivity.
    #|Qed.
    #|
    #|Goal True.
    #|Proof.
    #|pose (X := True).
    #|constructor.
    #|Qed.
    #|
    #|Goal True.
    #|Proof.
    #|pose True as X.
    #|constructor.
    #|Qed.
    #|
    #|Goal True.
    #|Proof.
    #|let x := @foo in
    #|set ($x := True) in * |-.
    #|constructor.
    #|Qed.
    #|
    #|Goal 0 = 0.
    #|Proof.
    #|remember 0 as n eqn: foo at 1.
    #|rewrite foo.
    #|reflexivity.
    #|Qed.
    #|
    #|Goal True.
    #|Proof.
    #|assert (H := 0 + 0).
    #|constructor.
    #|Qed.
    #|
    #|Goal True.
    #|Proof.
    #|assert (exists n, n = 0) as [n Hn].
    #|+ exists 0; reflexivity.
    #|+ exact I.
    #|Qed.
    #|
    #|Goal True -> True.
    #|Proof.
    #|assert (H : 0 + 0 = 0) by reflexivity.
    #|intros x; exact x.
    #|Qed.
    #|
    #|Goal True.
    #|Proof.
    #|enough (H := 0 + 0).
    #|constructor.
    #|Qed.
    #|
    #|Goal True.
    #|Proof.
    #|enough (exists n, n = 0) as [n Hn].
    #|+ exact I.
    #|+ exists 0; reflexivity.
    #|Qed.
    #|
    #|Goal True -> True.
    #|Proof.
    #|enough (H : 0 + 0 = 0) by (intros x; exact x).
    #|reflexivity.
    #|Qed.
    #|
    #|Goal 1 + 1 = 2.
    #|Proof.
    #|change (?a + 1 = 2) with (2 = $a + 1).
    #|reflexivity.
    #|Qed.
    #|
    #|Goal (forall n, n = 0 -> False) -> False.
    #|Proof.
    #|intros H.
    #|specialize (H 0 eq_refl).
    #|destruct H.
    #|Qed.
    #|
    #|Goal (forall n, n = 0 -> False) -> False.
    #|Proof.
    #|intros H.
    #|specialize (H 0 eq_refl) as [].
    #|Qed.
  l2e2e_suite("example2", src)
}

///|
/// test-suite/ltac2/fragile_matching.v (verbatim)
test "ltac2 e2e: ltac2/fragile_matching.v" {
  let src =
    #|(* test copied from ocaml's fragile_matching.ml test as of ocaml b02c7ca08 *)
    #|
    #|Require Import Ltac2.Ltac2.
    #|
    #|(* Tests for stack-overflow crashes caused by a combinatorial
    #|   explosition in fragile pattern checking. *)
    #|
    #|Module SyntheticTest.
    #|
    #|  Ltac2 Type t := [ A | B ].
    #|
    #|  Ltac2 f x :=
    #|    match x with
    #|    | A,A,A,A,A, A,A,A,A,A, A,A,A,A,A, A,A,A => 1
    #|    | (A|B),(A|B),(A|B),(A|B),(A|B),
    #|      (A|B),(A|B),(A|B),(A|B),(A|B),
    #|      (A|B),(A|B),(A|B),(A|B),(A|B),
    #|      (A|B),(A|B),(A|B) =>  2
    #|    end.
    #|
    #|End SyntheticTest.
    #|
    #|Module RealCodeTest.
    #|  (* from Alex Fedoseev *)
    #|
    #|  Ltac2 Type ('a,'b) result := [ Ok ('a) | Err ('b) ].
    #|
    #|  Ltac2 Type visibility := [Shown | Hidden].
    #|
    #|  Ltac2 Type ('outputValue, 'message) fieldStatus :=
    #|  [ Pristine
    #|  | Dirty (('outputValue, 'message) result, visibility) ].
    #|
    #|  Ltac2 Type message := string.
    #|
    #|  Ltac2 Type rec fieldsStatuses := {
    #|    iaasStorageConfigurations :
    #|      iaasStorageConfigurationFieldsStatuses array;
    #|  }
    #|
    #|  with iaasStorageConfigurationFieldsStatuses := {
    #|    startDate : (int, message) fieldStatus;
    #|    term : (int, message) fieldStatus;
    #|    rawStorageCapacity : (int, message) fieldStatus;
    #|    diskType : (string option, message) fieldStatus;
    #|    connectivityMethod : (string option, message) fieldStatus;
    #|    getRequest : (int option, message) fieldStatus;
    #|    getRequestUnit : (string option, message) fieldStatus;
    #|    putRequest : (int option, message) fieldStatus;
    #|    putRequestUnit : (string option, message) fieldStatus;
    #|    transferOut : (int option, message) fieldStatus;
    #|    transferOutUnit : (string option, message) fieldStatus;
    #|    region : (string option, message) fieldStatus;
    #|    cloudType : (string option, message) fieldStatus;
    #|    description : (string option, message) fieldStatus;
    #|    features : (string array, message) fieldStatus;
    #|    accessTypes : (string array, message) fieldStatus;
    #|    certifications : (string array, message) fieldStatus;
    #|    additionalRequirements : (string option, message) fieldStatus;
    #|  }.
    #|
    #|  Ltac2 Type interface := { dirty : unit -> bool }.
    #|
    #|  Ltac2 useForm () := {
    #|    dirty := (fun () =>
    #|      Array.for_all
    #|        (fun item =>
    #|          match item with
    #|          | {
    #|              additionalRequirements := Pristine;
    #|              certifications := Pristine;
    #|              accessTypes := Pristine;
    #|              features := Pristine;
    #|              description := Pristine;
    #|              cloudType := Pristine;
    #|              region := Pristine;
    #|              transferOutUnit := Pristine;
    #|              transferOut := Pristine;
    #|              putRequestUnit := Pristine;
    #|              putRequest := Pristine;
    #|              getRequestUnit := Pristine;
    #|              getRequest := Pristine;
    #|              connectivityMethod := Pristine;
    #|              diskType := Pristine;
    #|              rawStorageCapacity := Pristine;
    #|              term := Pristine;
    #|              startDate := Pristine;
    #|            } =>
    #|            false
    #|          | {
    #|              additionalRequirements := Pristine | Dirty _ _;
    #|              certifications := Pristine | Dirty _ _;
    #|              accessTypes := Pristine | Dirty _ _;
    #|              features := Pristine | Dirty _ _;
    #|              description := Pristine | Dirty _ _;
    #|              cloudType := Pristine | Dirty _ _;
    #|              region := Pristine | Dirty _ _;
    #|              transferOutUnit := Pristine | Dirty _ _;
    #|              transferOut := Pristine | Dirty _ _;
    #|              putRequestUnit := Pristine | Dirty _ _;
    #|              putRequest := Pristine | Dirty _ _;
    #|              getRequestUnit := Pristine | Dirty _ _;
    #|              getRequest := Pristine | Dirty _ _;
    #|              connectivityMethod := Pristine | Dirty _ _;
    #|              diskType := Pristine | Dirty _ _;
    #|              rawStorageCapacity := Pristine | Dirty _ _;
    #|              term := Pristine | Dirty _ _;
    #|              startDate := Pristine | Dirty _ _;
    #|            } =>
    #|            true
    #|          end)
    #|        Array.empty)
    #|    }.
    #|
    #|End RealCodeTest.
    #|
    #|Module Parsing.
    #|  (* additional parsing tests not from ocaml *)
    #|
    #|  (* the first command should not parse as the second *)
    #|  Ltac2 Eval fun x => match x with _ :: _ | _ as x => x end.
    #|  Fail Ltac2 Eval fun x => match x with _ :: _ | (_ as x) => x end.
    #|
    #|  (* #21045 *)
    #|  Ltac2 Eval match [10; 20; 30; 40] with x :: y :: z => x :: y :: z | _ => [] end.
    #|
    #|End Parsing.
  l2e2e_suite("fragile_matching", src)
}

///|
/// test-suite/ltac2/goal_select.v (verbatim)
test "ltac2 e2e: ltac2/goal_select.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|
    #|Set Default Goal Selector "!".
    #|
    #|Lemma foo : (False -> False) /\ True.
    #|Proof.
    #|  split.
    #|  Fail ().
    #|  all: ().
    #|  1,2: ().
    #|  Fail all: exact I.
    #|  2: exact I.
    #|  exact (fun x => x).
    #|Qed.
  l2e2e_suite("goal_select", src)
}

///|
/// test-suite/ltac2/ind.v (verbatim)
test "ltac2 e2e: ltac2/ind.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|Require Import Ltac2.Option.
    #|
    #|Ltac2 Eval
    #|  let nat := Option.get (Env.get [@Corelib; @Init; @Datatypes; @nat]) in
    #|  let nat := match nat with
    #|  | Std.IndRef nat => nat
    #|  | _ => Control.throw Not_found
    #|  end in
    #|  let data := Ind.data nat in
    #|  (* Check that there is only one inductive in the block *)
    #|  let ntypes := Ind.nblocks data in
    #|  let () := if Int.equal ntypes 1 then () else Control.throw Not_found in
    #|  let nat' := Ind.repr (Ind.get_block data 0) in
    #|  (* Check it corresponds *)
    #|  let () := if Ind.equal nat nat' then () else Control.throw Not_found in
    #|  let () := if Int.equal (Ind.index nat) 0 then () else Control.throw Not_found in
    #|  (* Check the number of constructors *)
    #|  let nconstr := Ind.nconstructors data in
    #|  let () := if Int.equal nconstr 2 then () else Control.throw Not_found in
    #|  (* Check that we can get the inductive type from a pattern match expression *)
    #|  let tm := '(match 0 with 0 => 0 | S n => n end) in
    #|  let ind := match Constr.Unsafe.kind tm with
    #|   | Constr.Unsafe.Case case _ _ _ _ => Constr.Unsafe.Case.inductive case
    #|   | _ => Control.throw Not_found end in
    #|  (if Ind.equal ind nat then () else Control.throw Not_found);
    #|  (* Create a fresh instance *)
    #|  let s := Ind.get_constructor data 1 in
    #|  let s := Env.instantiate (Std.ConstructRef s) in
    #|  constr:($s 0).
    #|
    #|Ltac2 Eval
    #|  let acc := Option.get (Env.get [@Corelib; @Init; @Wf; @Acc]) in
    #|  let acc := match acc with
    #|  | Std.IndRef acc => acc
    #|  | _ => Control.throw Not_found
    #|  end in
    #|  let data := Ind.data acc in
    #|  let () :=
    #|    if Int.equal (Ind.nparams data) 3 (* A, R, x are parameters. *)
    #|    then () else Control.throw Not_found in
    #|  let () :=
    #|    if Int.equal (Ind.nparams_uniform data) 2 (* A, R are recursively uniform parameters. *)
    #|    then () else Control.throw Not_found in
    #|  let () :=
    #|    if Int.equal (Array.get (Ind.constructor_nargs data) 0) 1
    #|    then () else Control.throw Not_found in
    #|  ()
    #|.
    #|
    #|Inductive ltac2_ind_test (A B: Type) (f : A -> B) (a : A) (b:= f a) : A -> B -> Type
    #|  := c0 (a0 : A) (b0 := f a0) : ltac2_ind_test A B f a a0 b0.
    #|
    #|Ltac2 Eval
    #|  let acc := Option.get (Env.get [@ind; @ltac2_ind_test]) in
    #|  let acc := match acc with
    #|  | Std.IndRef acc => acc
    #|  | _ => Control.throw Not_found
    #|  end in
    #|  let data := Ind.data acc in
    #|  let () :=
    #|    if Int.equal (Ind.nparams data) 4 (* A, B, f, a are parameters. *)
    #|    then () else Control.throw Not_found in
    #|  let () :=
    #|    if Int.equal (Array.get (Ind.constructor_nargs data) 0) 1
    #|                 (* a0 is the only argument of c0. *)
    #|    then () else Control.throw Not_found in
    #|  let () :=
    #|    if Int.equal (Array.get (Ind.constructor_ndecls data) 0) 2
    #|                 (* a0 and b0 can both be bound when pattern matching. *)
    #|    then () else Control.throw Not_found in
    #|  ()
    #|.
  l2e2e_suite("ind", src)
}

///|
/// test-suite/ltac2/int.v (verbatim)
test "ltac2 e2e: ltac2/int.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|Require Ltac2.Int.
    #|Require Ltac2.Bool.
    #|
    #|(* Int comparison functions which throw an exception on unequal *)
    #|
    #|Ltac2 Type exn ::= [ Regression_Test_Failure ].
    #|
    #|Ltac2 check_eq_int a b :=
    #|  if Int.equal a b then () else Control.throw Regression_Test_Failure .
    #|
    #|Ltac2 check_eq_bool a b :=
    #|  if Bool.equal a b then () else Control.throw Regression_Test_Failure .
    #|
    #|Goal True.
    #|  (* Test failure *)
    #|  Fail check_eq_int 2 3.
    #|  Fail check_eq_bool true false.
    #|
    #|  check_eq_bool (Int.equal 2 2) true.
    #|  check_eq_bool (Int.equal 2 3) false.
    #|
    #|  check_eq_int (Int.add 5 7) 12.
    #|  check_eq_int (Int.sub 5 7) -2.
    #|  check_eq_int (Int.mul 5 7) 35.
    #|  check_eq_int (Int.div 7 5) 1.
    #|  check_eq_int (Int.div 7 -5) -1.
    #|  check_eq_int (Int.div -7 5) -1.
    #|  check_eq_int (Int.div -7 -5) 1.
    #|  Fail Ltac2 Eval Int.div 1 0.
    #|  check_eq_int (Int.mod 7 5) 2.
    #|  check_eq_int (Int.mod 7 -5) 2.
    #|  check_eq_int (Int.mod -7 5) -2.
    #|  check_eq_int (Int.mod -7 -5) -2.
    #|  Fail Ltac2 Eval Int.mod 1 0.
    #|  check_eq_int (Int.neg 5) -5.
    #|  check_eq_int (Int.abs -5) 5.
    #|
    #|  check_eq_int (Int.asr 16 2) 4.
    #|  check_eq_int (Int.asr -16 2) -4.
    #|  check_eq_int (Int.lsl 16 2) 64.
    #|  check_eq_int (Int.lsl -16 2) -64.
    #|  check_eq_int (Int.lsr 16 2) 4.
    #|  check_eq_int (Int.compare (Int.lsr -16 2) 0) 1.
    #|  check_eq_int (Int.land 7 12) 4.
    #|  check_eq_int (Int.lor 7 12) 15.
    #|  check_eq_int (Int.lxor 7 12) 11.
    #|  check_eq_int (Int.lnot -1) 0.
    #|
    #|  exact I.
    #|Qed.
  l2e2e_suite("int", src)
}

///|
/// test-suite/ltac2/int_min_max.v (verbatim)
test "ltac2 e2e: ltac2/int_min_max.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|
    #|Ltac2 Type exn ::= [ Regression_Test_Failure ].
    #|Ltac2 check (b : bool) := if b then () else Control.throw Regression_Test_Failure.
    #|
    #|Ltac2 Eval check (Int.equal (Int.min 1 2) 1).
    #|Ltac2 Eval check (Int.equal (Int.min 2 1) 1).
    #|Ltac2 Eval check (Int.equal (Int.min 1 1) 1).
    #|Ltac2 Eval check (Int.equal (Int.min (Int.neg 1) 1) (Int.neg 1)).
    #|Ltac2 Eval check (Int.equal (Int.max 1 2) 2).
    #|Ltac2 Eval check (Int.equal (Int.max 2 1) 2).
    #|Ltac2 Eval check (Int.equal (Int.max (Int.neg 3) (Int.neg 5)) (Int.neg 3)).
  l2e2e_suite("int_min_max", src)
}

///|
/// test-suite/ltac2/lconstr.v (verbatim)
test "ltac2 e2e: ltac2/lconstr.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|
    #|Ltac2 Notation "Assume" _(lconstr) := constructor.
    #|
    #|Goal forall n : nat, True.
    #|Proof.
    #|  intros n.
    #|  Assume n < 10.
    #|Abort.
    #|
    #|Ltac2 Notation "Assume_open" _(open_lconstr) := constructor.
    #|
    #|Goal forall n : nat, True.
    #|Proof.
    #|  intros n.
    #|  Assume_open n < 10.
    #|Abort.
  l2e2e_suite("lconstr", src)
}

///|
/// test-suite/ltac2/ltac1_conversions.v (verbatim)
test "ltac2 e2e: ltac2/ltac1_conversions.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|
    #|Ltac2 Type exn ::= [ Got (Std.intro_pattern option) ].
    #|
    #|(* we can't return a value from a ltac1 notation so we get it out using Control.zero *)
    #|Tactic Notation "foo" simple_intropattern(x) :=
    #|  let f := ltac2:(y |- Control.zero (Got (Ltac1.to_intro_pattern y))) in
    #|  f x.
    #|
    #|Ltac2 Notation "ipat" x(intropattern) := x.
    #|
    #|Goal nat. (* we need an open goal because ltac1 auto focuses *)
    #|  Ltac2 Eval match Control.case (fun () => ltac1:(foo y%nat)) with
    #|    | Err (Got (Some (Std.IntroAction
    #|                         (Std.IntroApplyOn
    #|                            c
    #|                            (Std.IntroNaming (Std.IntroIdentifier id)))))) =>
    #|        Control.assert_true (Ident.equal id @y);
    #|        match! c () with
    #|        | nat => ()
    #|        | _ => Control.throw Assertion_failure
    #|        end
    #|    | Val _ | Err _ => Control.throw Assertion_failure
    #|    end.
    #|
    #|  Ltac2 Eval match Ltac1.to_intro_pattern (Ltac1.of_intro_pattern (ipat ?w)) with
    #|    | Some (Std.IntroNaming (Std.IntroFresh id)) => Control.assert_true (Ident.equal id @w)
    #|    | _ => Control.throw Assertion_failure
    #|    end.
    #|
    #|  Ltac2 Eval
    #|    ltac1:(
    #|      let n := numgoals in
    #|      let t := ltac2:(n |-
    #|        match Ltac1.to_int n with
    #|        | Some 1 => ()
    #|        | _ => Control.throw Assertion_failure
    #|        end)
    #|      in
    #|      t n).
    #|
    #|  Fail Ltac2 Eval
    #|    ltac1:(
    #|      let n := numgoals in
    #|      let t := ltac2:(n |-
    #|        match Ltac1.to_int n with
    #|        | None => ()
    #|        | _ => Control.throw Assertion_failure
    #|        end)
    #|      in
    #|      t n).
    #|
    #|  Ltac2 Eval
    #|   ltac1:(n |- do n assert False; [| | |]) (Ltac1.of_int 2).
    #|
    #|Abort.
  l2e2e_suite("ltac1_conversions", src)
}

///|
/// test-suite/ltac2/ltac2_recursive_nota.v (verbatim)
test "ltac2 e2e: ltac2/ltac2_recursive_nota.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|Notation binder_act := ltac2:(exact eq_refl) (only parsing).
    #|Notation binder x := (binder_act :> x = x) (only parsing).
    #|
    #|#[local] Notation "'test{' x .. y } P" :=
    #|  ((fun x => .. ((fun y => P), binder (fun y => I)) ..), binder (fun x => I))
    #|    (at level 1, x binder, y binder, only parsing).
    #|
    #|Check (test{(aa : nat) (bb : bool)} True).
  l2e2e_suite("ltac2_recursive_nota", src)
}

///|
/// test-suite/ltac2/ltac2env.v (verbatim)
test "ltac2 e2e: ltac2/ltac2env.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|
    #|Ltac2 get_opt o := match o with None => Control.throw Not_found | Some x => x end.
    #|
    #|Goal True.
    #|Proof.
    #|(* Fails at runtime because not fully applied *)
    #|Fail ltac1:(ltac2:(x |- ())).
    #|(* Type mismatch: Ltac1.t vs. constr *)
    #|Fail ltac1:(ltac2:(x |- pose $x)).
    #|(* Check that runtime cast is OK *)
    #|ltac1:(let t := ltac2:(x |- let c := (get_opt (Ltac1.to_constr x)) in pose $c) in t nat).
    #|(* Type mismatch *)
    #|Fail ltac1:(let t := ltac2:(x |- let c := (get_opt (Ltac1.to_constr x)) in pose $c) in t ident:(foo)).
    #|Abort.
  l2e2e_suite("ltac2env", src)
}

///|
/// test-suite/ltac2/ltac2in1.v (verbatim)
test "ltac2 e2e: ltac2/ltac2in1.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|
    #|Import Constr.Unsafe.
    #|
    #|(* manual Ltac1.lambda wrapping *)
    #|Ltac add1 :=
    #|  ltac2val:(Ltac1.lambda (fun y =>
    #|    let y := Option.get (Ltac1.to_constr y) in
    #|    let y := make (App constr:(S) [|y|]) in
    #|    Ltac1.of_constr y)).
    #|
    #|(* automatic Ltac1.lambda wrapping
    #|   also check that it's done in the right order *)
    #|Ltac add1' :=
    #|  ltac2val:(y z |-
    #|    let y := Option.get (Ltac1.to_constr y) in
    #|    let y := make (App constr:(S) [|y|]) in
    #|    Ltac1.of_constr y).
    #|
    #|Set Default Proof Mode "Classic".
    #|
    #|Goal True.
    #|  let z := constr:(0) in
    #|  let v := add1 z in
    #|  constr_eq v 1.
    #|
    #|  let a := constr:(0) in
    #|  let v := add1' a 2 in
    #|  constr_eq v 1.
    #|
    #|  (* currying works *)
    #|  let a := constr:(0) in
    #|  let v := add1' a in
    #|  let v' := v 2 in
    #|  constr_eq v' 1.
    #|
    #|  (* check order of arguments *)
    #|  Fail let a := constr:(0) in
    #|  let v := add1' 2 a in
    #|  constr_eq v 1.
    #|
    #|  (* printer doesn't anomaly *)
    #|  let v := add1' in
    #|  idtac v.
    #|
    #|Abort.
    #|
    #|(* With ltac2:(x) this would succeed without warning
    #|   "this expression should have type unit but has type constr"
    #|   because ltac2:(x) only checks that x has type unifiable with unit.
    #|   It's not a big problem as the constr gets discarded by ltac2:()
    #|   so we just get an incomplete warning (maybe fixed in the future).
    #|
    #|   With ltac2val such a weak check would produce runtime anomalies.
    #| *)
    #|Fail Ltac2 bad x :=
    #|  let c1 := constr:(ltac:(ltac2val:(x))) in
    #|  let c2 := constr:($x) in
    #|  ().
  l2e2e_suite("ltac2in1", src)
}

///|
/// test-suite/ltac2/map.v (verbatim)
test "ltac2 e2e: ltac2/map.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|
    #|Ltac2 Type exn ::= [ Regression_Test_Failure ].
    #|
    #|Ltac2 ensure b := if b then () else Control.throw Regression_Test_Failure.
    #|
    #|Ltac2 sort_int_list l :=
    #|  FSet.elements
    #|    (List.fold_left (fun acc x => FSet.add x acc) (FSet.empty FSet.Tags.int_tag) l).
    #|
    #|Ltac2 Eval
    #|  ensure (List.equal Int.equal [1;2;5;8] (sort_int_list [2;5;1;8])).
    #|
    #|Ltac2 Eval
    #|  ensure (FSet.is_empty (FSet.empty FSet.Tags.int_tag)).
    #|
    #|Ltac2 Eval
    #|  ensure (Bool.neg (FSet.is_empty (FSet.add "hello" (FSet.empty FSet.Tags.string_tag)))).
    #|
    #|Ltac2 Eval
    #|  ensure (FSet.is_empty (FSet.remove "hello" (FSet.add "hello" (FSet.empty FSet.Tags.string_tag)))).
    #|
    #|Ltac2 Eval
    #|  ensure (Bool.neg (FSet.is_empty (FSet.remove "hello" (FSet.add "other" (FSet.add "hello" (FSet.empty FSet.Tags.string_tag)))))).
    #|
    #|Ltac2 Eval
    #|  ensure (FSet.mem "other" (FSet.remove "hello" (FSet.add "other" (FSet.add "hello" (FSet.empty FSet.Tags.string_tag))))).
    #|
    #|Ltac2 Eval
    #|  ensure (Bool.neg (FSet.mem "hello" (FSet.remove "hello" (FSet.add "other" (FSet.add "hello" (FSet.empty FSet.Tags.string_tag)))))).
    #|
    #|Ltac2 Notation "sprintf" fmt(format) := Message.Format.kfprintf (fun m => Message.to_string m) fmt.
    #|
    #|Ltac2 Eval
    #|  let m := FMap.empty FSet.Tags.string_tag in
    #|  let m := FMap.add "one" 1 m in
    #|  let m := FMap.add "two" 2 m in
    #|  let m := FMap.add "three" 3 m in
    #|  let m := FMap.add "four" 4 m in
    #|  let m := FMap.mapi (fun s i => sprintf "%s=%i" s i) m in
    #|  match FMap.find_opt "two" m with
    #|  | None => ensure false
    #|  | Some v => ensure (String.equal "two=2" v)
    #|  end.
    #|
    #|(* types didn't collapse *)
    #|Fail Ltac2 Eval FSet.add 1 (FSet.empty FSet.Tags.string_tag).
  l2e2e_suite("map", src)
}

///|
/// test-suite/ltac2/matching.v (verbatim)
test "ltac2 e2e: ltac2/matching.v" {
  let src =
    #|Require Import Ltac2.Ltac2 Ltac2.Notations.
    #|
    #|Ltac2 Type exn ::= [ Nope ].
    #|
    #|Ltac2 check_constr x y := match Constr.equal x y with
    #|| true => ()
    #|| false => Control.throw Nope
    #|end.
    #|
    #|Ltac2 check_id id id' := match Ident.equal id id' with
    #|| true => ()
    #|| false => Control.throw Nope
    #|end.
    #|
    #|Goal True -> False.
    #|Proof.
    #|Fail
    #|let b := { contents := true } in
    #|let f c :=
    #|  match b.(contents) with
    #|  | true => Message.print (Message.of_constr c); b.(contents) := false; fail
    #|  | false => ()
    #|  end
    #|in
    #|(** This fails because the matching is not allowed to backtrack once
    #|    it commits to a branch*)
    #|lazy_match! '(nat -> bool) with context [?a] => f a end.
    #|lazy_match! Control.goal () with ?a -> ?b => Message.print (Message.of_constr b) end.
    #|
    #|(** This one works by taking the second match context, i.e. ?a := nat *)
    #|let b := { contents := true } in
    #|let f c :=
    #|  match b.(contents) with
    #|  | true => b.(contents) := false; fail
    #|  | false => Message.print (Message.of_constr c)
    #|  end
    #|in
    #|match! '(nat -> bool) with context [?a] => f a end.
    #|Abort.
    #|
    #|Goal forall (i j : unit) (x y : nat) (b : bool), True.
    #|Proof.
    #|Fail match! goal with
    #|| [ h : ?t, h' : ?t |- _ ] => ()
    #|end.
    #|intros i j x y b.
    #|match! goal with
    #|| [ h : ?t, h' : ?t |- _ ] =>
    #|  check_id h @x;
    #|  check_id h' @y
    #|end.
    #|match! reverse goal with
    #|| [ h : ?t, h' : ?t |- _ ] =>
    #|  check_id h @j;
    #|  check_id h' @i
    #|end.
    #|
    #|pose (def1 := 0 + 0).
    #|pose (def2 := true).
    #|match! goal with
    #|| [ h := _ |- _ ] => check_id h @def2
    #|end.
    #|match! reverse goal with
    #|| [ h := _ |- _ ] => check_id h @def1
    #|end.
    #|match! goal with
    #|| [ h := _ : nat |- _ ] => check_id h @def1
    #|end.
    #|match! goal with
    #|| [ h : nat |- _ ] => check_id h @def1
    #|end.
    #|match! reverse goal with
    #|| [ h : nat |- _ ] => check_id h @x
    #|end.
    #|match! goal with
    #|| [ h := ?v |- _ ] => check_constr v constr:(true)
    #|end.
    #|match! goal with
    #|| [ h := context c [ 0 ] |- _ ] => check_constr (Pattern.instantiate c constr:(3)) constr:(3 + 0)
    #|end.
    #|match! goal with
    #|| [ h1 : context [ unit ] , h2 := context [ 0 ] , h3 : context [ bool ] |- _ ] => ()
    #|end.
    #|match! goal with
    #|| [ h1 : unit , h2 := context [ 0 ] , h3 : context [ bool ] |- _ ] => ()
    #|end.
    #|lazy_match! goal with
    #|| [ h1 : context c1 [ ?t1 ] , h2 := context c2 [ Nat.add ?v2 ] , h3 : context c3 [ ?t2 ] |- _ ] =>
    #|    check_constr t1 'bool;
    #|    check_constr v2 '0;
    #|    check_constr t2 'bool;
    #|    check_constr (Pattern.instantiate c1 'Empty_set) 'Empty_set;
    #|    check_constr (Pattern.instantiate c2 '(Nat.add 1)) '(1 + 0);
    #|    check_constr (Pattern.instantiate c3 'unit) 'unit
    #|end.
    #|match! goal with
    #|| [ h1 : unit , h2 := context c2 [ Nat.add ?v2 ] , h3 : context c3 [ ?t2 ] |- _ ] =>
    #|    check_constr v2 '0;
    #|    check_constr t2 'bool;
    #|    check_constr (Pattern.instantiate c2 '(Nat.add 1)) '(1 + 0);
    #|    check_constr (Pattern.instantiate c3 'unit) 'unit
    #|end.
    #|Abort.
    #|
    #|(* Check #79 *)
    #|Goal 2 = 3.
    #|  Control.plus
    #|    (fun ()
    #|     => lazy_match! goal with
    #|    | [ |- 2 = 3 ] => Control.zero (Tactic_failure None)
    #|    | [ |- 2 = _ ] => Control.zero (Tactic_failure (Some (Message.of_string "should not be printed")))
    #|     end)
    #|    (fun e
    #|     => match e with
    #|        | Tactic_failure c
    #|          => match c with
    #|             | None => ()
    #|             | _ => Control.zero e
    #|             end
    #|        | e => Control.zero e
    #|        end).
    #|Abort.
    #|
    #|Fail Ltac2 Eval fun x => match x with (x,x) => x end.
    #|Ltac2 Eval fun x => match x with (x,y) => x end.
    #|
    #|Module StupidTuple.
    #|  Ltac2 foo x :=
    #|    match x with
    #|    | ((a,b),c) => b
    #|    end .
    #|
    #|  Fail Ltac2 Eval foo (1,2).
    #|End StupidTuple.
    #|
    #|Module Empty.
    #|  Ltac2 Type empty := [].
    #|  Ltac2 bar (x:empty) := match x with end.
    #|End Empty.
    #|
    #|Module DeepType.
    #|  Ltac2 Type rec mylist := [ Nil | One (unit option) | Cons (unit option, mylist) ].
    #|
    #|  Fail Ltac2 test x :=
    #|    match x with
    #|    | Nil, _ => ()
    #|    | _, Nil => ()
    #|    | One None, _ => ()
    #|    | _, One None => ()
    #|    end.
    #|
    #|  Fail Ltac2 test x :=
    #|    match x with
    #|    | Nil, _ => ()
    #|    | _, Nil => ()
    #|    | One None, _ => ()
    #|    | _, One None => ()
    #|    | Cons _ _, Cons _ _ => ()
    #|    end.
    #|
    #|  Succeed Ltac2 test x :=
    #|    match x with
    #|    | Nil, _ => ()
    #|    | _, Nil => ()
    #|    | One None, _ => ()
    #|    | _, One None => ()
    #|    | _, _ => ()
    #|    end.
    #|
    #|  Succeed Ltac2 test x :=
    #|    match x with
    #|    | Nil, _ => ()
    #|    | _, Nil => ()
    #|    | One _, _ => ()
    #|    | _, One _ => ()
    #|    | Cons _ _, _ => ()
    #|    | _, Cons _ _ => ()
    #|    end.
    #|End DeepType.
    #|
    #|Module As.
    #|  Ltac2 option_flat x :=
    #|    match x with
    #|    | Some (Some _ as v) => v
    #|    | Some None | None => None
    #|    end.
    #|
    #|  (* this checks that we didn't parse the pattern as "Some (Some (_ as v))" *)
    #|  Ltac2 Eval option_flat (Some (Some 0)).
    #|End As.
    #|
    #|Module Record.
    #|
    #|  Ltac2 bang x := match x with { contents := v } => v end.
    #|
    #|  Ltac2 Type exn ::= [ Regression_Test_Failure ].
    #|
    #|  Ltac2 check_eq_int a b :=
    #|    if Int.equal a b then () else Control.throw Regression_Test_Failure .
    #|
    #|  Print Ltac2 bang.
    #|
    #|  Ltac2 Eval
    #|        let r := { contents := 0 } in
    #|        r.(contents) := 1;
    #|        check_eq_int (bang r) 1.
    #|
    #|  Fail Ltac2 Eval
    #|       let r := { contents := 0 } in
    #|       r.(contents) := 1;
    #|       check_eq_int (bang r) 0.
    #|
    #|  Ltac2 Type foo := { a : int; b : int }.
    #|
    #|  Ltac2 bar x := match x with { a := a } => a end.
    #|
    #|End Record.
    #|
    #|Module Atom.
    #|
    #|  Fail Ltac2 mix_atoms x :=
    #|    match x with
    #|    | 0 | "" => false
    #|    | _ => true
    #|    end.
    #|
    #|  Ltac2 match_int x :=
    #|    match x with
    #|    | 0 => false
    #|    | _ => true
    #|    end.
    #|  Fail Ltac2 dummy : (int * int) -> _ := match_int.
    #|
    #|  Ltac2 match_str x :=
    #|    match x with
    #|    | "" => false
    #|    | _ => true
    #|    end.
    #|  Fail Ltac2 dummy : int -> _ := match_str.
    #|
    #|End Atom.
  l2e2e_suite("matching", src)
}

///|
/// test-suite/ltac2/modules.v (verbatim)
test "ltac2 e2e: ltac2/modules.v" {
  let src =
    #|From Ltac2 Require Import Ltac2.
    #|
    #|Import Module.Notations.
    #|
    #|(* can't use assert because it's a notation... *)
    #|Ltac2 check := Control.assert_true.
    #|
    #|Ltac2 to_string m := Message.to_string (Module.to_message m).
    #|
    #|Fail Ltac2 Eval module:(Ltac2.init).
    #|
    #|Ltac2 Eval check (Module.equal module:(Init) module:(Ltac2.Init)).
    #|
    #|Ltac2 Eval check (Bool.neg (Module.equal module:(Ltac1) module:(Init))).
    #|
    #|Ltac2 Eval check (Bool.neg (Module.equal module:(Ltac2.Notations) module:(Ltac2.Module.Notations))).
    #|
    #|(* nametab based printing, and files are available unqualified (if no conflicts) *)
    #|Ltac2 Eval check (String.equal (to_string module:(Ltac2.Constr)) "Constr").
    #|
    #|(* current file *)
    #|Ltac2 Eval check (String.equal (to_string module:(modules)) "modules").
    #|
    #|Ltac2 Eval check (Bool.neg (Module.is_open module:(Ltac2.Init))).
    #|Ltac2 Eval check (Module.is_library module:(Ltac2.Init)).
    #|Ltac2 Eval check (Bool.neg (Module.is_modtype module:(Ltac2.Init))).
    #|Ltac2 Eval check (Bool.neg (Module.is_functor module:(Ltac2.Init))).
    #|Ltac2 Eval check (Bool.neg (Module.is_bound_module module:(Ltac2.Init))).
    #|
    #|Ltac2 Eval check (Module.is_open module:(modules)).
    #|Ltac2 Eval check (Module.is_library module:(modules)).
    #|Ltac2 Eval check (Bool.neg (Module.is_modtype module:(modules))).
    #|Ltac2 Eval check (Bool.neg (Module.is_functor module:(modules))).
    #|Ltac2 Eval check (Bool.neg (Module.is_bound_module module:(modules))).
    #|
    #|Ltac2 Eval check (Option.is_none (Module.parent_module module:(modules))).
    #|
    #|Ltac2 Eval check (Module.equal (Module.current_module()) module:(modules)).
    #|
    #|(* not checking the full list to make this test more stable *)
    #|Ltac2 Eval check
    #|  (Option.equal Module.equal
    #|     (List.last_opt (Module.loaded_libraries ()))
    #|     (Some module:(Ltac2.Ltac2))).
    #|
    #|Ltac2 Eval check
    #|  (List.mem Module.equal module:(Ltac2.Init) (Module.loaded_libraries())).
    #|
    #|Ltac2 Eval check
    #|  (List.mem Module.equal module:(Prelude) (Module.loaded_libraries())).
    #|
    #|Module Field.
    #|  Import Module.Field.
    #|  Import Std.
    #|
    #|  Ltac2 Type t := [ Submodule (Module.t) | Ref (reference) | Rewrule (Module.Field.rewrule) ].
    #|
    #|  (* XXX move to Std? or new Reference module?? *)
    #|  Ltac2 ref_equal a b :=
    #|    match a, b with
    #|    | VarRef a, VarRef b => Ident.equal a b
    #|    | ConstRef a, ConstRef b => Constant.equal a b
    #|    | IndRef a, IndRef b => Ind.equal a b
    #|    | ConstructRef a, ConstructRef b => Constructor.equal a b
    #|    | (VarRef _ | ConstRef _ | IndRef _ | ConstructRef _), _ => false
    #|    end.
    #|
    #|  Ltac2 equal a b :=
    #|    match a, b with
    #|    | Submodule a, Submodule b => Module.equal a b
    #|    | Ref a, Ref b => ref_equal a b
    #|    | Rewrule _, Rewrule _ => Control.throw_invalid_argument "rewrule not tested here"
    #|    | (Submodule _ | Ref _ | Rewrule _), _ => false
    #|    end.
    #|
    #|  Ltac2 to_adt f :=
    #|    Module.Field.handle f {
    #|        handle_submodule := (fun m => Submodule m);
    #|        handle_reference := (fun r => Ref r);
    #|        handle_rewrule := (fun r => Rewrule r);
    #|      }.
    #|End Field.
    #|Import Field.
    #|
    #|Ltac2 contents m := Option.map (List.map Field.to_adt) (Module.module_contents m).
    #|
    #|Ltac2 contents_equal a b := Option.equal (List.equal Field.equal) a b.
    #|
    #|Module Type T1.
    #|  Module T1_M.
    #|    Parameter x : nat.
    #|
    #|    Ltac2 Eval check (Module.is_open module:(T1)).
    #|    Ltac2 Eval check (Module.is_modtype module:(T1)).
    #|    Ltac2 Eval check (Bool.neg (Module.is_functor module:(T1))).
    #|    Ltac2 Eval check (Bool.neg (Module.is_bound_module module:(T1))).
    #|    Ltac2 Eval check (Bool.neg (Module.is_library module:(T1))).
    #|
    #|    Ltac2 Eval check (Module.is_open module:(T1_M)).
    #|    Ltac2 Eval check (Bool.neg (Module.is_modtype module:(T1_M))).
    #|    Ltac2 Eval check (Bool.neg (Module.is_functor module:(T1_M))).
    #|    Ltac2 Eval check (Bool.neg (Module.is_bound_module module:(T1_M))).
    #|    Ltac2 Eval check (Bool.neg (Module.is_library module:(T1_M))).
    #|
    #|    Ltac2 Eval check (Module.equal (Option.get (Module.parent_module module:(T1_M))) module:(T1)).
    #|    Ltac2 Eval check (Module.equal (Module.module_of_reference reference:(x)) module:(T1_M)).
    #|
    #|    Ltac2 Eval check (Module.equal (Module.current_module()) module:(T1_M)).
    #|
    #|    Ltac2 Eval check
    #|      (contents_equal
    #|         (contents module:(T1))
    #|         (Some [Submodule module:(T1_M)])).
    #|
    #|    Ltac2 Eval check
    #|      (contents_equal
    #|         (contents module:(T1_M))
    #|         (Some [Ref reference:(x)])).
    #|
    #|  End T1_M.
    #|
    #|  Definition xx := T1_M.x.
    #|
    #|  Ltac2 Eval check (Module.is_open module:(T1)).
    #|  Ltac2 Eval check (Module.is_modtype module:(T1)).
    #|  Ltac2 Eval check (Bool.neg (Module.is_functor module:(T1))).
    #|  Ltac2 Eval check (Bool.neg (Module.is_bound_module module:(T1))).
    #|  Ltac2 Eval check (Bool.neg (Module.is_library module:(T1))).
    #|
    #|  Ltac2 Eval check (Bool.neg (Module.is_open module:(T1_M))).
    #|  Ltac2 Eval check (Bool.neg (Module.is_modtype module:(T1_M))).
    #|  Ltac2 Eval check (Bool.neg (Module.is_functor module:(T1_M))).
    #|  Ltac2 Eval check (Bool.neg (Module.is_bound_module module:(T1_M))).
    #|  Ltac2 Eval check (Bool.neg (Module.is_library module:(T1_M))).
    #|
    #|  Ltac2 Eval check (Module.equal (Module.current_module()) module:(T1)).
    #|
    #|  Ltac2 Eval check
    #|    (contents_equal
    #|       (contents module:(T1))
    #|       (Some [Submodule module:(T1_M);
    #|              Ref reference:(xx)])).
    #|
    #|  Ltac2 Eval check
    #|    (contents_equal
    #|       (contents module:(T1_M))
    #|       (Some [Ref reference:(T1_M.x)])).
    #|
    #|End T1.
    #|
    #|Ltac2 Eval check (Bool.neg (Module.is_open module:(T1))).
    #|Ltac2 Eval check (Module.is_modtype module:(T1)).
    #|Ltac2 Eval check (Bool.neg (Module.is_functor module:(T1))).
    #|Ltac2 Eval check (Bool.neg (Module.is_bound_module module:(T1))).
    #|Ltac2 Eval check (Bool.neg (Module.is_library module:(T1))).
    #|
    #|Fail Ltac2 Eval module:(T1.T1_M).
    #|
    #|Ltac2 Eval check (contents_equal (contents module:(T1)) None).
    #|
    #|Module Sub1.
    #|  Module F1 (X:T1).
    #|    Definition double := X.T1_M.x + X.T1_M.x.
    #|
    #|    Ltac2 Eval check (Module.is_open module:(F1)).
    #|    Ltac2 Eval check (Bool.neg (Module.is_modtype module:(F1))).
    #|    Ltac2 Eval check (Module.is_functor module:(F1)).
    #|    Ltac2 Eval check (Bool.neg (Module.is_bound_module module:(F1))).
    #|    Ltac2 Eval check (Bool.neg (Module.is_library module:(F1))).
    #|
    #|    Ltac2 Eval check (Bool.neg (Module.is_open module:(X))).
    #|    Ltac2 Eval check (Bool.neg (Module.is_modtype module:(X))).
    #|    Ltac2 Eval check (Bool.neg (Module.is_functor module:(X))).
    #|    Ltac2 Eval check (Module.is_bound_module module:(X)).
    #|    Ltac2 Eval check (Bool.neg (Module.is_library module:(X))).
    #|
    #|    Ltac2 Eval check (Bool.neg (Module.is_open module:(X.T1_M))).
    #|    Ltac2 Eval check (Bool.neg (Module.is_modtype module:(X.T1_M))).
    #|    Ltac2 Eval check (Bool.neg (Module.is_functor module:(X.T1_M))).
    #|    Ltac2 Eval check (Bool.neg (Module.is_bound_module module:(X.T1_M))).
    #|    Ltac2 Eval check (Bool.neg (Module.is_library module:(X.T1_M))).
    #|
    #|    Ltac2 Eval check (Option.is_none (Module.parent_module module:(X))).
    #|
    #|    Ltac2 Eval check
    #|      (contents_equal
    #|         (contents module:(Sub1))
    #|         (Some [Submodule module:(F1)])).
    #|
    #|    Ltac2 Eval check
    #|      (contents_equal
    #|         (contents module:(F1))
    #|         (Some [Ref reference:(double)])).
    #|
    #|    Ltac2 Eval check
    #|      (contents_equal
    #|         (contents module:(X))
    #|         (Some [Submodule module:(X.T1_M); Ref reference:(X.xx)])).
    #|
    #|  End F1.
    #|
    #|  Definition foo := 42.
    #|
    #|  Ltac2 Eval check (Bool.neg (Module.is_open module:(F1))).
    #|  Ltac2 Eval check (Bool.neg (Module.is_modtype module:(F1))).
    #|  Ltac2 Eval check (Module.is_functor module:(F1)).
    #|  Ltac2 Eval check (Bool.neg (Module.is_bound_module module:(F1))).
    #|  Ltac2 Eval check (Bool.neg (Module.is_library module:(F1))).
    #|
    #|  Ltac2 Eval check (contents_equal (contents module:(F1)) None).
    #|
    #|End Sub1.
  l2e2e_suite("modules", src)
}

///|
/// test-suite/ltac2/noinit.v (verbatim)
test "ltac2 e2e: ltac2/noinit.v" {
  let src =
    #|(* -*- coq-prog-args: ("-noinit"); -*- *)
    #|
    #|Require Import Ltac2.Ltac2.
    #|
    #|Fail Check Corelib.Init.Logic.True.
    #|
    #|Require Import Corelib.Init.Logic.
    #|
    #|Check Corelib.Init.Logic.True.
    #|
    #|Goal True.
    #|  Fail now ().
    #|Abort.
    #|
    #|Require Corelib.Init.Tactics.
    #|
    #|Goal True.
    #|  now ().
    #|Qed.
  l2e2e_suite("noinit", src, noinit=true)
}

///|
/// test-suite/ltac2/numgoals.v (verbatim)
test "ltac2 e2e: ltac2/numgoals.v" {
  let src =
    #|From Ltac2 Require Import Ltac2.
    #|
    #|Lemma zero_numgoals : True.
    #|Proof.
    #|  reflexivity.
    #|  Ltac2 Eval Control.numgoals ().
    #|Qed.
  l2e2e_suite("numgoals", src)
}

///|
/// test-suite/ltac2/operator_notations.v (verbatim)
test "ltac2 e2e: ltac2/operator_notations.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|
    #|(* Associativity *)
    #|Ltac2 Type a.
    #|Ltac2 Type b.
    #|Ltac2 Type rec c := { p : c }.
    #|Ltac2 Type ('x,'y) h := { h : 'y -> 'x }.
    #|
    #|(** Associativity *)
    #|
    #|(* Sanity check: the term does not typecheck when wrongly associated. *)
    #|Fail Ltac2 test_app_assoc_fail (f : b -> a) (g : c -> b) (c : c) :=
    #|  (f @@ g) c.
    #|Succeed Ltac2 test_app_assoc_1 (f : b -> a) (g : c -> b) (c : c) :=
    #|  f @@ g c.
    #|Succeed Ltac2 test_app_assoc_2 (f : b -> a) (g : c -> b) (c : c) :=
    #|  f @@ (g c).
    #|Succeed Ltac2 test_app_assoc_3 (f : b -> a) (g : c -> b) (c : c) :=
    #|  f @@ g @@ c.
    #|Succeed Ltac2 test_app_assoc_4 (f : b -> a) (g : c -> b) (c : c) :=
    #|  f @@ (g @@ c).
    #|
    #|(* Sanity check: the term does not typecheck when wrongly associated. *)
    #|Fail Ltac2 test_pipe_assoc_fail (f : b -> a) (g : c -> b) (c : c) :=
    #|  c |> (g |> f).
    #|Succeed Ltac2 test_pipe_assoc_1 (f : b -> a) (g : c -> b) (c : c) :=
    #|  c |> g |> f.
    #|Succeed Ltac2 test_pipe_assoc_2 (f : b -> a) (g : c -> b) (c : c) :=
    #|  (c |> g) |> f.
    #|
    #|(** Precedence *)
    #|(* Sanity check: the term does not typecheck when the notation level is wrong
    #|   w.r.t. the level of projections. *)
    #|Fail Ltac2 test_app_prec_fail (f : b -> a) (g : c -> b) (c : c) :=
    #|  (f @@ g @@ c).(p).
    #|Ltac2 test_app_prec_1 (f : b -> a) (g : c -> b) (c : c) :=
    #|  f @@ g @@ c.(p).
    #|Ltac2 test_app_prec_2 (f : (a,b) h) (g : c -> b) (c : c) :=
    #|  f.(h) @@ g @@ c.
    #|Ltac2 test_app_prec_3 (f : b -> a) (g : (b,c) h) (c : c) :=
    #|  f @@ g.(h) @@ c.
    #|
    #|Ltac2 test_app_prec_if (g : c -> b) (c : c) :=
    #|  if true then g @@ c else g @@ c.
    #|
    #|(* Sanity check: the term does not typecheck when the notation level is wrong
    #|   w.r.t. the level of projections. *)
    #|Fail Ltac2 test_pip_prec_fail (f : (a,b) h) (g : c -> b) (c : c) :=
    #|  (c |> g |> f).(h).
    #|Ltac2 test_pip_prec_1 (f : (a,b) h) (g : c -> b) (c : c) :=
    #|  c |> g |> f.(h).
    #|Ltac2 test_pipe_prec_2 (f : b -> a) (g : (b,c) h) (c : c) :=
    #|  c |> g.(h) |> f.
    #|Ltac2 test_pipe_prec_3 (f : (a,b) h) (g : (b,c) h) (c : c) :=
    #|  c |> g.(h) |> f.(h).
    #|Ltac2 test_pipe_prec_4 (f : (a,b) h) (g : (b,c) h) (c : c) :=
    #|  c.(p) |> g.(h) |> f.(h).
    #|
    #|Ltac2 test_pipe_prec_if (g : c -> b) (c : c) :=
    #|  if true then c |> g else c |> g.
    #|
    #|Ltac2 test_app_pipe_2 (f : b -> a) (g : c -> b) (c : c) :=
    #|  g @@ c |> f.
    #|
    #|Fail Ltac2 test_app_pipe_fail (f : b -> a) (g : c -> b) (c : c) :=
    #|  f @@ c |> g.
    #|
    #|Ltac2 test_pipe_app_1 (t : b -> c -> a) (b : b) (c : c) :=
    #|  c |> t @@ b.
    #|
    #|(** Relation to other operators at levels 2 and 3 *)
    #|
    #|Ltac2 test_app_comma_left (g : c -> b) (c : c) (a : a) : b * a := g @@ c, a.
    #|Ltac2 test_app_comma_right (g : c -> b) (c : c) (a : a) : a * b := a, g @@ c.
    #|
    #|Ltac2 test_pipe_comma_left (g : c -> b) (c : c) (a : a) : b * a := c |> g, a.
    #|(* [test_pipe_comma_right] is accepted by OCaml. *)
    #|Fail Ltac2 test_pipe_comma_right (g : c -> b) (c : c) (a : a) : a * b := a, c |> g.
    #|
    #|Ltac2 test_app_cons_left (g : c list -> b) (c : c) : b := g @@ c :: [].
    #|(* [test_app_cons_right] is not accepted by OCaml without parentheses around [g @@ c]. *)
    #|Ltac2 test_app_cons_right (g : c -> b list) (b : b) (c : c) : b list := b :: g @@ c.
    #|
    #|Fail Ltac2 test_pipe_cons_left (g : c list -> b) (c : c) : b := c |> g :: [].
    #|Ltac2 test_pipe_cons_right (g : c list -> b) (cs : c list) (c : c) : b := c :: cs |> g.
  l2e2e_suite("operator_notations", src)
}

///|
/// test-suite/ltac2/preterm.v (verbatim)
test "ltac2 e2e: ltac2/preterm.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|
    #|Ltac2 Eval preterm:(notbound).
    #|
    #|Ltac2 Notation "pretermize" t(preterm) := t.
    #|
    #|Ltac2 Eval pretermize notbound.
    #|
    #|(* this check is intern time *)
    #|Fail Ltac2 Eval pretermize (fun x y : x => x).
    #|
    #|Ltac2 Eval Constr.pretype preterm:(nat).
    #|
    #|Fail Ltac2 Eval Constr.pretype preterm:(notbound).
    #|Fail Ltac2 Eval Constr.pretype preterm:(nat = 0).
    #|
    #|(* strict check *)
    #|Fail Ltac2 baz () := preterm:(notbound).
    #|
    #|(* variable capture *)
    #|Ltac2 Eval
    #|  let x := preterm:(n = n) in
    #|  constr:(forall n:nat, ltac2:(Control.refine (fun () => Constr.pretype x))).
    #|
    #|Ltac2 Notation "mypreterm:(" x(lpreterm) ")" := x.
    #|
    #|Ltac2 Eval mypreterm:(0 = 0).
  l2e2e_suite("preterm", src)
}

///|
/// test-suite/ltac2/quot.v (verbatim)
test "ltac2 e2e: ltac2/quot.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|
    #|(** Test for quotations *)
    #|
    #|Ltac2 ref0 () := reference:(&x).
    #|Ltac2 ref1 () := reference:(nat).
    #|Ltac2 ref2 () := reference:(Datatypes.nat).
    #|Fail Ltac2 ref () := reference:(i_certainly_dont_exist).
    #|Fail Ltac2 ref () := reference:(And.Me.neither).
    #|
    #|Goal True.
    #|Proof.
    #|let x := constr:(I) in
    #|let y := constr:((fun z => z) $x) in
    #|Control.refine (fun _ => y).
    #|Qed.
    #|
    #|Goal True.
    #|Proof.
    #|(** Here, Ltac2 should not put its variables in the same environment as
    #|    Ltac1 otherwise the second binding fails as x is bound but not an
    #|    ident. *)
    #|let x := constr:(I) in
    #|let y := constr:((fun x => x) $x) in
    #|Control.refine (fun _ => y).
    #|Qed.
  l2e2e_suite("quot", src)
}

///|
/// test-suite/ltac2/rebind.v (verbatim)
test "ltac2 e2e: ltac2/rebind.v" {
  let src =
    #|Require Import Ltac2.Ltac2 Ltac2.Notations.
    #|
    #|Ltac2 mutable foo () := constructor.
    #|
    #|Goal True.
    #|Proof.
    #|foo ().
    #|Qed.
    #|
    #|Ltac2 Set foo := fun _ => fail.
    #|
    #|Goal True.
    #|Proof.
    #|Fail foo ().
    #|constructor.
    #|Qed.
    #|
    #|
    #|(** Bindings are dynamic *)
    #|
    #|Ltac2 Type rec nat := [O | S (nat)].
    #|
    #|Ltac2 rec nat_eq n m :=
    #|  match n with
    #|  | O => match m with | O => true | S _ => false end
    #|  | S n => match m with | O => false | S m => nat_eq n m end
    #|  end.
    #|
    #|Ltac2 assert_eq n m :=
    #|  match nat_eq n m with
    #|  | true => ()
    #|  | false => Control.throw Assertion_failure end.
    #|
    #|Ltac2 mutable x := O.
    #|Ltac2 y () := x.
    #|Ltac2 Eval (assert_eq (y()) O).
    #|Ltac2 Set x := (S O).
    #|Ltac2 Eval (assert_eq (y()) (S O)).
    #|
    #|Ltac2 mutable quw := fun (n : nat) => O.
    #|Ltac2 Set quw := fun n =>
    #|  match n with
    #|  | O => O
    #|  | S n => S (S (quw n))
    #|  end.
    #|
    #|Ltac2 Eval (quw (S (S O))).
    #|
    #|(** Not the right type *)
    #|Fail Ltac2 Set foo := 0.
    #|
    #|Ltac2 bar () := ().
    #|
    #|(** Cannot redefine non-mutable tactics *)
    #|Fail Ltac2 Set bar := fun _ => ().
    #|
    #|(** Subtype check *)
    #|
    #|Ltac2 rec h x := h x.
    #|
    #|Ltac2 mutable f x := h x.
    #|Fail Ltac2 Set f := fun x => x.
    #|
    #|Ltac2 mutable g x := x.
    #|Ltac2 Set g := h.
    #|
    #|(** Rebinding with old values *)
    #|
    #|
    #|
    #|Ltac2 mutable qux n := S n.
    #|
    #|Ltac2 Set qux as self := fun n => self (self n).
    #|
    #|Ltac2 Eval assert_eq (qux O) (S (S O)).
    #|
    #|Ltac2 mutable quz := O.
    #|
    #|Ltac2 Set quz as self := S self.
    #|
    #|Ltac2 Eval (assert_eq quz (S O)).
    #|
    #|Ltac2 rec addn n :=
    #|  match n with
    #|  | O => fun m => m
    #|  | S n => fun m => S (addn n m)
    #|
    #|  end.
    #|Ltac2 mutable rec quy n :=
    #|  match n with
    #|  | O => S O
    #|  | S n => S (quy n)
    #|  end.
    #|
    #|Ltac2 Set quy as self := fun n =>
    #|                           match n with
    #|                           | O => O
    #|                           | S n => addn (self n) (quy n)
    #|                           end.
    #|Ltac2 Eval (assert_eq (quy (S (S O))) (S (S (S O)))).
    #|Ltac2 Eval (assert_eq (quy (S (S (S O)))) (S (S (S (S (S (S O))))))).
    #|
    #|(*******************************
    #|
    #|      module interactions
    #|
    #|********************************)
    #|
    #|Ltac2 assert_eq_int x y := Control.assert_true (Int.equal x y).
    #|
    #|Module Orig.
    #|  Ltac2 mutable x () := 0.
    #|End Orig.
    #|
    #|Ltac2 Eval assert_eq_int (Orig.x()) 0.
    #|
    #|Module Change1.
    #|  Ltac2 Set Orig.x as y := fun () => Int.add (y()) 1.
    #|  Ltac2 Eval assert_eq_int (Orig.x()) 1.
    #|End Change1.
    #|
    #|(* mutation is export not global by default *)
    #|Ltac2 Eval assert_eq_int (Orig.x()) 0.
    #|
    #|Module Change2.
    #|  Ltac2 Set Orig.x as y := fun () => Int.add 5 (Int.mul (y()) 2).
    #|End Change2.
    #|
    #|Module Test1.
    #|  Import Change1.
    #|
    #|  Ltac2 Eval assert_eq_int (Orig.x()) 1.
    #|
    #|  Import Change2.
    #|
    #|  Ltac2 Eval assert_eq_int (Orig.x()) 7.
    #|End Test1.
    #|
    #|Module Test2.
    #|  Import Change2.
    #|
    #|  Ltac2 Eval assert_eq_int (Orig.x()) 5.
    #|
    #|  Import Change1.
    #|
    #|  Ltac2 Eval assert_eq_int (Orig.x()) 6.
    #|
    #|  (* repeating imports with "as" causes accumulation (!) *)
    #|  Import Change1.
    #|
    #|  Ltac2 Eval assert_eq_int (Orig.x()) 7.
    #|
    #|  Import Change1 Change1.
    #|
    #|  (* Import doesn't deduplicate / assume idempotence (may change in the future?) *)
    #|  Ltac2 Eval assert_eq_int (Orig.x()) 9.
    #|
    #|  Import Orig.
    #|
    #|  (* Importing the original definition does not act as a redefinition to the original value *)
    #|  Ltac2 Eval assert_eq_int (Orig.x()) 9.
    #|End Test2.
    #|
    #|Module E1. Export Change1. End E1.
    #|Module E2. Export Change1. End E2.
    #|Module E3.
    #|  Export E1.
    #|  Export E2.
    #|
    #|  Ltac2 Eval assert_eq_int (Orig.x()) 2.
    #|End E3.
    #|
    #|Module Test3.
    #|  Import E3.
    #|
    #|  (* Import/Export does assume idempotence (!) Change1 only got imported once. *)
    #|  Ltac2 Eval assert_eq_int (Orig.x()) 1.
    #|End Test3.
    #|
    #|Module Depth.
    #|  Ltac2 mutable x () := 0.
    #|  Module Outer.
    #|    Module Inner.
    #|      Ltac2 Set x := fun () => 1.
    #|    End Inner.
    #|  End Outer.
    #|
    #|  Ltac2 Eval assert_eq_int (x()) 0.
    #|
    #|  Import Outer.
    #|  Ltac2 Eval assert_eq_int (x()) 0.
    #|
    #|  Import Inner.
    #|  Ltac2 Eval assert_eq_int (x()) 1.
    #|End Depth.
    #|
    #|Module Locality.
    #|  Ltac2 mutable x () := 0.
    #|
    #|  Module Inner.
    #|    #[local] Ltac2 Set x := fun () => Control.throw Assertion_failure.
    #|  End Inner.
    #|
    #|  Ltac2 Eval x().
    #|
    #|  Module Inner2.
    #|    #[export] Ltac2 Set x := fun () => Control.throw Assertion_failure.
    #|  End Inner2.
    #|
    #|  Ltac2 Eval x().
    #|  Section testS.
    #|    Import Inner2.
    #|    Fail Ltac2 Eval x().
    #|  End testS.
    #|
    #|  Ltac2 Eval x().
    #|  Module Inner3.
    #|    #[global] Ltac2 Set x := fun () => Control.throw Assertion_failure.
    #|  End Inner3.
    #|  Fail Ltac2 Eval x().
    #|
    #|End Locality.
  l2e2e_suite("rebind", src)
}

///|
/// test-suite/ltac2/record_punning.v (verbatim)
test "ltac2 e2e: ltac2/record_punning.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|Module M.
    #|  Ltac2 Type 'a foo := { a : 'a; b : 'a }.
    #|End M.
    #|Import M.
    #|
    #|Ltac2 foo b := { a := (); b }.
    #|
    #|Fail Ltac2 foo' (b:int) := { a := (); b }.
    #|
    #|Ltac2 foo' b := { a := (); M.b }.
  l2e2e_suite("record_punning", src)
}

///|
/// test-suite/ltac2/reorder_goals.v (verbatim)
test "ltac2 e2e: ltac2/reorder_goals.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|
    #|Axiom P : nat -> Prop.
    #|Axiom p : forall n, P n.
    #|
    #|Goal P 1 /\ P 2 /\ P 3 /\ P 4.
    #|Proof.
    #|  repeat split.
    #|  Fail 1:exact (p 3). (* sanity check: "exact (p n)" assert that the goal was originally goal n *)
    #|  all:Control.reorder_goals [1;3;4;2].
    #|  4: exact (p 2).
    #|  Fail all:Control.reorder_goals [1;2]. (* missing goal 3 *)
    #|  Fail all:Control.reorder_goals [1;2;3;3]. (* duplicated goal 3 *)
    #|  Fail all:Control.reorder_goals [1;4;3]. (* non existing goal 4 *)
    #|  all:Control.reorder_goals [3;2;1];
    #|    Control.dispatch [
    #|        (fun () => exact (p 4));
    #|        (fun () => exact (p 3));
    #|        (fun () => exact (p 1))
    #|      ].
    #|Qed.
  l2e2e_suite("reorder_goals", src)
}

///|
/// test-suite/ltac2/rewrite_strat.v (verbatim)
test "ltac2 e2e: ltac2/rewrite_strat.v" {
  let src =
    #|Require Import Setoid.
    #|
    #|From Ltac2 Require Import Ltac2.
    #|From Ltac2 Require Import Std.
    #|From Ltac2 Require Import Rewrite.
    #|
    #|Import Strategy.
    #|
    #|Parameter X : Set.
    #|
    #|Parameter f : X -> X.
    #|Parameter g : X -> X -> X.
    #|Parameter h : nat -> X -> X.
    #|
    #|Parameter lem0 : forall x, f (f x) = f x.
    #|Parameter lem1 : forall x, g x x = f x.
    #|Parameter lem2 : forall n x, h (S n) x = g (h n x) (h n x).
    #|Parameter lem3 : forall x, h 0 x = x.
    #|
    #|#[export] Hint Rewrite lem0 lem1 lem2 lem3 : rew.
    #|
    #|Goal forall x, h 6 x = f x.
    #|  intros.
    #|  time (rewrite_strat (topdown (term preterm:(lem2) true)) None).
    #|  time (rewrite_strat (topdown (term preterm:(lem1) true)) None).
    #|  time (rewrite_strat (topdown (term preterm:(lem0) true)) None).
    #|  time (rewrite_strat (topdown (term preterm:(lem3) true)) None).
    #|  time (rewrite_strat id None).
    #|  reflexivity ().
    #|Undo 6.
    #|  time (rewrite_strat (topdown
    #|          (choice
    #|             (term preterm:(lem2) true)
    #|             (term preterm:(lem1) true)
    #|       )) None).
    #|  time (rewrite_strat (topdown
    #|          (choice
    #|             (term preterm:(lem0) true)
    #|             (term preterm:(lem3) true)
    #|       )) None).
    #|  reflexivity ().
    #|Undo 3.
    #|  time (rewrite_strat (seq
    #|                       (topdown
    #|                          (choice
    #|                             (term preterm:(lem2) true)
    #|                             (term preterm:(lem1) true)
    #|                       ))
    #|                       (topdown
    #|                          (choice
    #|                             (term preterm:(lem0) true)
    #|                             (term preterm:(lem3) true)
    #|                          ))
    #|       ) None).
    #|  reflexivity ().
    #|Undo 2.
    #|  time (rewrite_strat (topdown
    #|                         (choice
    #|                              (choice
    #|                                 (term preterm:(lem2) true)
    #|                                 (term preterm:(lem1) true)
    #|                              )
    #|                              (choice
    #|                                 (term preterm:(lem0) true)
    #|                                 (term preterm:(lem3) true)
    #|                              )
    #|                         )
    #|          ) None).
    #|  reflexivity ().
    #|Undo 2.
    #|  time (rewrite_strat (topdown
    #|                         (choice
    #|                              (term preterm:(lem2) true)
    #|                              (choice
    #|                                 (term preterm:(lem1) true)
    #|                                 (choice
    #|                                    (term preterm:(lem0) true)
    #|                                    (term preterm:(lem3) true)
    #|                                 )
    #|                            )
    #|                         )
    #|       ) None).
    #|  reflexivity ().
    #|Undo 2.
    #|  time (rewrite_strat (topdown
    #|                         (choices [
    #|                              (term preterm:(lem2) true);
    #|                              (term preterm:(lem1) true);
    #|                              (term preterm:(lem0) true);
    #|                              (term preterm:(lem3) true)
    #|                            ]
    #|                         )
    #|          ) None).
    #|  reflexivity ().
    #|Undo 2.
    #|  time (rewrite_strat (fix_
    #|                         (fun f =>
    #|                            seq
    #|                              (choices [
    #|                                   (term preterm:(lem2) true);
    #|                                   (term preterm:(lem1) true);
    #|                                   (term preterm:(lem0) true);
    #|                                   (term preterm:(lem3) true);
    #|                                   (progress (subterms f))
    #|                                 ])
    #|                            (try f)
    #|                         )
    #|       ) None).
    #|  reflexivity ().
    #|Qed.
    #|
    #|Parameter breaker : forall x y, h x y = f y <-> False.
    #|
    #|Goal forall x, h 10 x = f x.
    #|Proof.
    #|  intros.
    #|  time (rewrite_strat (topdown (hints @rew)) None).
    #|  reflexivity ().
    #|Undo 2.
    #|  time (rewrite_strat (any (outermost (hints @rew))) None).
    #|  reflexivity ().
    #|Undo 2.
    #|  time (rewrite_strat (repeat (outermost (hints @rew))) None).
    #|  reflexivity ().
    #|Undo 2.
    #|  time (rewrite_strat (seqs [outermost (Strategy.fold '(6 + ?[?four]))]) None).
    #|  match! goal with
    #|  | [|- h (6 + 4) ?x = f ?x] => ()
    #|  | [|- _] => Control.throw Assertion_failure
    #|  end.
    #|Undo 2.
    #|  time (rewrite_strat (
    #|            choices [
    #|                seqs [fail; term preterm:(breaker) true]; (* fail *)
    #|                seqs [repeat fail; term preterm:(breaker) true];  (* fail *)
    #|                seqs [progress fail; term preterm:(breaker) true];  (* fail *)
    #|                seqs [progress id; term preterm:(breaker) true];  (* fail *)
    #|
    #|                seqs [id;
    #|                      progress refl;
    #|                      any fail;
    #|                      try fail;
    #|                      topdown (hints @rew)
    #|                  ];  (* success *)
    #|
    #|                term preterm:(breaker) true  (* unreachable *)
    #|       ]) None).
    #|  reflexivity ().
    #|Qed.
    #|
    #|Set Printing All.
    #|Set Printing Depth 100000.
    #|
    #|Ltac2 Notation "my_rewrite_strat" x(preterm) := rewrite_strat (topdown (term x true)) None.
    #|Goal (forall x, S x = 0) -> 1 = 0.
    #|intro H.
    #|my_rewrite_strat H.
    #|Abort.
    #|
    #|From Ltac2 Require Import Ltac2 Rewrite.
    #|From Ltac2 Require Import Message.
    #|Ltac2 msg x := print (of_string x).
    #|
    #|Module StratLtac2Matches.
    #|
    #|  Import Strategy.
    #|
    #|  (* Heavy computation if unfolded at any point during unification *)
    #|  Definition foo (n : nat) :=
    #|    Nat.pow 2 n.
    #|
    #|  Ltac2 rew_match carrier lhs _rel :=
    #|   let rhs := Std.eval (Std.Red.vm None) lhs in
    #|   Success {rel := '(@eq $carrier); rhs; prf := '(@eq_refl $carrier $rhs) }.
    #|
    #|  Goal foo (200 + 200) = foo 400.
    #|  Proof.
    #|    rewrite_strat (bottomup (seq (matches pat:(Nat.add _ _)) (tactic rew_match))) None.
    #|    match! goal with
    #|    | [ |- foo 400 = foo 400 ] => id
    #|    end.
    #|    reflexivity.
    #|  Qed.
    #|End StratLtac2Matches.
    #|
    #|Module StratLtac2Tactic.
    #|  Import Strategy.
    #|
    #|  Ltac2 is_closed_add t :=
    #|    match! t with
    #|    | Nat.add _ _ => true
    #|    | _ => false
    #|    end.
    #|
    #|  Ltac2 reduce_fo_ind_value carrier lhs _rel :=
    #|    if Constr.equal carrier '(nat) then
    #|      if is_closed_add lhs then
    #|        let ty := Constr.type lhs in
    #|        let rhs := Std.eval (Std.Red.cbv RedFlags.all) lhs in
    #|        Rewrite.Strategy.Success { rel := '(@eq $ty); rhs := rhs; prf := '(@eq_refl $ty $rhs) }
    #|      else Fail
    #|    else Fail.
    #|
    #|  (* Heavy computation if unfolded at any point during unification *)
    #|  Definition foo (n : nat) :=
    #|    Nat.pow 2 n.
    #|
    #|  Ltac2 reduce_fo_ind cl :=
    #|    rewrite_strat (fix_ (fun s => choice (tactic reduce_fo_ind_value) (subterm s))) cl.
    #|
    #|  Lemma heavy : foo (2000 + 2000) = foo 4000.
    #|  Proof.
    #|    reduce_fo_ind None.
    #|    reflexivity.
    #|  Qed.
    #|
    #|  Axiom add_comm : forall (x y : nat), x + y = y + x.
    #|
    #|  (* We use a flag to rewrite with a lemma only once *)
    #|  Ltac2 Type flag := { mutable used : bool }.
    #|  Import List.
    #|  Ltac2 message_of_list f l :=
    #|    List.fold_right (fun x acc => Message.concat (f x) acc) l Message.empty.
    #|
    #|  Ltac2 of_hyps h :=
    #|    message_of_list
    #|      (fun (na, _, ty) =>
    #|         Message.concat Message.space
    #|           (Message.concat (of_ident na) (Message.concat (of_string " : ") (of_constr ty)))) h.
    #|
    #|  Import Printf.
    #|
    #|  Ltac2 rw_lemma fl lhs :=
    #|    if fl.(used) then Fail else
    #|      (let h := Control.hyps () in
    #|       let concl := Control.goal () in
    #|       printf "lhs = %t, goal = %m |- %t" lhs (of_hyps h) concl;
    #|    match! lhs with
    #|    | Nat.add ?l ?r =>
    #|        fl.(used) := true;
    #|        Strategy.Success { rel := '(@eq nat); rhs := '(Nat.add $r $l); prf := '(add_comm $l $r) }
    #|    | _ => Fail
    #|    end).
    #|
    #|  Ltac2 use_lemma_once () :=
    #|    let flag := { used := false } in
    #|    fun _carrier lhs _rel => rw_lemma flag lhs.
    #|
    #|  (* This example goes under binders to apply a rewrite only once *)
    #|  Lemma with_env (b : bool) : forall (v : nat), (v + 2) = S (S v).
    #|  Proof.
    #|    rewrite_strat (topdown (tactic (use_lemma_once ()))) None.
    #|    match! goal with
    #|    | [ |- forall v, (2 + v) = (S (S v)) ] => id
    #|    end.
    #|    now reflexivity.
    #|  Qed.
    #|
    #|  Ltac2 failing () :=
    #|    fun _carrier lhs _rel => exact tt; Strategy.Identity.
    #|
    #|  (* This example goes under binders to apply a rewrite only once *)
    #|  Lemma failure_test (b : bool) : forall (v : nat), (v + 2) = S (S v).
    #|  Proof.
    #|    Fail rewrite_strat (topdown (tactic (failing ()))) None.
    #|  Abort.
    #|
    #|End StratLtac2Tactic.
  l2e2e_suite("rewrite_strat", src)
}

///|
/// test-suite/ltac2/scheme_lookup.v (verbatim)
test "ltac2 e2e: ltac2/scheme_lookup.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|Require Import Ltac2.Option.
    #|
    #|(** Test Scheme.lookup *)
    #|
    #|Ltac2 Eval
    #|  let nat := Option.get (Env.get [@Corelib; @Init; @Datatypes; @nat]) in
    #|  (* nat should have a rect_dep scheme (i.e., nat_rect) *)
    #|  match Scheme.lookup Scheme.rect_dep nat with
    #|  | Some _ => ()
    #|  | None => Control.throw Not_found
    #|  end.
    #|
    #|Ltac2 Eval
    #|  let nat := Option.get (Env.get [@Corelib; @Init; @Datatypes; @nat]) in
    #|  (* nat should have an ind_dep scheme (i.e., nat_ind) *)
    #|  match Scheme.lookup Scheme.ind_dep nat with
    #|  | Some _ => ()
    #|  | None => Control.throw Not_found
    #|  end.
    #|
    #|Scheme nat_scase := Elimination for nat Sort SProp.
    #|Scheme nat_scase_nodep := Case for nat Sort SProp.
    #|
    #|Ltac2 Eval
    #|  let nat := Option.get (Env.get [@Corelib; @Init; @Datatypes; @nat]) in
    #|  (* nat should have an scase_dep scheme after explicit declaration *)
    #|  match Scheme.lookup Scheme.scase_dep nat with
    #|  | Some _ => ()
    #|  | None => Control.throw Not_found
    #|  end.
    #|
    #|Ltac2 Eval
    #|  let nat := Option.get (Env.get [@Corelib; @Init; @Datatypes; @nat]) in
    #|  (* nat should have an scase_nodep scheme after explicit declaration *)
    #|  match Scheme.lookup Scheme.scase_nodep nat with
    #|  | Some _ => ()
    #|  | None => Control.throw Not_found
    #|  end.
  l2e2e_suite("scheme_lookup", src)
}

///|
/// test-suite/ltac2/scoped_notations.v (verbatim)
test "ltac2 e2e: ltac2/scoped_notations.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|
    #|Ltac2 Declare Scope sc1.
    #|Ltac2 Declare Scope sc2.
    #|
    #|Ltac2 Notation "foo" x(constr) % sc1 := x.
    #|Ltac2 Notation "foo" y(open_constr) % sc2 := y.
    #|
    #|Ltac2 Notation "foo'" % sc1 := 0.
    #|Ltac2 Notation "foo'" % sc2 := 1.
    #|
    #|Fail Ltac2 testbad () := foo tt.
    #|Fail Ltac2 testbad' () := foo'.
    #|(* scopes not open *)
    #|
    #|Ltac2 Open Scope sc1.
    #|Ltac2 test1 () := foo _.
    #|Ltac2 test1' := foo'.
    #|
    #|Ltac2 Open Scope sc2.
    #|Ltac2 test2 () := foo _.
    #|Ltac2 test2' := foo'.
    #|
    #|Fail Ltac2 Eval test1().
    #|(* _ interpreted as constr *)
    #|
    #|Ltac2 Eval Control.assert_true (Int.equal test1' 0).
    #|
    #|Ltac2 Eval test2().
    #|
    #|Ltac2 Eval Control.assert_true (Int.equal test2' 1).
    #|
    #|Ltac2 Notation "bar" := foo _.
    #|
    #|Ltac2 Abbreviation bar' := foo'.
    #|
    #|Ltac2 Close Scope sc2.
    #|
    #|Fail Ltac2 Eval test1().
    #|Ltac2 Eval test2().
    #|Ltac2 Eval bar.
    #|
    #|(* interp of foo' in bar' was decided at time of declaration of bar', when sc2 was open *)
    #|Ltac2 Eval Control.assert_true (Int.equal bar' 1).
    #|
    #|(* another scope closing test *)
    #|Ltac2 Close Scope sc1.
    #|Fail Ltac2 Eval foo tt.
    #|
    #|(* we can also close the default scope *)
    #|Ltac2 Close Scope core.
    #|Fail Ltac2 Eval intros _.
    #|Ltac2 Open Scope core.
    #|
    #|(* constr delimiters are also controlled by scopes *)
    #|Ltac2 Notation "myconstr" x(constr(type)) % sc1 := x.
    #|Ltac2 Notation "myconstr" x(constr(nat)) % sc2 := x.
    #|
    #|Ltac2 Open Scope sc1.
    #|
    #|Ltac2 Eval myconstr (nat * nat).
    #|Fail Ltac2 Eval myconstr (0 * 0).
    #|
    #|Ltac2 Open Scope sc2.
    #|
    #|Fail Ltac2 Eval myconstr (nat * nat).
    #|Ltac2 Eval myconstr (0 * 0).
    #|
    #|(* notations with identical parsing in different custom entries don't interfere *)
    #|Ltac2 Custom Entry custom.
    #|
    #|Ltac2 Notation "custest" x(tactic(0)) := (Int.equal x 1).
    #|
    #|Ltac2 Eval Control.assert_true (custest 1).
    #|
    #|Ltac2 Notation "custest" x(tactic(0)) : custom(0) := (Int.equal x 2).
    #|
    #|Ltac2 Eval Control.assert_true (custest 1).
  l2e2e_suite("scoped_notations", src)
}

///|
/// test-suite/ltac2/seq_notation.v (verbatim)
test "ltac2 e2e: ltac2/seq_notation.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|
    #|(* tests that the seq subterms are parsed in the right order, and
    #|   tupled in the right order. *)
    #|Ltac2 Notation "foo" x(seq(constr,ident,thunk(tactic(0)))) y(ident) := (x,y).
    #|
    #|Ltac2 bar () : (constr * ident * (unit -> unit)) * ident := foo 0 x intros z.
  l2e2e_suite("seq_notation", src)
}

///|
/// test-suite/ltac2/std_tactics.v (verbatim)
test "ltac2 e2e: ltac2/std_tactics.v" {
  let src =
    #|Require Import Corelib.Setoids.Setoid.
    #|Require Import Ltac2.Ltac2.
    #|
    #|Axiom f: nat -> nat.
    #|Definition g := f.
    #|
    #|Axiom Foo1: nat -> Prop.
    #|Axiom Foo2: nat -> Prop.
    #|Axiom Impl: forall n: nat, Foo1 (f n) -> Foo2 (f n).
    #|
    #|Create HintDb foo discriminated.
    #|#[export] Hint Constants Opaque : foo.
    #|#[export] Hint Resolve Impl : foo.
    #|
    #|Goal forall x, Foo1 (f x) -> Foo2 (g x).
    #|Proof.
    #|  auto with foo.
    #|  #[export] Hint Transparent g : foo.
    #|  auto with foo.
    #|Qed.
    #|
    #|Goal forall (x: nat), exists y, f x = g y.
    #|Proof.
    #|  intros.
    #|  eexists.
    #|  unify f g.
    #|  lazy_match! goal with
    #|  | [ |- ?a ?b = ?rhs ] => unify ($a $b) $rhs
    #|  end.
    #|Abort.
    #|
    #|Goal forall (x: nat), exists y, f x = g y.
    #|Proof.
    #|  intros.
    #|  eexists.
    #|  Unification.unify TransparentState.full 'f 'g.
    #|  lazy_match! goal with
    #|  | [ |- ?a ?b = ?rhs ] => Unification.unify_with_full_ts '($a $b) rhs
    #|  end.
    #|Abort.
    #|
    #|Goal True.
    #|Proof.
    #|  Fail Unification.unify TransparentState.empty '(1 + 1) '2.
    #|  Unification.unify TransparentState.full '(1 + 1) '2.
    #|  Unification.unify (TransparentState.current ()) '(1 + 1) '2.
    #|  Opaque Nat.add.
    #|  Fail Unification.unify (TransparentState.current ()) '(1 + 1) '2.
    #|  Succeed Unification.unify TransparentState.full '(1 + 1) '2.
    #|  exact I.
    #|Qed.
    #|
    #|
    #|(* Test that by clause of assert doesn't eat all semicolons:
    #|   https://github.com/rocq-prover/rocq/issues/17491 *)
    #|Goal forall (a: nat), a = a.
    #|Proof.
    #|  intros.
    #|  assert (a = a) by Std.reflexivity ();
    #|  assumption.
    #|Qed.
    #|
    #|(* Test that notations in by clause still work: *)
    #|Goal forall (a: nat), a = a.
    #|Proof.
    #|  intros.
    #|  assert (a = a) by exact eq_refl;
    #|  assumption.
    #|Qed.
    #|
    #|Goal forall x, (forall (y : unit), y = x) -> forall (x: unit), x = x.
    #|Proof.
    #|  intros x H y.
    #|  rewrite -> H at 1 2.
    #|  reflexivity.
    #|Qed.
    #|
    #|Goal forall x, (forall (y : unit), x = y) -> forall (x: unit), x = x.
    #|Proof.
    #|  intros x H y.
    #|  rewrite <- H at 1 2.
    #|  reflexivity.
    #|Qed.
    #|
    #|Goal forall x, (forall y : unit, y = x) -> forall y : unit, y = y.
    #|Proof.
    #|  intros x H y.
    #|  setoid_rewrite H at 1 2.
    #|  setoid_rewrite <- (H y) at 1 2.
    #|  setoid_rewrite H.
    #|  reflexivity.
    #|Qed.
    #|
    #|Axiom x : unit.
    #|Axiom H : forall y : unit, y = x.
    #|Goal forall y : unit, y = y.
    #|Proof.
    #|  assert (H2 : tt = x).
    #|  { setoid_rewrite H with (y := tt).
    #|    reflexivity. }
    #|  setoid_rewrite H with (y := tt) at 1 in H2.
    #|  intros y.
    #|  setoid_rewrite H with (y := y) at 1.
    #|  setoid_rewrite H with (y := y) at 1.
    #|  reflexivity.
    #|Qed.
    #|
    #|
    #|(* view intro patterns *)
    #|Axiom lem : forall x:nat, bool -> x = x.
    #|
    #|Axiom lem' : 3 = 3 -> False.
    #|
    #|Goal bool -> 2 = 2.
    #|Proof.
    #|  Fail intros a%lem.
    #|  eintros a%lem.
    #|  revert a.
    #|  intros b%lem'.
    #|  destruct b.
    #|Qed.
    #|
    #|(* assert interns and typechecks the type as a type
    #|   (bug #15094) *)
    #|
    #|Inductive my_type :=
    #|| my_el : my_type.
    #|
    #|Definition my_coercion (_ : my_type) := True.
    #|
    #|Coercion my_coercion : my_type >-> Sortclass.
    #|
    #|Goal False.
    #|Proof.
    #|  (* expected type is sortclass -> coercion inserted *)
    #|  assert my_el by exact I.
    #|
    #|  (* interned as with type scope locally open *)
    #|  assert (H' : nat * (0 * 0 = 0)) by (split; first [exact 0 | reflexivity]).
    #|Abort.
    #|
    #|Goal nat.
    #|Proof.
    #|  Std.apply true false [fun () => Control.plus (fun () => 'I) (fun _ => '0), Std.NoBindings] None.
    #|Qed.
    #|
    #|(* eassumption *)
    #|Goal forall (x : nat) y z, x = y -> y = z -> x = z.
    #|Proof.
    #|  intros **.
    #|  etransitivity; eassumption.
    #|Qed.
    #|
    #|(* cycle *)
    #|Goal nat * bool.
    #|Proof.
    #|  split.
    #|  all: cycle 1.
    #|  - exact true.
    #|  - exact 0.
    #|Qed.
    #|
    #|(* focus *)
    #|Goal bool * nat * nat.
    #|Proof.
    #|  repeat split.
    #|  all: Control.focus 2 3 (fun () => exact 0).
    #|  exact true.
    #|Qed.
    #|
    #|(* exfalso *)
    #|Goal False -> nat * nat.
    #|Proof.
    #|  intros oops.
    #|  split.
    #|  all: exfalso; assumption.
    #|Qed.
    #|
    #|Axioms a b c : nat.
    #|Axioms (ab : a = b) (bc : b = c).
    #|
    #|Create Rewrite HintDb arw.
    #|#[local] Hint Rewrite ab bc : arw.
    #|
    #|Ltac2 concl () : Std.clause :=
    #|  { Std.on_hyps := Some []; Std.on_concl := Std.AllOccurrences }.
    #|
    #|Goal a = c.
    #|Proof.
    #|  Std.autorewrite false None [@arw] (concl ()).
    #|  exact (eq_refl c).
    #|Qed.
    #|
    #|Goal a = c.
    #|Proof.
    #|  Std.autorewrite_backward false None [@arw] (concl ()).
    #|  exact (eq_refl a).
    #|Qed.
  l2e2e_suite("std_tactics", src)
}

///|
/// test-suite/ltac2/string_lib.v (verbatim)
test "ltac2 e2e: ltac2/string_lib.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|
    #|Ltac2 Type exn ::= [ Failure ].
    #|
    #|Ltac2 check (b : bool) :=
    #|  if b then () else Control.throw Failure.
    #|
    #|Ltac2 Eval
    #|  let s := "Hello, world!" in
    #|  let hello := String.sub s 0 5 in
    #|  check (String.equal hello "Hello").
    #|
    #|Fail Ltac2 Eval String.sub "" 2 2.
  l2e2e_suite("string_lib", src)
}

///|
/// test-suite/ltac2/stringmatch.v (verbatim)
test "ltac2 e2e: ltac2/stringmatch.v" {
  let src =
    #|(* test copied from ocaml's stringmatch.ml test as of ocaml b02c7ca08 *)
    #|Require Import Ltac2.Ltac2.
    #|
    #|Ltac2 assert_int a b := Control.assert_true (Int.equal a b).
    #|
    #|(* Empty string oddities *)
    #|
    #|Ltac2 rec tst01 s := match s with
    #|| "" => 0
    #|| _ => 1
    #|end.
    #|
    #|Ltac2 Eval
    #|  assert_int (tst01 "")  0 ;
    #|  assert_int (tst01  "\000\000\000\003") 1 ;
    #|  assert_int (tst01  "\000\000\000\000\000\000\000\007") 1 ;
    #|  ().
    #|
    #|(* A few when clauses *)
    #|
    #|(* TODO when clauses not yet implemented *)
    #|
    #|(* Ltac2 tst02 s := *)
    #|(*   let len := String.length s in *)
    #|(*   match s with *)
    #|(*   | "" when len < 0 => assert false *)
    #|(*   | "" => 1 *)
    #|(*   | _ when len = 0 => assert false *)
    #|(*   | "A" => 2 *)
    #|(*   | _ => 3 *)
    #|(*   end. *)
    #|
    #|(* let () = *)
    #|(*   assert (tst02 "" = 1) ; *)
    #|(*   assert (tst02 "A" = 2) ; *)
    #|(*   assert (tst02 "B" = 3) ; *)
    #|(*   assert (tst02 "\000\000\000\000\000\000\000\007" = 3) ; *)
    #|(*   assert (tst02 "\000\000\000\003" = 3) ; *)
    #|(*   () *)
    #|
    #|Module Kw.
    #|(* Keword reckognition *)
    #|
    #|(* XXX shouldn't string literals be syntactic values? *)
    #|
    #|Ltac2 s00 () := "get_const".
    #|Ltac2 t00 () := "set_congt".
    #|Ltac2 s01 () := "get_var".
    #|Ltac2 t01 () := "gat_ver".
    #|Ltac2 s02 () := "get_env".
    #|Ltac2 t02 () := "get_env".
    #|Ltac2 s03 () := "get_meth".
    #|Ltac2 t03 () := "met_geth".
    #|Ltac2 s04 () := "set_var".
    #|Ltac2 t04 () := "sev_tar".
    #|Ltac2 s05 () := "app_const".
    #|Ltac2 t05 () := "ppa_const".
    #|Ltac2 s06 () := "app_var".
    #|Ltac2 t06 () := "app_var".
    #|Ltac2 s07 () := "app_env".
    #|Ltac2 t07 () := "epp_anv".
    #|Ltac2 s08 () := "app_meth".
    #|Ltac2 t08 () := "atp_meph".
    #|Ltac2 s09 () := "app_const_const".
    #|Ltac2 t09 () := "app_const_const".
    #|Ltac2 s10 () := "app_const_var".
    #|Ltac2 t10 () := "atp_consp_var".
    #|Ltac2 s11 () := "app_const_env".
    #|Ltac2 t11 () := "app_constne_v".
    #|Ltac2 s12 () := "app_const_meth".
    #|Ltac2 t12 () := "spp_conat_meth".
    #|Ltac2 s13 () := "app_var_const".
    #|Ltac2 t13 () := "app_va_rconst".
    #|Ltac2 s14 () := "app_env_const".
    #|Ltac2 t14 () := "app_env_const".
    #|Ltac2 s15 () := "app_meth_const".
    #|Ltac2 t15 () := "app_teth_consm".
    #|Ltac2 s16 () := "meth_app_const".
    #|Ltac2 t16 () := "math_epp_const".
    #|Ltac2 s17 () := "meth_app_var".
    #|Ltac2 t17 () := "meth_app_var".
    #|Ltac2 s18 () := "meth_app_env".
    #|Ltac2 t18 () := "eeth_app_mnv".
    #|Ltac2 s19 () := "meth_app_meth".
    #|Ltac2 t19 () := "meth_apt_meph".
    #|Ltac2 s20 () := "send_const".
    #|Ltac2 t20 () := "tend_conss".
    #|Ltac2 s21 () := "send_var".
    #|Ltac2 t21 () := "serd_van".
    #|Ltac2 s22 () := "send_env".
    #|Ltac2 t22 () := "sen_denv".
    #|Ltac2 s23 () := "send_meth".
    #|Ltac2 t23 () := "tend_mesh".
    #|
    #|Ltac2 tst03 s := match s () with
    #|| "get_const" => 0
    #|| "get_var" => 1
    #|| "get_env" => 2
    #|| "get_meth" => 3
    #|| "set_var" => 4
    #|| "app_const" => 5
    #|| "app_var" => 6
    #|| "app_env" => 7
    #|| "app_meth" => 8
    #|| "app_const_const" => 9
    #|| "app_const_var" => 10
    #|| "app_const_env" => 11
    #|| "app_const_meth" => 12
    #|| "app_var_const" => 13
    #|| "app_env_const" => 14
    #|| "app_meth_const" => 15
    #|| "meth_app_const" => 16
    #|| "meth_app_var" => 17
    #|| "meth_app_env" => 18
    #|| "meth_app_meth" => 19
    #|| "send_const" => 20
    #|| "send_var" => 21
    #|| "send_env" => 22
    #|| "send_meth" => 23
    #|| _ => -1
    #|end.
    #|
    #|Ltac2 Eval
    #|  assert_int (tst03 s00) 0 ;
    #|  assert_int (tst03 t00) -1 ;
    #|  assert_int (tst03 s01) 1 ;
    #|  assert_int (tst03 t01) -1 ;
    #|  assert_int (tst03 s02) 2 ;
    #|  assert_int (tst03 t02) 2 ;
    #|  assert_int (tst03 s03) 3 ;
    #|  assert_int (tst03 t03) -1 ;
    #|  assert_int (tst03 s04) 4 ;
    #|  assert_int (tst03 t04) -1 ;
    #|  assert_int (tst03 s05) 5 ;
    #|  assert_int (tst03 t05) -1 ;
    #|  assert_int (tst03 s06) 6 ;
    #|  assert_int (tst03 t06) 6 ;
    #|  assert_int (tst03 s07) 7 ;
    #|  assert_int (tst03 t07) -1 ;
    #|  assert_int (tst03 s08) 8 ;
    #|  assert_int (tst03 t08) -1 ;
    #|  assert_int (tst03 s09) 9 ;
    #|  assert_int (tst03 t09) 9 ;
    #|  assert_int (tst03 s10) 10 ;
    #|  assert_int (tst03 t10) -1 ;
    #|  assert_int (tst03 s11) 11 ;
    #|  assert_int (tst03 t11) -1 ;
    #|  assert_int (tst03 s12) 12 ;
    #|  assert_int (tst03 t12) -1 ;
    #|  assert_int (tst03 s13) 13 ;
    #|  assert_int (tst03 t13) -1 ;
    #|  assert_int (tst03 s14) 14 ;
    #|  assert_int (tst03 t14) 14 ;
    #|  assert_int (tst03 s15) 15 ;
    #|  assert_int (tst03 t15) -1 ;
    #|  assert_int (tst03 s16) 16 ;
    #|  assert_int (tst03 t16) -1 ;
    #|  assert_int (tst03 s17) 17 ;
    #|  assert_int (tst03 t17) 17 ;
    #|  assert_int (tst03 s18) 18 ;
    #|  assert_int (tst03 t18) -1 ;
    #|  assert_int (tst03 s19) 19 ;
    #|  assert_int (tst03 t19) -1 ;
    #|  assert_int (tst03 s20) 20 ;
    #|  assert_int (tst03 t20) -1 ;
    #|  assert_int (tst03 s21) 21 ;
    #|  assert_int (tst03 t21) -1 ;
    #|  assert_int (tst03 s22) 22 ;
    #|  assert_int (tst03 t22) -1 ;
    #|  assert_int (tst03 s23) 23 ;
    #|  assert_int (tst03 t23) -1 ;
    #|  ()
    #|.
    #|End Kw.
    #|
    #|Module FirstCol.
    #|(* Activate the test first column first heuristics *)
    #|
    #|Ltac2 s00 () := "AAAAAAAA".
    #|Ltac2 s01 () := "AAAAAAAAAAAAAAAA".
    #|Ltac2 s02 () := "AAAAAAAAAAAAAAAAAAAAAAAA".
    #|Ltac2 s03 () := "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA".
    #|Ltac2 s04 () := "BBBBBBBB".
    #|Ltac2 s05 () := "BBBBBBBBBBBBBBBB".
    #|Ltac2 s06 () := "BBBBBBBBBBBBBBBBBBBBBBBB".
    #|Ltac2 s07 () := "BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB".
    #|Ltac2 s08 () := "CCCCCCCC".
    #|Ltac2 s09 () := "CCCCCCCCCCCCCCCC".
    #|Ltac2 s10 () := "CCCCCCCCCCCCCCCCCCCCCCCC".
    #|Ltac2 s11 () := "CCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCC".
    #|
    #|Ltac2 tst04 s := match s with
    #|| "AAAAAAAA" => 0
    #|| "AAAAAAAAAAAAAAAA" => 1
    #|| "AAAAAAAAAAAAAAAAAAAAAAAA" => 2
    #|| "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA" => 3
    #|| "BBBBBBBB" => 4
    #|| "BBBBBBBBBBBBBBBB" => 5
    #|| "BBBBBBBBBBBBBBBBBBBBBBBB" => 6
    #|| "BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB" => 7
    #|| "CCCCCCCC" => 8
    #|| "CCCCCCCCCCCCCCCC" => 9
    #|| "CCCCCCCCCCCCCCCCCCCCCCCC" => 10
    #|| "CCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCC" => 11
    #|| _ => -1
    #|end.
    #|
    #|Ltac2 tst04' s := tst04 (s ()).
    #|
    #|Ltac2 Eval
    #|  assert_int (tst04' s00) 0 ;
    #|  assert_int (tst04' s01) 1 ;
    #|  assert_int (tst04' s02) 2 ;
    #|  assert_int (tst04' s03) 3 ;
    #|  assert_int (tst04' s04) 4 ;
    #|  assert_int (tst04' s05) 5 ;
    #|  assert_int (tst04' s06) 6 ;
    #|  assert_int (tst04' s07) 7 ;
    #|  assert_int (tst04' s08) 8 ;
    #|  assert_int (tst04' s09) 9 ;
    #|  assert_int (tst04' s10) 10 ;
    #|  assert_int (tst04' s11) 11 ;
    #|  assert_int (tst04 "") -1 ;
    #|  assert_int (tst04 "DDD") -1 ;
    #|  assert_int (tst04 "DDDDDDD") -1 ;
    #|  assert_int (tst04 "AAADDDD") -1 ;
    #|  assert_int (tst04 "AAAAAAADDDDDDDD") -1 ;
    #|  assert_int (tst04 "AAAAAAADDDD") -1 ;
    #|  assert_int (tst04 "AAAAAAAAAAAAAAADDDD") -1 ;
    #|  ()
    #|.
    #|End FirstCol.
    #|
    #|Module FirstCol'.
    #|(* Similar *)
    #|
    #|Ltac2 s00 () := "AAA".
    #|Ltac2 s01 () := "AAAA".
    #|Ltac2 s02 () := "AAAAA".
    #|Ltac2 s03 () := "AAAAAA".
    #|Ltac2 s04 () := "AAAAAAA".
    #|Ltac2 s05 () := "AAAAAAAAAAAA".
    #|Ltac2 s06 () := "AAAAAAAAAAAAAAAA".
    #|Ltac2 s07 () := "AAAAAAAAAAAAAAAAAAAA".
    #|Ltac2 s08 () := "BBB".
    #|Ltac2 s09 () := "BBBB".
    #|Ltac2 s10 () := "BBBBB".
    #|Ltac2 s11 () := "BBBBBB".
    #|Ltac2 s12 () := "BBBBBBB".
    #|
    #|Ltac2 tst05 s := match s with
    #|| "AAA" => 0
    #|| "AAAA" => 1
    #|| "AAAAA" => 2
    #|| "AAAAAA" => 3
    #|| "AAAAAAA" => 4
    #|| "AAAAAAAAAAAA" => 5
    #|| "AAAAAAAAAAAAAAAA" => 6
    #|| "AAAAAAAAAAAAAAAAAAAA" => 7
    #|| "BBB" => 8
    #|| "BBBB" => 9
    #|| "BBBBB" => 10
    #|| "BBBBBB" => 11
    #|| "BBBBBBB" => 12
    #|| _ => -1
    #|end.
    #|
    #|Ltac2 tst05' s := tst05 (s ()).
    #|
    #|Ltac2 Eval
    #|  assert_int (tst05' s00) 0 ;
    #|  assert_int (tst05' s01) 1 ;
    #|  assert_int (tst05' s02) 2 ;
    #|  assert_int (tst05' s03) 3 ;
    #|  assert_int (tst05' s04) 4 ;
    #|  assert_int (tst05' s05) 5 ;
    #|  assert_int (tst05' s06) 6 ;
    #|  assert_int (tst05' s07) 7 ;
    #|  assert_int (tst05' s08) 8 ;
    #|  assert_int (tst05' s09) 9 ;
    #|  assert_int (tst05' s10) 10 ;
    #|  assert_int (tst05' s11) 11 ;
    #|  assert_int (tst05' s12) 12 ;
    #|  assert_int (tst05 "") -1 ;
    #|  assert_int (tst05 "AAD") -1 ;
    #|  assert_int (tst05 "AAAD") -1 ;
    #|  assert_int (tst05 "AAAAAAD") -1 ;
    #|  assert_int (tst05 "AAAAAAAD") -1 ;
    #|  assert_int (tst05 "BBD") -1 ;
    #|  assert_int (tst05 "BBBD") -1 ;
    #|  assert_int (tst05 "BBBBBBD") -1 ;
    #|  assert_int (tst05 "BBBBBBBD") -1 ;
    #|  ()
    #|.
    #|End FirstCol'.
    #|
    #|Module Big.
    #|(* Big test *)
    #|
    #|Ltac2 s00 () := "and".
    #|Ltac2 t00 () := "nad".
    #|Ltac2 s01 () := "as".
    #|Ltac2 t01 () := "sa".
    #|Ltac2 s02 () := "assert_int".
    #|Ltac2 t02 () := "asesrt".
    #|Ltac2 s03 () := "begin".
    #|Ltac2 t03 () := "negib".
    #|Ltac2 s04 () := "class".
    #|Ltac2 t04 () := "lcass".
    #|Ltac2 s05 () := "constraint".
    #|Ltac2 t05 () := "constiarnt".
    #|Ltac2 s06 () := "do".
    #|Ltac2 t06 () := "od".
    #|Ltac2 s07 () := "done".
    #|Ltac2 t07 () := "eond".
    #|Ltac2 s08 () := "downto".
    #|Ltac2 t08 () := "dowtno".
    #|Ltac2 s09 () := "else".
    #|Ltac2 t09 () := "lese".
    #|Ltac2 s10 () := "end".
    #|Ltac2 t10 () := "edn".
    #|Ltac2 s11 () := "exception".
    #|Ltac2 t11 () := "exception".
    #|Ltac2 s12 () := "external".
    #|Ltac2 t12 () := "external".
    #|Ltac2 s13 () := "false".
    #|Ltac2 t13 () := "fslae".
    #|Ltac2 s14 () := "for".
    #|Ltac2 t14 () := "ofr".
    #|Ltac2 s15 () := "fun".
    #|Ltac2 t15 () := "fnu".
    #|Ltac2 s16 () := "function".
    #|Ltac2 t16 () := "function".
    #|Ltac2 s17 () := "functor".
    #|Ltac2 t17 () := "ounctfr".
    #|Ltac2 s18 () := "if".
    #|Ltac2 t18 () := "fi".
    #|Ltac2 s19 () := "in".
    #|Ltac2 t19 () := "in".
    #|Ltac2 s20 () := "include".
    #|Ltac2 t20 () := "inculde".
    #|Ltac2 s21 () := "inherit".
    #|Ltac2 t21 () := "iehnrit".
    #|Ltac2 s22 () := "initializer".
    #|Ltac2 t22 () := "enitializir".
    #|Ltac2 s23 () := "lazy".
    #|Ltac2 t23 () := "zaly".
    #|Ltac2 s24 () := "let".
    #|Ltac2 t24 () := "elt".
    #|Ltac2 s25 () := "match".
    #|Ltac2 t25 () := "match".
    #|Ltac2 s26 () := "method".
    #|Ltac2 t26 () := "methdo".
    #|Ltac2 s27 () := "module".
    #|Ltac2 t27 () := "modelu".
    #|Ltac2 s28 () := "mutable".
    #|Ltac2 t28 () := "butamle".
    #|Ltac2 s29 () := "new".
    #|Ltac2 t29 () := "wen".
    #|Ltac2 s30 () := "object".
    #|Ltac2 t30 () := "objcet".
    #|Ltac2 s31 () := "of".
    #|Ltac2 t31 () := "of".
    #|Ltac2 s32 () := "open".
    #|Ltac2 t32 () := "epon".
    #|Ltac2 s33 () := "or".
    #|Ltac2 t33 () := "ro".
    #|Ltac2 s34 () := "private".
    #|Ltac2 t34 () := "privaet".
    #|Ltac2 s35 () := "rec".
    #|Ltac2 t35 () := "rec".
    #|Ltac2 s36 () := "sig".
    #|Ltac2 t36 () := "gis".
    #|Ltac2 s37 () := "struct".
    #|Ltac2 t37 () := "scrutt".
    #|Ltac2 s38 () := "then".
    #|Ltac2 t38 () := "hten".
    #|Ltac2 s39 () := "to".
    #|Ltac2 t39 () := "to".
    #|Ltac2 s40 () := "true".
    #|Ltac2 t40 () := "teur".
    #|Ltac2 s41 () := "try".
    #|Ltac2 t41 () := "try".
    #|Ltac2 s42 () := "type".
    #|Ltac2 t42 () := "pyte".
    #|Ltac2 s43 () := "val".
    #|Ltac2 t43 () := "val".
    #|Ltac2 s44 () := "virtual".
    #|Ltac2 t44 () := "vritual".
    #|Ltac2 s45 () := "when".
    #|Ltac2 t45 () := "whne".
    #|Ltac2 s46 () := "while".
    #|Ltac2 t46 () := "wlihe".
    #|Ltac2 s47 () := "with".
    #|Ltac2 t47 () := "iwth".
    #|Ltac2 s48 () := "mod".
    #|Ltac2 t48 () := "mod".
    #|Ltac2 s49 () := "land".
    #|Ltac2 t49 () := "alnd".
    #|Ltac2 s50 () := "lor".
    #|Ltac2 t50 () := "rol".
    #|Ltac2 s51 () := "lxor".
    #|Ltac2 t51 () := "lxor".
    #|Ltac2 s52 () := "lsl".
    #|Ltac2 t52 () := "lsl".
    #|Ltac2 s53 () := "lsr".
    #|Ltac2 t53 () := "lsr".
    #|Ltac2 s54 () := "asr".
    #|Ltac2 t54 () := "sar".
    #|Ltac2 s55 () := "A".
    #|Ltac2 t55 () := "A".
    #|Ltac2 s56 () := "AA".
    #|Ltac2 t56 () := "AA".
    #|Ltac2 s57 () := "AAA".
    #|Ltac2 t57 () := "AAA".
    #|Ltac2 s58 () := "AAAA".
    #|Ltac2 t58 () := "AAAA".
    #|Ltac2 s59 () := "AAAAA".
    #|Ltac2 t59 () := "AAAAA".
    #|Ltac2 s60 () := "AAAAAA".
    #|Ltac2 t60 () := "AAAAAA".
    #|Ltac2 s61 () := "AAAAAAA".
    #|Ltac2 t61 () := "AAAAAAA".
    #|Ltac2 s62 () := "AAAAAAAA".
    #|Ltac2 t62 () := "AAAAAAAA".
    #|Ltac2 s63 () := "AAAAAAAAA".
    #|Ltac2 t63 () := "AAAAAAAAA".
    #|Ltac2 s64 () := "AAAAAAAAAA".
    #|Ltac2 t64 () := "AAAAAAAAAA".
    #|Ltac2 s65 () := "AAAAAAAAAAA".
    #|Ltac2 t65 () := "AAAAAAAAAAA".
    #|Ltac2 s66 () := "AAAAAAAAAAAA".
    #|Ltac2 t66 () := "AAAAAAAAAAAA".
    #|Ltac2 s67 () := "AAAAAAAAAAAAA".
    #|Ltac2 t67 () := "AAAAAAAAAAAAA".
    #|Ltac2 s68 () := "AAAAAAAAAAAAAA".
    #|Ltac2 t68 () := "AAAAAAAAAAAAAA".
    #|Ltac2 s69 () := "AAAAAAAAAAAAAAA".
    #|Ltac2 t69 () := "AAAAAAAAAAAAAAA".
    #|Ltac2 s70 () := "AAAAAAAAAAAAAAAA".
    #|Ltac2 t70 () := "AAAAAAAAAAAAAAAA".
    #|Ltac2 s71 () := "AAAAAAAAAAAAAAAAA".
    #|Ltac2 t71 () := "AAAAAAAAAAAAAAAAA".
    #|Ltac2 s72 () := "AAAAAAAAAAAAAAAAAA".
    #|Ltac2 t72 () := "AAAAAAAAAAAAAAAAAA".
    #|Ltac2 s73 () := "AAAAAAAAAAAAAAAAAAA".
    #|Ltac2 t73 () := "AAAAAAAAAAAAAAAAAAA".
    #|Ltac2 s74 () := "AAAAAAAAAAAAAAAAAAAA".
    #|Ltac2 t74 () := "AAAAAAAAAAAAAAAAAAAA".
    #|Ltac2 s75 () := "AAAAAAAAAAAAAAAAAAAAA".
    #|Ltac2 t75 () := "AAAAAAAAAAAAAAAAAAAAA".
    #|Ltac2 s76 () := "AAAAAAAAAAAAAAAAAAAAAA".
    #|Ltac2 t76 () := "AAAAAAAAAAAAAAAAAAAAAA".
    #|Ltac2 s77 () := "AAAAAAAAAAAAAAAAAAAAAAA".
    #|Ltac2 t77 () := "AAAAAAAAAAAAAAAAAAAAAAA".
    #|Ltac2 s78 () := "AAAAAAAAAAAAAAAAAAAAAAAA".
    #|Ltac2 t78 () := "AAAAAAAAAAAAAAAAAAAAAAAA".
    #|Ltac2 s79 () := "AAAAAAAAAAAAAAAAAAAAAAAAA".
    #|Ltac2 t79 () := "AAAAAAAAAAAAAAAAAAAAAAAAA".
    #|Ltac2 s80 () := "AAAAAAAAAAAAAAAAAAAAAAAAAA".
    #|Ltac2 t80 () := "AAAAAAAAAAAAAAAAAAAAAAAAAA".
    #|Ltac2 s81 () := "AAAAAAAAAAAAAAAAAAAAAAAAAAA".
    #|Ltac2 t81 () := "AAAAAAAAAAAAAAAAAAAAAAAAAAA".
    #|Ltac2 s82 () := "AAAAAAAAAAAAAAAAAAAAAAAAAAAA".
    #|Ltac2 t82 () := "AAAAAAAAAAAAAAAAAAAAAAAAAAAA".
    #|Ltac2 s83 () := "AAAAAAAAAAAAAAAAAAAAAAAAAAAAA".
    #|Ltac2 t83 () := "AAAAAAAAAAAAAAAAAAAAAAAAAAAAA".
    #|Ltac2 s84 () := "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAA".
    #|Ltac2 t84 () := "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAA".
    #|Ltac2 s85 () := "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA".
    #|Ltac2 t85 () := "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA".
    #|Ltac2 s86 () := "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA".
    #|Ltac2 t86 () := "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA".
    #|Ltac2 s87 () := "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA".
    #|Ltac2 t87 () := "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA".
    #|Ltac2 s88 () := "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA".
    #|Ltac2 t88 () := "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA".
    #|Ltac2 s89 () := "BBBBBBBBBBBBBBB".
    #|Ltac2 t89 () := "BBBBBBBBBBBBBBB".
    #|Ltac2 s90 () := "BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB".
    #|Ltac2 t90 () := "BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB".
    #|Ltac2 s91 () := "BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB".
    #|Ltac2 t91 () := "BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB".
    #|
    #|Ltac2 tst06 s := match s with
    #|| "and" => 0
    #|| "as" => 1
    #|| "assert_int" => 2
    #|| "begin" => 3
    #|| "class" => 4
    #|| "constraint" => 5
    #|| "do" => 6
    #|| "done" => 7
    #|| "downto" => 8
    #|| "else" => 9
    #|| "end" => 10
    #|| "exception" => 11
    #|| "external" => 12
    #|| "false" => 13
    #|| "for" => 14
    #|| "fun" => 15
    #|| "function" => 16
    #|| "functor" => 17
    #|| "if" => 18
    #|| "in" => 19
    #|| "include" => 20
    #|| "inherit" => 21
    #|| "initializer" => 22
    #|| "lazy" => 23
    #|| "let" => 24
    #|| "match" => 25
    #|| "method" => 26
    #|| "module" => 27
    #|| "mutable" => 28
    #|| "new" => 29
    #|| "object" => 30
    #|| "of" => 31
    #|| "open" => 32
    #|| "or" => 33
    #|| "private" => 34
    #|| "rec" => 35
    #|| "sig" => 36
    #|| "struct" => 37
    #|| "then" => 38
    #|| "to" => 39
    #|| "true" => 40
    #|| "try" => 41
    #|| "type" => 42
    #|| "val" => 43
    #|| "virtual" => 44
    #|| "when" => 45
    #|| "while" => 46
    #|| "with" => 47
    #|| "mod" => 48
    #|| "land" => 49
    #|| "lor" => 50
    #|| "lxor" => 51
    #|| "lsl" => 52
    #|| "lsr" => 53
    #|| "asr" => 54
    #|| "A" => 55
    #|| "AA" => 56
    #|| "AAA" => 57
    #|| "AAAA" => 58
    #|| "AAAAA" => 59
    #|| "AAAAAA" => 60
    #|| "AAAAAAA" => 61
    #|| "AAAAAAAA" => 62
    #|| "AAAAAAAAA" => 63
    #|| "AAAAAAAAAA" => 64
    #|| "AAAAAAAAAAA" => 65
    #|| "AAAAAAAAAAAA" => 66
    #|| "AAAAAAAAAAAAA" => 67
    #|| "AAAAAAAAAAAAAA" => 68
    #|| "AAAAAAAAAAAAAAA" => 69
    #|| "AAAAAAAAAAAAAAAA" => 70
    #|| "AAAAAAAAAAAAAAAAA" => 71
    #|| "AAAAAAAAAAAAAAAAAA" => 72
    #|| "AAAAAAAAAAAAAAAAAAA" => 73
    #|| "AAAAAAAAAAAAAAAAAAAA" => 74
    #|| "AAAAAAAAAAAAAAAAAAAAA" => 75
    #|| "AAAAAAAAAAAAAAAAAAAAAA" => 76
    #|| "AAAAAAAAAAAAAAAAAAAAAAA" => 77
    #|| "AAAAAAAAAAAAAAAAAAAAAAAA" => 78
    #|| "AAAAAAAAAAAAAAAAAAAAAAAAA" => 79
    #|| "AAAAAAAAAAAAAAAAAAAAAAAAAA" => 80
    #|| "AAAAAAAAAAAAAAAAAAAAAAAAAAA" => 81
    #|| "AAAAAAAAAAAAAAAAAAAAAAAAAAAA" => 82
    #|| "AAAAAAAAAAAAAAAAAAAAAAAAAAAAA" => 83
    #|| "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAA" => 84
    #|| "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA" => 85
    #|| "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA" => 86
    #|| "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA" => 87
    #|| "AAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA" => 88
    #|| "BBBBBBBBBBBBBBB" => 89
    #|| "BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB" => 90
    #|| "BBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBBB" => 91
    #|| _ => -1
    #|end.
    #|
    #|Ltac2 tst06' s := tst06 (s ()).
    #|
    #|Ltac2 Eval
    #|  assert_int (tst06' s00) 0 ;
    #|  assert_int (tst06' t00) -1 ;
    #|  assert_int (tst06' s01) 1 ;
    #|  assert_int (tst06' t01) -1 ;
    #|  assert_int (tst06' s02) 2 ;
    #|  assert_int (tst06' t02) -1 ;
    #|  assert_int (tst06' s03) 3 ;
    #|  assert_int (tst06' t03) -1 ;
    #|  assert_int (tst06' s04) 4 ;
    #|  assert_int (tst06' t04) -1 ;
    #|  assert_int (tst06' s05) 5 ;
    #|  assert_int (tst06' t05) -1 ;
    #|  assert_int (tst06' s06) 6 ;
    #|  assert_int (tst06' t06) -1 ;
    #|  assert_int (tst06' s07) 7 ;
    #|  assert_int (tst06' t07) -1 ;
    #|  assert_int (tst06' s08) 8 ;
    #|  assert_int (tst06' t08) -1 ;
    #|  assert_int (tst06' s09) 9 ;
    #|  assert_int (tst06' t09) -1 ;
    #|  assert_int (tst06' s10) 10 ;
    #|  assert_int (tst06' t10) -1 ;
    #|  assert_int (tst06' s11) 11 ;
    #|  assert_int (tst06' t11) 11 ;
    #|  assert_int (tst06' s12) 12 ;
    #|  assert_int (tst06' t12) 12 ;
    #|  assert_int (tst06' s13) 13 ;
    #|  assert_int (tst06' t13) -1 ;
    #|  assert_int (tst06' s14) 14 ;
    #|  assert_int (tst06' t14) -1 ;
    #|  assert_int (tst06' s15) 15 ;
    #|  assert_int (tst06' t15) -1 ;
    #|  assert_int (tst06' s16) 16 ;
    #|  assert_int (tst06' t16) 16 ;
    #|  assert_int (tst06' s17) 17 ;
    #|  assert_int (tst06' t17) -1 ;
    #|  assert_int (tst06' s18) 18 ;
    #|  assert_int (tst06' t18) -1 ;
    #|  assert_int (tst06' s19) 19 ;
    #|  assert_int (tst06' t19) 19 ;
    #|  assert_int (tst06' s20) 20 ;
    #|  assert_int (tst06' t20) -1 ;
    #|  assert_int (tst06' s21) 21 ;
    #|  assert_int (tst06' t21) -1 ;
    #|  assert_int (tst06' s22) 22 ;
    #|  assert_int (tst06' t22) -1 ;
    #|  assert_int (tst06' s23) 23 ;
    #|  assert_int (tst06' t23) -1 ;
    #|  assert_int (tst06' s24) 24 ;
    #|  assert_int (tst06' t24) -1 ;
    #|  assert_int (tst06' s25) 25 ;
    #|  assert_int (tst06' t25) 25 ;
    #|  assert_int (tst06' s26) 26 ;
    #|  assert_int (tst06' t26) -1 ;
    #|  assert_int (tst06' s27) 27 ;
    #|  assert_int (tst06' t27) -1 ;
    #|  assert_int (tst06' s28) 28 ;
    #|  assert_int (tst06' t28) -1 ;
    #|  assert_int (tst06' s29) 29 ;
    #|  assert_int (tst06' t29) -1 ;
    #|  assert_int (tst06' s30) 30 ;
    #|  assert_int (tst06' t30) -1 ;
    #|  assert_int (tst06' s31) 31 ;
    #|  assert_int (tst06' t31) 31 ;
    #|  assert_int (tst06' s32) 32 ;
    #|  assert_int (tst06' t32) -1 ;
    #|  assert_int (tst06' s33) 33 ;
    #|  assert_int (tst06' t33) -1 ;
    #|  assert_int (tst06' s34) 34 ;
    #|  assert_int (tst06' t34) -1 ;
    #|  assert_int (tst06' s35) 35 ;
    #|  assert_int (tst06' t35) 35 ;
    #|  assert_int (tst06' s36) 36 ;
    #|  assert_int (tst06' t36) -1 ;
    #|  assert_int (tst06' s37) 37 ;
    #|  assert_int (tst06' t37) -1 ;
    #|  assert_int (tst06' s38) 38 ;
    #|  assert_int (tst06' t38) -1 ;
    #|  assert_int (tst06' s39) 39 ;
    #|  assert_int (tst06' t39) 39 ;
    #|  assert_int (tst06' s40) 40 ;
    #|  assert_int (tst06' t40) -1 ;
    #|  assert_int (tst06' s41) 41 ;
    #|  assert_int (tst06' t41) 41 ;
    #|  assert_int (tst06' s42) 42 ;
    #|  assert_int (tst06' t42) -1 ;
    #|  assert_int (tst06' s43) 43 ;
    #|  assert_int (tst06' t43) 43 ;
    #|  assert_int (tst06' s44) 44 ;
    #|  assert_int (tst06' t44) -1 ;
    #|  assert_int (tst06' s45) 45 ;
    #|  assert_int (tst06' t45) -1 ;
    #|  assert_int (tst06' s46) 46 ;
    #|  assert_int (tst06' t46) -1 ;
    #|  assert_int (tst06' s47) 47 ;
    #|  assert_int (tst06' t47) -1 ;
    #|  assert_int (tst06' s48) 48 ;
    #|  assert_int (tst06' t48) 48 ;
    #|  assert_int (tst06' s49) 49 ;
    #|  assert_int (tst06' t49) -1 ;
    #|  assert_int (tst06' s50) 50 ;
    #|  assert_int (tst06' t50) -1 ;
    #|  assert_int (tst06' s51) 51 ;
    #|  assert_int (tst06' t51) 51 ;
    #|  assert_int (tst06' s52) 52 ;
    #|  assert_int (tst06' t52) 52 ;
    #|  assert_int (tst06' s53) 53 ;
    #|  assert_int (tst06' t53) 53 ;
    #|  assert_int (tst06' s54) 54 ;
    #|  assert_int (tst06' t54) -1 ;
    #|  assert_int (tst06' s55) 55 ;
    #|  assert_int (tst06' t55) 55 ;
    #|  assert_int (tst06' s56) 56 ;
    #|  assert_int (tst06' t56) 56 ;
    #|  assert_int (tst06' s57) 57 ;
    #|  assert_int (tst06' t57) 57 ;
    #|  assert_int (tst06' s58) 58 ;
    #|  assert_int (tst06' t58) 58 ;
    #|  assert_int (tst06' s59) 59 ;
    #|  assert_int (tst06' t59) 59 ;
    #|  assert_int (tst06' s60) 60 ;
    #|  assert_int (tst06' t60) 60 ;
    #|  assert_int (tst06' s61) 61 ;
    #|  assert_int (tst06' t61) 61 ;
    #|  assert_int (tst06' s62) 62 ;
    #|  assert_int (tst06' t62) 62 ;
    #|  assert_int (tst06' s63) 63 ;
    #|  assert_int (tst06' t63) 63 ;
    #|  assert_int (tst06' s64) 64 ;
    #|  assert_int (tst06' t64) 64 ;
    #|  assert_int (tst06' s65) 65 ;
    #|  assert_int (tst06' t65) 65 ;
    #|  assert_int (tst06' s66) 66 ;
    #|  assert_int (tst06' t66) 66 ;
    #|  assert_int (tst06' s67) 67 ;
    #|  assert_int (tst06' t67) 67 ;
    #|  assert_int (tst06' s68) 68 ;
    #|  assert_int (tst06' t68) 68 ;
    #|  assert_int (tst06' s69) 69 ;
    #|  assert_int (tst06' t69) 69 ;
    #|  assert_int (tst06' s70) 70 ;
    #|  assert_int (tst06' t70) 70 ;
    #|  assert_int (tst06' s71) 71 ;
    #|  assert_int (tst06' t71) 71 ;
    #|  assert_int (tst06' s72) 72 ;
    #|  assert_int (tst06' t72) 72 ;
    #|  assert_int (tst06' s73) 73 ;
    #|  assert_int (tst06' t73) 73 ;
    #|  assert_int (tst06' s74) 74 ;
    #|  assert_int (tst06' t74) 74 ;
    #|  assert_int (tst06' s75) 75 ;
    #|  assert_int (tst06' t75) 75 ;
    #|  assert_int (tst06' s76) 76 ;
    #|  assert_int (tst06' t76) 76 ;
    #|  assert_int (tst06' s77) 77 ;
    #|  assert_int (tst06' t77) 77 ;
    #|  assert_int (tst06' s78) 78 ;
    #|  assert_int (tst06' t78) 78 ;
    #|  assert_int (tst06' s79) 79 ;
    #|  assert_int (tst06' t79) 79 ;
    #|  assert_int (tst06' s80) 80 ;
    #|  assert_int (tst06' t80) 80 ;
    #|  assert_int (tst06' s81) 81 ;
    #|  assert_int (tst06' t81) 81 ;
    #|  assert_int (tst06' s82) 82 ;
    #|  assert_int (tst06' t82) 82 ;
    #|  assert_int (tst06' s83) 83 ;
    #|  assert_int (tst06' t83) 83 ;
    #|  assert_int (tst06' s84) 84 ;
    #|  assert_int (tst06' t84) 84 ;
    #|  assert_int (tst06' s85) 85 ;
    #|  assert_int (tst06' t85) 85 ;
    #|  assert_int (tst06' s86) 86 ;
    #|  assert_int (tst06' t86) 86 ;
    #|  assert_int (tst06' s87) 87 ;
    #|  assert_int (tst06' t87) 87 ;
    #|  assert_int (tst06' s88) 88 ;
    #|  assert_int (tst06' t88) 88 ;
    #|  assert_int (tst06' s89) 89 ;
    #|  assert_int (tst06' t89) 89 ;
    #|  assert_int (tst06' s90) 90 ;
    #|  assert_int (tst06' t90) 90 ;
    #|  assert_int (tst06' s91) 91 ;
    #|  assert_int (tst06' t91) 91 ;
    #|  assert_int (tst06 "") -1 ;
    #|  ()
    #|.
    #|End Big.
  l2e2e_suite("stringmatch", src)
}

///|
/// test-suite/ltac2/syntax.v (verbatim)
test "ltac2 e2e: ltac2/syntax.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|
    #|Ltac2 Type ('a, 'b, 'c) t.
    #|Ltac2 Type ('a) u.
    #|Ltac2 Type 'a v.
    #|
    #|Ltac2 foo
    #|  (f : ('a, 'b, 'c) t -> ('a -> 'a, 'b -> 'c, 'c * 'c) t)
    #|  (x : ('a, 'b, 'c) t) :=
    #|  f x.
    #|
    #|Ltac2 bar (x : 'a u) (y : ('b) v) := x.
  l2e2e_suite("syntax", src)
}

///|
/// test-suite/ltac2/syntax_cast.v (verbatim)
test "ltac2 e2e: ltac2/syntax_cast.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|
    #|Ltac2 foo0 x y : unit := ().
    #|Ltac2 foo1 : unit := ().
    #|Fail Ltac2 foo2 : unit -> unit := ().
    #|Ltac2 foo3 : unit -> unit := fun (_ : unit) => ().
    #|
    #|Ltac2 bar0 := fun x y : unit => ().
    #|Fail Ltac2 bar1 := fun x : unit => 0.
    #|Ltac2 bar2 := fun x : unit list => [].
    #|
    #|Ltac2 qux0 := let x : unit := () in ().
    #|Ltac2 qux1 () := let x y z : unit := () in x 0 "".
    #|Fail Ltac2 qux2 := let x : unit -> unit := () in ().
  l2e2e_suite("syntax_cast", src)
}

///|
/// test-suite/ltac2/tacticals.v (verbatim)
test "ltac2 e2e: ltac2/tacticals.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|
    #|Import Ltac2.Notations.
    #|
    #|Goal True.
    #|Proof.
    #|Fail fail.
    #|Fail solve [ () ].
    #|try fail.
    #|repeat fail.
    #|repeat ().
    #|solve [ constructor ].
    #|Qed.
    #|
    #|Goal True.
    #|Proof.
    #|first [
    #|  Message.print (Message.of_string "Yay"); fail
    #|| constructor
    #|| Message.print (Message.of_string "I won't be printed")
    #|].
    #|Qed.
    #|
    #|Goal True /\ True.
    #|Proof.
    #|Fail split > [ split | |].
    #|split > [split | split].
    #|Qed.
    #|
    #|Goal True /\ (True -> True) /\ True.
    #|Proof.
    #|split > [ | split] > [split | .. | split].
    #|intros H; refine &H.
    #|Qed.
  l2e2e_suite("tacticals", src)
}

///|
/// test-suite/ltac2/term_notations.v (verbatim)
test "ltac2 e2e: ltac2/term_notations.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|
    #|(* Preterms are not terms *)
    #|Fail Notation "[ x ]" := $x.
    #|
    #|Section Foo.
    #|
    #|Notation "[ x ]" := ltac2:(Control.refine (fun _ => Constr.pretype x)).
    #|
    #|Goal [ True ].
    #|Proof.
    #|constructor.
    #|Qed.
    #|
    #|End Foo.
    #|
    #|Section Bar.
    #|
    #|(* Have fun with context capture *)
    #|Notation "[ x ]" := ltac2:(
    #|  let c () := Constr.pretype x in
    #|  refine constr:(forall n : nat, n = ltac2:(Notations.exact0 true c))
    #|).
    #|
    #|Goal forall n : nat, [ n ].
    #|Proof.
    #|reflexivity.
    #|Qed.
    #|
    #|(* This fails currently, which is arguably a bug *)
    #|Fail Goal [ n ].
    #|
    #|End Bar.
  l2e2e_suite("term_notations", src)
}

///|
/// test-suite/ltac2/typing.v (verbatim)
test "ltac2 e2e: ltac2/typing.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|
    #|(** Ltac2 is typed à la ML. *)
    #|
    #|Ltac2 test0 n := Int.add n 1.
    #|
    #|Print Ltac2 test0.
    #|
    #|Ltac2 test1 () := test0 0.
    #|
    #|Print Ltac2 test1.
    #|
    #|Fail Ltac2 test2 () := test0 true.
    #|
    #|Fail Ltac2 test2 () := test0 0 0.
    #|
    #|Ltac2 test3 f x := x, (f x, x).
    #|
    #|Print Ltac2 test3.
    #|
    #|(** Polymorphism *)
    #|
    #|Ltac2 rec list_length l :=
    #|match l with
    #|| [] => 0
    #|| x :: l => Int.add 1 (list_length l)
    #|end.
    #|
    #|Print Ltac2 list_length.
    #|
    #|(** Pattern-matching *)
    #|
    #|Ltac2 ifb b f g := match b with
    #|| true => f ()
    #|| false => g ()
    #|end.
    #|
    #|Print Ltac2 ifb.
    #|
    #|Ltac2 if_not_found e f g := match e with
    #|| Not_found => f ()
    #|| _ => g ()
    #|end.
    #|
    #|Fail Ltac2 ifb' b f g := match b with
    #|| true => f ()
    #|end.
    #|
    #|Fail Ltac2 if_not_found' e f g := match e with
    #|| Not_found => f ()
    #|end.
    #|
    #|(** Reimplementing 'do'. Return value of the function useless. *)
    #|
    #|Ltac2 rec do n tac := match Int.equal n 0 with
    #|| true => ()
    #|| false => tac (); do (Int.sub n 1) tac
    #|end.
    #|
    #|Print Ltac2 do.
    #|
    #|(** Non-function pure values are OK. *)
    #|
    #|Ltac2 tuple0 := ([1; 2], true, (fun () => "yay")).
    #|
    #|Print Ltac2 tuple0.
    #|
    #|(** Impure values are not. *)
    #|
    #|Fail Ltac2 not_a_value := { contents := 0 }.
    #|Fail Ltac2 not_a_value := "nope".
    #|Fail Ltac2 not_a_value := list_length [].
    #|
    #|(** Check type ascription on letrec *)
    #|
    #|Ltac2 rec loop : 'a -> 'b := fun x => loop x.
    #|Fail Ltac2 rec loop2 : bool -> bool := fun x => if x then loop2 false else 0.
    #|
    #|Fail Ltac2 rec not_a_fun := ().
  l2e2e_suite("typing", src)
}

///|
/// test-suite/ltac2/uint63.v (verbatim)
test "ltac2 e2e: ltac2/uint63.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|Require Import Ltac2.Uint63.
    #|
    #|Ltac2 Eval Control.assert_true (equal (of_int 0) (of_int 0)).
    #|
    #|Ltac2 Eval Control.assert_false (equal (of_int 0) (of_int 1)).
    #|
    #|Ltac2 Eval Control.assert_true (Int.equal (compare (of_int 0) (of_int 42)) -1).
    #|Ltac2 Eval Control.assert_true (Int.equal (compare (of_int 41) (of_int 41)) 0).
    #|Ltac2 Eval Control.assert_true (Int.equal (compare (of_int 67) (of_int 43)) 1).
    #|
    #|Ltac2 Eval Control.assert_true (String.equal (Message.to_string (print (of_int 567))) "567").
  l2e2e_suite("uint63", src)
}

///|
/// test-suite/ltac2/with_strategy.v (verbatim)
test "ltac2 e2e: ltac2/with_strategy.v" {
  let src =
    #|Require Import Ltac2.Ltac2.
    #|
    #|Definition myid {A} (x : A) := x.
    #|
    #|Ltac2 myid_ref () :=
    #|  match Env.expand [@myid] with
    #|  | r :: _ => r
    #|  | [] => Control.throw (Invalid_argument (Some (Message.of_string "myid not found")))
    #|  end.
    #|
    #|Ltac2 unfold_myid () :=
    #|  Std.unfold [(myid_ref (), Std.AllOccurrences)]
    #|    {Std.on_hyps := None; Std.on_concl := Std.AllOccurrences}.
    #|
    #|(* Test with_strategy Expand allows unfolding an opaque constant *)
    #|Opaque myid.
    #|Goal myid 0 = 0.
    #|  TransparentState.with_strategy TransparentState.Expand [myid_ref ()]
    #|    (fun () => unfold_myid ()).
    #|  reflexivity.
    #|Qed.
    #|
    #|(* Test that strategy is restored after the tactic *)
    #|Goal myid 0 = 0.
    #|  TransparentState.with_strategy TransparentState.Expand [myid_ref ()]
    #|    (fun () => ()).
    #|  (* unfold should fail since myid is opaque again *)
    #|  Fail unfold myid.
    #|  reflexivity.
    #|Qed.
    #|
    #|(* Test with Level 0 = transparent *)
    #|Goal myid 0 = 0.
    #|  TransparentState.with_strategy (TransparentState.Level 0) [myid_ref ()]
    #|    (fun () => unfold_myid ()).
    #|  reflexivity.
    #|Qed.
    #|
    #|(* Test Opaque: making a transparent constant temporarily opaque *)
    #|Transparent myid.
    #|Goal myid 0 = 0.
    #|  TransparentState.with_strategy TransparentState.Opaque [myid_ref ()]
    #|    (fun () => ()).
    #|  (* myid should be transparent again after with_strategy *)
    #|  unfold_myid ().
    #|  reflexivity.
    #|Qed.
    #|
    #|(* test that returning non unit works *)
    #|Ltac2 Eval TransparentState.with_strategy TransparentState.Expand [] (fun () => Some 1).
  l2e2e_suite("with_strategy", src)
}
