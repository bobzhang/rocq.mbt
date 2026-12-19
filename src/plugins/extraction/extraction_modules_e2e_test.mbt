// Extraction of modules built by [Include], aliases and functor
// applications (see modules_e2e_test.mbt of the Ltac plugin): files of
// upstream's test-suite, run with the harness of extraction_e2e_test.mbt.
// These used to raise anomalies (the constants of an [Include] or of an
// alias were missing from the environment).

///|
/// test-suite/success/extraction_dep.v ([0] .. [4] are [O] .. [S (S (S (S O)))]): a test of success (no expected output
/// upstream); the output is the port's, and keeps exactly the fields the
/// comments of the file list.
test "extraction e2e: success/extraction_dep.v" {
  xe2e_with("extraction_dep", t => {
    let src =
      #|
      #|(** Examples of code elimination inside modules during extraction *)
      #|
      #|Require Corelib.extraction.Extraction.
      #|
      #|(** NB: we should someday check the produced code instead of
      #|    extracting and just compiling. *)
      #|
      #|(** 1) Without signature ... *)
      #|
      #|Module A.
      #| Definition u := O.
      #| Definition v := S O.
      #| Module B.
      #|  Definition w := S (S O).
      #|  Definition x := S (S (S O)).
      #| End B.
      #|End A.
      #|
      #|Definition testA := A.u + A.B.x.
      #|
      #|Recursive Extraction testA. (* without: v w *)
      #|Extraction TestCompile testA.
      #|
      #|(** 1b) Same with an Include *)
      #|
      #|Module Abis.
      #| Include A.
      #| Definition y := S (S (S (S O))).
      #|End Abis.
      #|
      #|Definition testAbis := Abis.u + Abis.y.
      #|
      #|Recursive Extraction testAbis. (* without: A B v w x *)
      #|Extraction TestCompile testAbis.
      #|
      #|(** 2) With signature, we only keep elements mentioned in signature. *)
      #|
      #|Module Type SIG.
      #| Parameter u : nat.
      #| Parameter v : nat.
      #|End SIG.
      #|
      #|Module Ater : SIG.
      #| Include A.
      #|End Ater.
      #|
      #|Definition testAter := Ater.u.
      #|
      #|Recursive Extraction testAter. (* with only: u v *)
      #|Extraction TestCompile testAter.
    inspect(
      t.run(src),
      content=(
        #|
        #|type nat =
        #|| O
        #|| S of nat
        #|
        #|(** val add : nat -> nat -> nat **)
        #|
        #|let rec add n m =
        #|  match n with
        #|  | O -> m
        #|  | S p -> S (add p m)
        #|
        #|module A =
        #| struct
        #|  (** val u : nat **)
        #|
        #|  let u =
        #|    O
        #|
        #|  module B =
        #|   struct
        #|    (** val x : nat **)
        #|
        #|    let x =
        #|      S (S (S O))
        #|   end
        #| end
        #|
        #|(** val testA : nat **)
        #|
        #|let testA =
        #|  add A.u A.B.x
        #|
        #|Warning: The code was extracted but not compiled: running ocamlfind is not
        #|supported. [extraction-test-compile-skipped,extraction,default]
        #|
        #|type nat =
        #|| O
        #|| S of nat
        #|
        #|(** val add : nat -> nat -> nat **)
        #|
        #|let rec add n m =
        #|  match n with
        #|  | O -> m
        #|  | S p -> S (add p m)
        #|
        #|module Abis =
        #| struct
        #|  (** val u : nat **)
        #|
        #|  let u =
        #|    O
        #|
        #|  (** val y : nat **)
        #|
        #|  let y =
        #|    S (S (S (S O)))
        #| end
        #|
        #|(** val testAbis : nat **)
        #|
        #|let testAbis =
        #|  add Abis.u Abis.y
        #|
        #|Warning: The code was extracted but not compiled: running ocamlfind is not
        #|supported. [extraction-test-compile-skipped,extraction,default]
        #|
        #|type nat =
        #|| O
        #|| S of nat
        #|
        #|module type SIG =
        #| sig
        #|  val u : nat
        #|
        #|  val v : nat
        #| end
        #|
        #|module Ater =
        #| struct
        #|  (** val u : nat **)
        #|
        #|  let u =
        #|    O
        #|
        #|  (** val v : nat **)
        #|
        #|  let v =
        #|    S O
        #| end
        #|
        #|(** val testAter : nat **)
        #|
        #|let testAter =
        #|  Ater.u
        #|
        #|Warning: The code was extracted but not compiled: running ocamlfind is not
        #|supported. [extraction-test-compile-skipped,extraction,default]
        #|
      ),
    )
  })
}

///|
/// test-suite/bugs/bug_20989.v ([0] is [O]): a test of success (no expected
/// output upstream); the output is the port's.
test "extraction e2e: bugs/bug_20989.v" {
  xe2e_with("bug_20989", t => {
    let src =
      #|From Corelib Require Import Extraction.
      #|
      #|Extraction Language Haskell.
      #|
      #|Module Type S.
      #|Definition n := O.
      #|End S.
      #|
      #|Module A.
      #|Definition n := O.
      #|End A.
      #|
      #|Module M (X : S).
      #|Module In := X.
      #|Definition n := In.n.
      #|End M.
      #|
      #|Module N := M(A).
      #|
      #|Recursive Extraction N.
    inspect(
      t.run(src),
      content=(
        #|module Main where
        #|
        #|import qualified Prelude
        #|
        #|data Nat =
        #|   O
        #| | S Nat
        #|
        #|n :: Nat
        #|n =
        #|  O
        #|
        #|n0 :: Nat
        #|n0 =
        #|  n
        #|
        #|
        #|
      ),
    )
  })
}
