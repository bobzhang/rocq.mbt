// Tests of vernac_classifier.mbt: the classification of parsed commands.

///|
fn vclst_classify(s : String) -> String raise {
  let v = match @parsing.Procq::parse_string(@vernac.main_entry(None), s) {
    Some(v) => v
    None => fail("\{s}: end of input")
  }
  @vernac.string_of_vernac_classification(@vernac.classify_vernac(v))
}

///|
fn vclst_ids(s : String) -> Array[String] raise {
  let v = match @parsing.Procq::parse_string(@vernac.main_entry(None), s) {
    Some(v) => v
    None => fail("\{s}: end of input")
  }
  match @vernac.classify_vernac(v) {
    VtSideff((ids, _)) => ids.to_array()
    VtStartProof((_, ids)) => ids.to_array()
    _ => []
  }
}

///|
fn vclst_err(s : String) -> String {
  ignore(vclst_classify(s)) catch {
    e => return @lib.string_of_ppcmds(@lib.CErrors::print(e))
  }
  "no error"
}

///|
test "vernac_classifier: synterp commands" {
  assert_eq(vclst_classify("Set Universe Polymorphism."), "Sideff Now")
  assert_eq(vclst_classify("Set Nested Proofs Allowed."), "Sideff Now")
  assert_eq(vclst_classify("Set Default Timeout 3."), "Sideff Later")
  assert_eq(vclst_classify("Section S."), "Sideff Later")
  assert_eq(vclst_ids("Section S."), ["S"])
  assert_eq(vclst_classify("End S."), "Sideff Now")
  assert_eq(vclst_classify("Module M."), "Sideff Later")
  assert_eq(vclst_classify("Module Import M."), "Sideff Now")
  assert_eq(vclst_classify("Module F (X : T)."), "Sideff Now")
  assert_eq(vclst_classify("Module Type T."), "Sideff Later")
  assert_eq(vclst_classify("Module Type T (X : T)."), "Sideff Now")
  assert_eq(vclst_classify("Require Import A."), "Sideff Now")
  assert_eq(vclst_classify("Import A."), "Sideff Now")
  assert_eq(vclst_classify("Reserved Notation \"x ++ y\"."), "Sideff Now")
  assert_eq(vclst_classify("Proof Mode \"Noedit\"."), "Proof Mode")
  assert_eq(
    vclst_err("Proof Mode \"Nonexistent\"."),
    "No proof mode named \"Nonexistent\".",
  )
}

///|
test "vernac_classifier: proofs" {
  assert_eq(vclst_classify("Qed."), "Qed(keep)")
  assert_eq(vclst_classify("Defined."), "Qed(keep)")
  assert_eq(vclst_classify("Admitted."), "Qed(admitted)")
  assert_eq(vclst_classify("Abort."), "Qed(drop)")
  assert_eq(vclst_classify("Proof."), "ProofStep bullet")
  assert_eq(vclst_classify("Lemma foo : True."), "StartProof")
  assert_eq(vclst_ids("Theorem foo : True with bar : False."), ["foo", "bar"])
  assert_eq(vclst_classify("Definition foo : nat."), "StartProof")
  assert_eq(vclst_classify("Definition foo := 0."), "Sideff Later")
  assert_eq(vclst_classify("#[refine] Definition foo := _."), "StartProof")
  assert_eq(vclst_classify("Fixpoint f (n : nat) : nat := n."), "Sideff Later")
  assert_eq(vclst_classify("Fixpoint f (n : nat) : nat."), "StartProof")
  assert_eq(
    vclst_ids("Fixpoint f (n : nat) : nat := n with g (n : nat) : nat := n."),
    ["g", "f"],
  )
  assert_eq(vclst_classify("Instance i : C := {}."), "Sideff Later")
  assert_eq(vclst_classify("Instance i : C."), "StartProof")
  assert_eq(vclst_classify("#[program] Instance i : C."), "Sideff Later")
}

///|
test "vernac_classifier: other commands" {
  assert_eq(vclst_classify("Check 0."), "Query")
  assert_eq(vclst_classify("Print foo."), "Query")
  assert_eq(vclst_classify("Axiom a b : nat."), "Sideff Later")
  assert_eq(vclst_ids("Axiom a b : nat."), ["a", "b"])
  assert_eq(vclst_ids("Inductive t := A | B."), ["t", "A", "B"])
  assert_eq(vclst_ids("Record r := mk { f1 : nat; f2 : nat }."), [
    "r", "mk", "f1", "f2",
  ])
  assert_eq(vclst_classify("Open Scope nat_scope."), "Sideff Now")
  assert_eq(vclst_classify("Arguments f x."), "Sideff Later")
  assert_eq(vclst_classify("Back 1."), "Meta ")
  assert_eq(vclst_classify("Undo."), "Meta ")
}

///|
test "vernac_classifier: Fail and Succeed are queries" {
  assert_eq(vclst_classify("Fail Qed."), "ProofStep ")
  assert_eq(vclst_classify("Fail Lemma foo : True."), "Query")
  assert_eq(vclst_classify("Succeed Definition foo := 0."), "Sideff Later")
  assert_eq(vclst_classify("Fail Check 0."), "Query")
  assert_eq(vclst_classify("Time Qed."), "Qed(keep)")
}

///|
test "vernac_classifier: stm options" {
  assert_eq(@vernac.stm_allow_nested_proofs_option_name, [
    "Nested", "Proofs", "Allowed",
  ])
}
