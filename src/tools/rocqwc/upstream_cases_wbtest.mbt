// The test files of test-suite/coqwc (FILE.v and its expected output
// FILE.out), copied verbatim.

///|
let upstream_cases : Array[(String, String, String)] = [
  (
    "BZ5637", "Local Obligation Tactic := idtac.\nDefinition a := 1.\nDefinition b := 1.\nDefinition c := 1.\nDefinition d := 1.\n",
    "     spec    proof comments\n        5        0        0 coqwc/BZ5637.v\n",
  ),
  (
    "BZ5756", "Definition myNextValue := 0. (* OK *)\nDefinition x := myNextValue. (* not OK *)\nDefinition y := 0.\n",
    "     spec    proof comments\n        3        0        2 coqwc/BZ5756.v\n",
  ),
  (
    "false", "Axiom x : nat.\n\nDefinition foo (x : nat) := x + 1.\n\nLemma bar : False.\n idtac.\n idtac. (* truth is overrated *)\nAdmitted.\n",
    "     spec    proof comments\n        3        3        1 coqwc/false.v\n",
  ),
  (
    "next-obligation", "(* make sure all proof lines are counted *)\n\nGoal True. \n  Next Obligation.\n  idtac.\n  Next Obligation.\n  idtac.\n  Next Obligation.\n  idtac.\nQed.  \n",
    "     spec    proof comments\n        1        7        0 coqwc/next-obligation.v\n",
  ),
  (
    "tactic-named-proof", "  Lemma inv_acc_strong E N P :\n    ↑N ⊆ E → inv N P ={E,E∖↑N}=∗ ▷ P ∗ ∀ E', ▷ P ={E',↑N ∪ E'}=∗ True.\n  Proof.\n    iIntros (?) \"Hinv\".\n    (* `rocq wc` got confused by tactics like these, ending in \"Proof\" *)\n    iPoseProof (inv_acc (↑ N) N with \"Hinv\") as \"H\"; first done.\n    rewrite difference_diag_L.\n    iPoseProof (fupd_mask_frame_r _ _ (E ∖ ↑ N) with \"H\") as \"H\"; first set_solver.\n    rewrite left_id_L -union_difference_L //. iMod \"H\" as \"[$ H]\"; iModIntro.\n    iIntros (E') \"HP\".\n    (* also works with non-ascii names: *)\n    iPoseΔProof (fupd_mask_frame_r _ _ E' with \"(H HP)\") as \"H\"; first set_solver.\n    by rewrite left_id_L.\n  Qed.\n",
    "     spec    proof comments\n        2       10        2 coqwc/tactic-named-proof.v\n",
  ),
  (
    "theorem", "Theorem foo : True.\nProof.\n  idtac. (* comment *)\n  idtac.\n  idtac.\n  idtac. (* comment *)\n  idtac.\n  idtac.\n  auto.\nQed.\n",
    "     spec    proof comments\n        1        9        2 coqwc/theorem.v\n",
  ),
]
