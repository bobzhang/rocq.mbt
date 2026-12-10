// End-to-end tests of fixes from the faithfulness review of src/vernac
// (sentences run through [Vernacinterp.interp] with the helpers of
// vernac_e2e_test.mbt; the grammar and the summaries are restored).

///|
test "review: Arguments naming an anonymous argument needs no rename flag" {
  let gram = @parsing.Procq::freeze()
  defer @parsing.Procq::unfreeze(gram)
  let s0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(s0) catch { _ => () })
  let t = e2e_new("ReviewA")
  t.prelude()
  inspect(
    t.run("Definition f : nat -> nat := fun n => n."),
    content=(
      #|Info: |f is defined
    ),
  )
  // comArguments.ml: [rename_flag_required] only when the previous name
  // is not anonymous
  inspect(t.run("Arguments f x."), content="")
  inspect(
    t.run("About f."),
    content=(
      #||f : nat -> nat
      #|
      #|f is not universe polymorphic
      #|Arguments f x%_nat_scope
      #|  (where some original arguments have been renamed)
      #|f is transparent
      #|Expands to: Constant ReviewA.f
      #|Declared in toplevel input, characters 11-12
    ),
  )
  // renaming a named argument still needs the flag
  inspect(
    t.err("Arguments f y."),
    content=(
      #|[0-14] Flag "rename" expected to rename x into y.
    ),
  )
}

///|
test "review: duplicate notation variables are reported as List.duplicates" {
  let gram = @parsing.Procq::freeze()
  defer @parsing.Procq::unfreeze(gram)
  let s0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(s0) catch { _ => () })
  let t = e2e_new("ReviewB")
  t.prelude()
  // [List.duplicates] of [x; y; x; x; y] is [y; x]
  inspect(
    t.err("Notation \"x ## y ## x ## x ## y\" := (add x y) (at level 60)."),
    content=(
      #|Variable y occurs more than once.
    ),
  )
  inspect(
    t.err(
      "Notation \"x ++ y\" := (add x y) (at level 60, x, y in scope nat_scope, x, y, x in scope nat_scope).",
    ),
    content=(
      #|[70-96] Notation scope for argument y can be specified only once.
    ),
  )
}

///|
test "review: get_current_poly raises a catchable UserError" {
  let gram = @parsing.Procq::freeze()
  defer @parsing.Procq::unfreeze(gram)
  let s0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(s0) catch { _ => () })
  let t = e2e_new("ReviewC")
  t.prelude()
  ignore(
    t.run("Inductive tree : Set := leaf : tree | node : tree -> tree -> tree."),
  )
  inspect(t.run("Set Polymorphic Inductive Cumulativity."), content="")
  inspect(
    t.err("Scheme tree_rec' := Induction for tree Sort Set."),
    content=(
      #|[0-48] Cannot have cumulative but not universe polymorphic constructions
    ),
  )
  inspect(
    try @vernac.get_current_poly() catch {
      @lib.UserError(_, pp) => @lib.string_of_ppcmds(pp)
    } noraise {
      _ => "no error"
    },
    content="Cannot have cumulative but not universe polymorphic constructions",
  )
  inspect(t.run("Unset Polymorphic Inductive Cumulativity."), content="")
}

///|
test "review: Set with an empty option name raises Failure List.last" {
  inspect(
    try
      @vernac.vernac_set_option(
        locality=OptDefault,
        stage=Interp,
        [],
        OptionSetTrue,
      )
    catch {
      Failure(msg) => "Failure " + msg
      e => "other error " + e.to_string()
    } noraise {
      _ => "no error"
    },
    content="Failure List.last",
  )
}

///|
/// Run ["About ..."] with the goal selector [n:] (the selectors of query
/// commands are parsed by the Ltac plugin's [toplevel_selector], which is
/// not ported: the selector is put in the parsed command).
fn review_about_nth(t : E2e, s : String, n : Int) -> String raise {
  let cmd = match @parsing.Procq::parse_string(@vernac.main_entry(None), s) {
    Some(cmd) => cmd
    None => fail("\{s}: end of input")
  }
  let expr : @vernac.VernacExpr = match cmd.v.expr {
    VernacSynPure(VernacPrint(PrintAbout(items, _))) =>
      VernacSynPure(VernacPrint(PrintAbout(items, Some(@proofs.select_nth(n)))))
    _ => fail("\{s}: not About")
  }
  let cmd = @lib.CAst::make({ ..cmd.v, expr, }, loc?=cmd.loc)
  let msgs = e2e_msgs(() => {
    t.st = @vernac.interp(intern=e2e_no_intern, st=t.st, cmd)
  })
  msgs.join("\n")
}

///|
test "review: About with goal selector 0 raises Invalid_argument" {
  let gram = @parsing.Procq::freeze()
  defer @parsing.Procq::unfreeze(gram)
  let s0 = @vernac.freeze_full_state()
  defer (@vernac.unfreeze_full_state(s0) catch { _ => () })
  let t = e2e_new("ReviewD")
  t.prelude()
  inspect(t.run("Lemma l : forall n : nat, n = n."), content="")
  t.tac(@tactics.intro())
  inspect(
    review_about_nth(t, "About n.", 1),
    content=(
      #||n:nat
      #|
      #|Hypothesis of the goal context.
    ),
  )
  let err = (n : Int) => {
    try review_about_nth(t, "About n.", n) catch {
      e =>
        match @lib.Loc::strip(e) {
          @pretyping.InvalidArgument(msg) => "Invalid_argument " + msg
          e => @lib.string_of_ppcmds(@lib.CErrors::print(e))
        }
    } noraise {
      _ => "no error"
    }
  }
  inspect(err(2), content="No such goal: 2.")
  // [List.nth_opt goals (-1)] raises [Invalid_argument "List.nth"]
  inspect(err(0), content="Invalid_argument List.nth")
  inspect(t.run("Abort."), content="")
}
