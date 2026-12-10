// Tests of com_fixpoint.mbt (vernac/comFixpoint.ml): [Fixpoint] and
// [CoFixpoint] with the structural argument found automatically or given
// by [{struct n}], the warnings non-recursive / non-full-mutual and the
// errors of ill-formed (co)fixpoints (compared with
// test-suite/output/Fixpoint.out and bug_19047.out). The commands are
// called as Vernacentries.vernac_fixpoint / vernac_cofixpoint do.

///|
/// [Fixpoint ...] as [Vernacentries.vernac_fixpoint] (not Program: no
/// obligation state, as [with_obligations] does).
fn cfixt_fix(s : String) -> @vernac.DeclareProof? raise {
  guard cdeft_parse(s).v.expr
    is VernacSynPure(VernacFixpoint(_, (rec_order, fixl))) else {
    fail("\{s}: not a fixpoint")
  }
  let (_, proof) = @vernac.do_mutually_recursive(
    sealed_=false,
    refine=false,
    program_mode=false,
    scope=Global(ImportDefaultBehavior),
    kind=IsDefinition(Fixpoint),
    poly=@engine.PolyFlags::of_univ_poly(false),
    (CFixRecOrder(rec_order), fixl),
  )
  proof
}

///|
/// [CoFixpoint ...] as [Vernacentries.vernac_cofixpoint].
fn cfixt_cofix(s : String) -> Unit raise {
  guard cdeft_parse(s).v.expr is VernacSynPure(VernacCoFixpoint(_, cofixl)) else {
    fail("\{s}: not a cofixpoint")
  }
  let (_, proof) = @vernac.do_mutually_recursive(
    sealed_=false,
    refine=false,
    program_mode=false,
    scope=Global(ImportDefaultBehavior),
    kind=IsDefinition(CoFixpoint),
    poly=@engine.PolyFlags::of_univ_poly(false),
    (CCoFixRecOrder, cofixl),
  )
  if proof is Some(_) {
    fail("\{s}: opened a proof")
  }
}

///|
fn cfixt_setup(name : String) -> Unit raise {
  let _ = cit_setup(name)
  cit_run("Inductive nat : Set := O : nat | S : nat -> nat.")
}

///|
test "Fixpoint: structural argument found automatically, or given" {
  cfixt_setup("CfixtPlus")
  let msgs = cdeft_msgs(() => {
    ignore(
      cfixt_fix(
        "Fixpoint plus (n m : nat) : nat := match n with O => m | S p => S (plus p m) end.",
      ),
    )
  })
  inspect(
    msgs,
    content=(
      #|Info: plus is defined
      #|Info: plus is recursively defined (guarded on 1st argument)
    ),
  )
  inspect(cdeft_type("plus"), content="nat -> nat -> nat")
  // the second argument is found when the first one is not decreasing
  let msgs = cdeft_msgs(() => {
    ignore(
      cfixt_fix(
        "Fixpoint plus' (n m : nat) : nat := match m with O => n | S p => S (plus' n p) end.",
      ),
    )
  })
  inspect(
    msgs,
    content=(
      #|Info: plus' is defined
      #|Info: plus' is recursively defined (guarded on 2nd argument)
    ),
  )
  // {struct m}
  let msgs = cdeft_msgs(() => {
    ignore(
      cfixt_fix(
        "Fixpoint plus'' (n m : nat) {struct m} : nat := match m with O => n | S p => S (plus'' n p) end.",
      ),
    )
  })
  inspect(
    msgs,
    content=(
      #|Info: plus'' is defined
      #|Info: plus'' is recursively defined (guarded on 2nd argument)
    ),
  )
}

///|
test "Fixpoint: mutual fixpoints" {
  cfixt_setup("CfixtMutual")
  cit_run("Inductive bool : Set := true : bool | false : bool.")
  let msgs = cdeft_msgs(() => {
    ignore(
      cfixt_fix(
        "Fixpoint even (n : nat) : bool := match n with O => true | S p => odd p end with odd (n : nat) : bool := match n with O => false | S p => even p end.",
      ),
    )
  })
  inspect(
    msgs,
    content=(
      #|Info: even is defined
      #|Info: odd is defined
      #|Info: even, odd are recursively defined (guarded respectively on 1st,
      #|1st arguments)
    ),
  )
  inspect(cdeft_type("odd"), content="nat -> bool")
}

///|
test "Fixpoint: non-recursive and non-full-mutual warnings (Fixpoint.out)" {
  cfixt_setup("CfixtWarn")
  let msgs = cdeft_msgs(() => {
    ignore(cfixt_fix("Fixpoint g n := match n with O => O | S n => n end."))
  })
  inspect(
    msgs,
    content=(
      #|Warning: Not a truly recursive fixpoint. [non-recursive,fixpoints,default]
      #|Info: g is defined
      #|Info: g is recursively defined (guarded on 1st argument)
    ),
  )
  let msgs = cdeft_msgs(() => {
    ignore(
      cfixt_fix(
        "Fixpoint k1 n := match n with O => O | S n => k2 n end with k2 n := match n with O => O | S n => n end.",
      ),
    )
  })
  inspect(
    msgs,
    content=(
      #|Warning: Not a fully mutually defined fixpoint
      #|(k1 depends on k2 but not conversely).
      #|Well-foundedness check may fail unexpectedly.
      #| [non-full-mutual,fixpoints,default]
      #|Info: k1 is defined
      #|Info: k2 is defined
      #|Info: k1, k2 are recursively defined (guarded respectively on 1st, 1st arguments)
    ),
  )
  let msgs = cdeft_msgs(() => {
    ignore(
      cfixt_fix(
        "Fixpoint l1 n := match n with O => O | S n => l1 n end with l2 n := match n with O => O | S n => l2 n end.",
      ),
    )
  })
  inspect(
    msgs,
    content=(
      #|Warning: Not a fully mutually defined fixpoint
      #|(l2 and l1 are not mutually dependent).
      #|Well-foundedness check may fail unexpectedly.
      #| [non-full-mutual,fixpoints,default]
      #|Info: l1 is defined
      #|Info: l2 is defined
      #|Info: l1, l2 are recursively defined (guarded respectively on 1st, 1st arguments)
    ),
  )
}

///|
test "Fixpoint: non-guarded fixpoints are rejected" {
  cfixt_setup("CfixtErr")
  inspect(
    cdeft_err(() => ignore(cfixt_fix("Fixpoint f (n : nat) : nat := f n."))),
    content=(
      #|Recursive definition of f is ill-formed.
      #|In environment
      #|f : nat -> nat
      #|n : nat
      #|Recursive call to f has principal argument equal to 
      #|"n" instead of a subterm of "n".
      #|Recursive definition is: "fun n : nat => f n".
    ),
  )
  inspect(
    cdeft_err(() => {
      ignore(cfixt_fix("Fixpoint f (n m : nat) {struct m} : nat := f m n."))
    }),
    content=(
      #|Recursive definition of f is ill-formed.
      #|In environment
      #|f : nat -> nat -> nat
      #|n : nat
      #|m : nat
      #|Recursive call to f has principal argument equal to 
      #|"n" instead of a subterm of "m".
      #|Recursive definition is: "fun n m : nat => f m n".
    ),
  )
  inspect(
    cdeft_err(() => {
      ignore(cfixt_fix("Fixpoint f (n : nat) {struct m} : nat := O."))
    }),
    content=(
      #|No parameter named m.
    ),
  )
  inspect(
    cdeft_err(() => ignore(cfixt_fix("Fixpoint f : nat := O."))),
    content=(
      #|A fixpoint needs at least one parameter.
    ),
  )
  // nothing was declared
  inspect(cdeft_exists("f"), content="false")
}

///|
test "Fixpoint without a body opens a proof" {
  cfixt_setup("CfixtInteractive")
  guard cfixt_fix("Fixpoint f (n : nat) : nat.") is Some(lemma) else {
    fail("no proof opened")
  }
  inspect(@vernac.DeclareProof::get_name(lemma), content="f")
  inspect(@vernac.DeclareProof::get_open_goals(lemma), content="1")
}

///|
test "CoFixpoint: guarded and non-guarded" {
  cfixt_setup("CfixtCofix")
  cit_run("CoInductive Stream : Set := cons : nat -> Stream -> Stream.")
  let msgs = cdeft_msgs(() => cfixt_cofix("CoFixpoint zeros := cons O zeros."))
  inspect(
    msgs,
    content=(
      #|Info: zeros is defined
      #|Info: zeros is corecursively defined
    ),
  )
  inspect(cdeft_type("zeros"), content="Stream")
  let msgs = cdeft_msgs(() => cfixt_cofix("CoFixpoint d := cons O zeros."))
  inspect(
    msgs,
    content=(
      #|Warning: Not a truly recursive cofixpoint. [non-recursive,fixpoints,default]
      #|Info: d is defined
      #|Info: d is corecursively defined
    ),
  )
  let msgs = cdeft_msgs(() => {
    cfixt_cofix("CoFixpoint a1 := cons O a1 with a2 := cons (S O) a2.")
  })
  inspect(
    msgs,
    content=(
      #|Warning: Not a fully mutually defined cofixpoint
      #|(a2 and a1 are not mutually dependent).
      #| [non-full-mutual,fixpoints,default]
      #|Info: a1 is defined
      #|Info: a2 is defined
      #|Info: a1, a2 are corecursively defined
    ),
  )
  inspect(
    cdeft_err(() => cfixt_cofix("CoFixpoint bad : nat := bad.")),
    content=(
      #|Recursive definition of bad is ill-formed.
      #|The codomain is "nat"
      #|which should be a coinductive type.
      #|Recursive definition is: "bad".
    ),
  )
}
