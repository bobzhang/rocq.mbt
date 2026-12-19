// Port of checker/check_stat.ml: the summary printed after checking.
//
// Deviations:
// - [CObj.heap_size_kb ()] is 0 (no GC statistics; as -m of rocq compile,
//   see PORTING.md, Boot and sysinit). [Format.printf] goes to the
//   standard output through @sysio.

///|
/// [memory_stat] (-m)
pub let memory_stat : Ref[Bool] = Ref(false)

///|
fn chk_print_memory_stat() -> Unit {
  if memory_stat.val {
    @sysio.print_string("total heap size = 0 kbytes\n")
    @sysio.print_string("\n")
    @sysio.flush_stdout()
  }
}

///|
fn chk_pr_impredicative_set(env : @kernel.Env) -> @lib.Pp {
  if env.is_impredicative_set() {
    @lib.str("Theory: Set is impredicative")
  } else {
    @lib.str("Theory: Set is predicative")
  }
}

///|
fn chk_pr_rewrite_rules(env : @kernel.Env) -> @lib.Pp {
  if env.rewrite_rules_allowed {
    @lib.str(
      "Theory: Rewrite rules are allowed (consistency, subject reduction, confluence and normalization might be broken)",
    )
  } else {
    @lib.str("Theory: Rewrite rules are not allowed")
  }
}

///|
/// [pr_assumptions ?skip_if_empty ass axs]
fn chk_pr_assumptions(
  skip_if_empty~ : Bool = false,
  ass : String,
  axs : Array[@kernel.KerName],
) -> @lib.Pp {
  if axs.is_empty() {
    if skip_if_empty {
      @lib.mt()
    } else {
      @lib.str("* ") + @lib.str(ass) + @lib.str(": <none>")
    }
  } else {
    @lib.str("* ") +
    @lib.v(
      2,
      @lib.str(ass) +
      @lib.str(":") +
      @lib.spc() +
      @lib.prlist_with_sep(
        @lib.spc,
        (kn : @kernel.KerName) => kn.print(),
        @list.List(axs),
      ),
    )
  }
}

///|
/// [pr_axioms axioms]: [KerName.Set.elements] (the reverse of the HMap
/// order, see PORTING.md, Orders).
fn chk_pr_axioms(axioms : Axioms) -> @lib.Pp {
  let csts = axioms.undef.iter().collect().rev()
  chk_pr_assumptions("Axioms", csts)
}

///|
/// [get_unsafe p axioms]: [KerName.Map.fold (fun kn flags acc -> if p flags
/// then kn :: acc else acc)].
fn chk_get_unsafe(
  p : (UnsafeFlags) -> Bool,
  axioms : Axioms,
) -> Array[@kernel.KerName] {
  let res = []
  for kn, flags in axioms.unsafe_flags {
    if p(flags) {
      res.push(kn)
    }
  }
  res.rev()
}

///|
fn chk_pr_unsafe(
  skip_if_empty~ : Bool = false,
  hdr : String,
  p : (UnsafeFlags) -> Bool,
  axioms : Axioms,
) -> @lib.Pp {
  chk_pr_assumptions(skip_if_empty~, hdr, chk_get_unsafe(p, axioms))
}

///|
/// [print_context env axioms]
fn chk_print_context(env : @kernel.Env, axioms : Axioms?) -> Unit {
  match axioms {
    None => ()
    Some(axioms) => {
      let axioms = [
        chk_pr_axioms(axioms),
        chk_pr_unsafe(
          "Constants/Inductives relying on type-in-type",
          f => f.typeintype,
          axioms,
        ),
        // Kept out of the report when empty: this flag has no vernacular
        // setter and should stay obscure (see #22294 discussion).
        chk_pr_unsafe(
          skip_if_empty=true,
          "Constants/Inductives relying on unchecked sort eliminations",
          f => f.badelims,
          axioms,
        ),
        chk_pr_unsafe(
          "Constants/Inductives relying on unsafe (co)fixpoints",
          f => f.unguarded,
          axioms,
        ),
        chk_pr_unsafe(
          "Inductives whose positivity is assumed",
          f => f.nonpositive,
          axioms,
        ),
        chk_pr_unsafe(
          "Inductives relying on indices not mattering",
          f => f.indices_nomatter,
          axioms,
        ),
        chk_pr_unsafe(
          skip_if_empty=true,
          "Inductives relying on Definitional UIP",
          f => f.uip,
          axioms,
        ),
      ]
      let axioms = axioms.filter(pp => !@lib.ismt(pp))
      @lib.Feedback::msg_notice(
        @lib.hov(
          0,
          @lib.fnl() +
          @lib.str("CONTEXT SUMMARY") +
          @lib.fnl() +
          @lib.str("===============") +
          @lib.fnl() +
          @lib.fnl() +
          @lib.str("* ") +
          @lib.hov(0, chk_pr_impredicative_set(env)) +
          @lib.fnl() +
          @lib.fnl() +
          @lib.str("* ") +
          @lib.hov(0, chk_pr_rewrite_rules(env)) +
          @lib.fnl() +
          @lib.fnl() +
          @lib.prlist_with_sep(
            () => @lib.fnl() + @lib.fnl(),
            (pp : @lib.Pp) => pp,
            @list.List(axioms),
          ),
        ),
      )
    }
  }
}

///|
/// [stats env axioms]
pub fn stats(env : @kernel.Env, axioms : Axioms?) -> Unit {
  chk_print_context(env, axioms)
  chk_print_memory_stat()
}
