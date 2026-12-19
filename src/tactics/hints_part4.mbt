// Port of tactics/hints.ml (part 4: printing hints, modes, [FullHint],
// [fresh_hint], [hint_res_pf]). See the header of hints.mbt for the general
// deviations. Specific to this file:
// * Printers raise (as OCaml printers propagate the exceptions of the name
//   table and of the generic printers); the list combinators of src/lib take
//   non-raising functions, so element documents are computed first (left to
//   right) and combined with the identity.
// * [FullHint.print env sigma h] is [h.print(env, sigma)];
//   [FullHint.run h k] is [h.run(k)].
// * [pr_hint_ref] takes the environment and the evar map, as in the .mli
//   (the OCaml definition is the partial application [pr_hint_list_for_head]).
// * [Gentactic.print_glob ~level:(LevelLe 0)] is
//   [Gentactic::print_glob(env, sigma, level=LevelLe(0), tac)].

///|
/// [pr_hint_elt env sigma h]
fn hints_pr_hint_elt(
  _env : @kernel.Env,
  _sigma : @engine.EvarMap,
  h : Hint,
) -> @lib.Pp raise {
  @printing.pr_global(h.hint_term.0)
}

///|
/// [pr_hint env sigma h]
fn hints_pr_hint(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  h : HintsWithUid[HintAst],
) -> @lib.Pp raise {
  match h.obj {
    Res_pf(c) => @lib.str("simple apply ") + hints_pr_hint_elt(env, sigma, c)
    ERes_pf(c) => @lib.str("simple eapply ") + hints_pr_hint_elt(env, sigma, c)
    Give_exact(c) => @lib.str("exact ") + hints_pr_hint_elt(env, sigma, c)
    Res_pf_THEN_trivial_fail(c) =>
      @lib.str("simple apply ") +
      hints_pr_hint_elt(env, sigma, c) +
      @lib.str(" ; trivial")
    Unfold_nth(c) =>
      @lib.str("unfold ") + @printing.pr_evaluable_reference(env, c)
    Extern(_, tac) =>
      @lib.str("(*external*) ") +
      Gentactic::print_glob(env, sigma, level=@interp.LevelLe(0), tac)
  }
}

///|
/// [pr_default_pattern env sigma h]
fn hints_pr_default_pattern(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  h : HintAst,
) -> @lib.Pp raise {
  match h {
    Give_exact(h) => @printing.pr_leconstr_env(env, sigma, h.hint_type)
    Res_pf(h) | ERes_pf(h) | Res_pf_THEN_trivial_fail(h) => {
      let (sigma, f) = @proofs.replace_clenv_metas(env, sigma, h.hint_clnv)
      @printing.pr_leconstr_env(env, sigma, f(@proofs.clenv_type(h.hint_clnv)))
    }
    Unfold_nth(_) | Extern(_, _) =>
      // These hints cannot contain DefaultPattern
      abort("assert false")
  }
}

///|
/// [pr_id_hint env sigma (id, v)]
fn hints_pr_id_hint(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : (Int32, FullHint),
) -> @lib.Pp raise {
  let (id, v) = x
  let pr_pat = match v.pat {
    None => @lib.mt()
    Some(ConstrPattern(p) | SyntacticPattern(p)) =>
      @lib.str(", pattern ") + @printing.pr_lconstr_pattern_env(env, sigma, p)
    Some(DefaultPattern) =>
      @lib.str(", pattern ") + hints_pr_default_pattern(env, sigma, v.code.obj)
  }
  hints_pr_hint(env, sigma, v.code) +
  @lib.str(" (cost ") +
  @lib.int(v.pri) +
  pr_pat +
  @lib.str(", id ") +
  @lib.int(id) +
  @lib.str(")")
}

///|
/// [pr_hint_list env sigma hintlist]
fn hints_pr_hint_list(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  hintlist : @list.List[(Int32, FullHint)],
) -> @lib.Pp raise {
  let docs = hintlist.map(x => hints_pr_id_hint(env, sigma, x))
  @lib.str("  ") +
  @lib.hov(0, @lib.prlist_with_sep(@lib.fnl, x => x, docs)) +
  @lib.fnl()
}

///|
/// [pr_hints_db env sigma (name, db, hintlist)]
fn hints_pr_hints_db(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  x : (String, HintDb, @list.List[(Int32, FullHint)]),
) -> @lib.Pp raise {
  let (name, _, hintlist) = x
  @lib.str("In the database ") +
  @lib.str(name) +
  @lib.str(":") +
  (if hintlist.is_empty() {
    @lib.str(" nothing") + @lib.fnl()
  } else {
    @lib.fnl() + hints_pr_hint_list(env, sigma, hintlist)
  })
}

///|
/// [pr_hint_list_for_head env sigma c]: print all hints associated to head
/// c in any database.
fn hints_pr_hint_list_for_head(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.GlobRef,
) -> @lib.Pp raise {
  let dbs = hints_current_db()
  let valid_dbs = dbs.map(x => {
    let (name, db) = x
    let hints = db
      .map_all(env, secvars=@kernel.Pred::full(), c)
      .map(v => (0, v))
    (name, db, hints)
  })
  if valid_dbs.is_empty() {
    @lib.str("No hint declared for :") + @printing.pr_global(c)
  } else {
    let docs = valid_dbs.map(x => hints_pr_hints_db(env, sigma, x))
    @lib.hov(
      0,
      @lib.str("For ") +
      @printing.pr_global(c) +
      @lib.str(" -> ") +
      @lib.fnl() +
      @lib.hov(0, @lib.prlist(x => x, docs)),
    )
  }
}

///|
/// [pr_hint_ref env sigma ref]
pub fn pr_hint_ref(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ref_ : @kernel.GlobRef,
) -> @lib.Pp raise {
  hints_pr_hint_list_for_head(env, sigma, ref_)
}

///|
/// [pr_hint_term env sigma cl]: print all hints that apply to [cl].
fn hints_pr_hint_term(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  cl : @kernel.Constr,
) -> @lib.Pp raise {
  try {
    let dbs = hints_current_db()
    let valid_dbs = {
      let secvars : @kernel.Pred[String] = @kernel.Pred::full()
      let fn_ : (HintDb) -> @list.List[FullHint] raise = try {
        let hdc = decompose_app_bound(env, sigma, cl)
        if @engine.occur_existential(sigma, cl) {
          db => {
            match db.map_eauto(env, sigma, secvars~, hdc, cl) {
              ModeMatch(_, l) => l
              ModeMismatch => @list.List([])
            }
          }
        } else {
          db => db.map_auto(env, sigma, secvars~, hdc, cl)
        }
      } catch {
        Bound => db => db.map_none(secvars~)
      }
      dbs.map(x => {
        let (name, db) = x
        (name, db, fn_(db).map(h => (0, h)))
      })
    }
    if valid_dbs.is_empty() {
      @lib.str("No hint applicable for current goal")
    } else {
      let docs = valid_dbs.map(x => hints_pr_hints_db(env, sigma, x))
      @lib.str("Applicable Hints :") +
      @lib.fnl() +
      @lib.hov(0, @lib.prlist(x => x, docs))
    }
  } catch {
    Failure(_) => @lib.str("No hint applicable for current goal")
    e => raise e
  }
}

///|
/// [pr_applicable_hint pf]: print all hints that apply to the concl of the
/// current goal.
pub fn pr_applicable_hint(pf : @proofs.Proof) -> @lib.Pp raise {
  let env = @library.Global::env()
  let data = @proofs.Proof::data(pf)
  let sigma = data.sigma
  match data.goals {
    Empty => @lib.user_err(@lib.str("No focused goal."))
    More(g, ..) =>
      hints_pr_hint_term(
        env,
        sigma,
        @engine.evar_concl(sigma.find_undefined(g)),
      )
  }
}

///|
/// [parse_mode s]
pub fn parse_mode(s : String) -> HintMode raise {
  match s {
    "+" => ModeInput
    "=" => ModeFrozen
    "-" => ModeOutput
    "!" => ModeNoHeadEvar
    _ => @lib.user_err(@lib.str("Unrecognized hint mode ") + @lib.str(s))
  }
}

///|
/// [parse_modes s]
pub fn parse_modes(s : String) -> @list.List[HintMode] raise {
  let modes = s.split(" ").map(v => v.to_owned()).to_array()
  @list.List(modes).map(parse_mode)
}

///|
/// [string_of_mode]
pub fn string_of_mode(m : HintMode) -> String {
  match m {
    ModeInput => "+"
    ModeFrozen => "="
    ModeOutput => "-"
    ModeNoHeadEvar => "!"
  }
}

///|
/// [pp_hint_mode m]
pub fn pp_hint_mode(m : HintMode) -> @lib.Pp {
  @lib.str(string_of_mode(m))
}

///|
/// [pr_hint_db_env env sigma db]: displays the whole hint database db.
pub fn pr_hint_db_env(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  db : HintDb,
) -> @lib.Pp raise {
  fn pr_mode(m : Array[HintMode]) -> @lib.Pp {
    @lib.prvect_with_sep(@lib.spc, pp_hint_mode, m[:])
  }

  fn pr_modes(l : @list.List[Array[HintMode]]) -> @lib.Pp {
    if l.is_empty() {
      @lib.mt()
    } else {
      @lib.str(" (modes ") +
      @lib.prlist_with_sep(@lib.pr_comma, pr_mode, l) +
      @lib.str(")")
    }
  }

  let content = {
    fn pr_one(
      x : (@kernel.GlobRef?, @list.List[Array[HintMode]], @list.List[FullHint]),
    ) -> @lib.Pp raise {
      let (head, modes, hintlist) = x
      let goal_descr = match head {
        None => @lib.str("For any goal")
        Some(head) =>
          @lib.str("For ") + @printing.pr_global(head) + pr_modes(modes)
      }
      // sort because db.hintdb_nopat isn't kept in priority sorted order;
      // "auto" sorts on priority before using the hintdb
      let sorted = hints_stable_sort(
        (a : FullHint, b : FullHint) => a.pri.compare(b.pri),
        hintlist,
      )
      // always prints "id 0" in Print HintDb
      let hints = hints_pr_hint_list(env, sigma, sorted.map(x => (0, x)))
      @lib.hov(0, goal_descr + @lib.str(" -> ") + hints)
    }

    let hints = {
      fn name(x : @kernel.GlobRef) -> @library.Qualid raise {
        @library.Nametab::shortest_qualid_of_global(
          @sorted_set.SortedSet::empty(),
          x,
        )
      }

      fn order(
        h1 : (
          @kernel.GlobRef?,
          @list.List[Array[HintMode]],
          @list.List[FullHint],
        ),
        h2 : (
          @kernel.GlobRef?,
          @list.List[Array[HintMode]],
          @list.List[FullHint],
        ),
      ) -> Int32 raise {
        match (h1.0, h2.0) {
          (None, None) => 0
          (None, Some(_)) => -1
          (Some(_), None) => 1
          (Some(a), Some(b)) => {
            let a = name(a)
            let b = name(b)
            let rv = @clib.CString::compare(
              @library.qualid_basename(a),
              @library.qualid_basename(b),
            )
            if rv != 0 {
              rv
            } else {
              @clib.CString::compare(
                @library.string_of_qualid(a),
                @library.string_of_qualid(b),
              )
            }
          }
        }
      }

      let hints = db.fold(
        (
          h,
          m,
          hl,
          l : @list.List[
            (
              @kernel.GlobRef?,
              @list.List[Array[HintMode]],
              @list.List[FullHint],
            ),
          ],
        ) => l.prepend((h, m, hl)),
        @list.List([]),
      )
      hints_stable_sort(order, hints)
    }
    let docs = hints.map(pr_one)
    @lib.prlist(x => x, docs)
  }
  let { tr_var: ids, tr_cst: csts, tr_prj: ps, } = db.transparent_state()
  let cut = hints_pp_hints_path(db.cut())
  let prps = @printing.pr_prpred(ps)
  let prcsts = @printing.pr_cpred(csts)
  let prids = @printing.pr_idpred(ids)
  @lib.hov(
    0,
    if db.use_dn() {
      @lib.str("Discriminated database")
    } else {
      @lib.str("Non-discriminated database")
    },
  ) +
  @lib.fnl() +
  @lib.hov(2, @lib.str("Unfoldable variable definitions: ") + prids) +
  @lib.fnl() +
  @lib.hov(2, @lib.str("Unfoldable constant definitions: ") + prcsts) +
  @lib.fnl() +
  @lib.hov(2, @lib.str("Unfoldable projection definitions: ") + prps) +
  @lib.fnl() +
  @lib.hov(2, @lib.str("Cut: ") + cut) +
  @lib.fnl() +
  content
}

///|
/// [pr_hint_db_by_name env sigma dbname]
pub fn pr_hint_db_by_name(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  dbname : String,
) -> @lib.Pp raise {
  let db = searchtable_map(dbname) catch {
    @library.NotFound => hints_error_no_such_hint_database(dbname)
  }
  pr_hint_db_env(env, sigma, db)
}

///|
/// [pr_searchtable env sigma]: displays all the hints of all databases.
pub fn pr_searchtable(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> @lib.Pp raise {
  let mut accu = @lib.mt()
  for x in hints_current_db() {
    let (name, db) = x
    accu = accu +
      @lib.str("In the database ") +
      @lib.str(name) +
      @lib.str(":") +
      @lib.fnl() +
      pr_hint_db_env(env, sigma, db) +
      @lib.fnl()
  }
  accu
}

// ---------------------------------------------------------------------------
// FullHint

///|
/// [FullHint.priority h]
pub fn FullHint::priority(self : FullHint) -> Int32 {
  self.pri
}

///|
/// [FullHint.database h]
pub fn FullHint::database(self : FullHint) -> String? {
  self.db
}

///|
/// [FullHint.pattern h]
pub fn FullHint::pattern(self : FullHint) -> @pretyping.ConstrPattern? {
  match self.pat {
    None => None
    Some(ConstrPattern(p) | SyntacticPattern(p)) => Some(p)
    Some(DefaultPattern) => None
  }
}

///|
/// [FullHint.run h k]
pub fn[R] FullHint::run(
  self : FullHint,
  k : (HintAst) -> @engine.Tactic[R] raise?,
) -> @engine.Tactic[R] raise? {
  k(self.code.obj)
}

///|
/// [FullHint.print env sigma h]
pub fn FullHint::print(
  self : FullHint,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> @lib.Pp raise {
  hints_pr_hint(env, sigma, self.code)
}

///|
/// [FullHint.name h]
pub fn FullHint::name(self : FullHint) -> @kernel.GlobRef? {
  self.name
}

///|
/// [FullHint.subgoals h]
pub fn FullHint::subgoals(self : FullHint) -> Int32? {
  match self.code.obj {
    Res_pf(h) | ERes_pf(h) | Give_exact(h) | Res_pf_THEN_trivial_fail(h) =>
      Some(h.hint_arty)
    Unfold_nth(_) => Some(1)
    Extern(_, _) => None
  }
}

///|
/// [FullHint.repr h]: for backward compatibility only, not to use in newly
/// written code.
pub fn FullHint::repr(self : FullHint) -> HintAst {
  self.code.obj
}

///|
/// [connect_hint_clenv h gl]
fn hints_connect_hint_clenv(
  h : Hint,
  gl : @engine.Goal,
) -> @proofs.Clausenv raise {
  // [clenv] has been generated by a hint-making function, so the only
  // relevant data in its evarmap is the set of metas. The function below
  // just replaces the metas of sigma by those coming from the clenv.
  let env = gl.env()
  let sigma = gl.sigma()
  @proofs.clenv_refresh(env, sigma, h.hint_uctx, h.hint_clnv)
}

///|
/// [fresh_hint env sigma h]
pub fn fresh_hint(
  _env : @kernel.Env,
  sigma : @engine.EvarMap,
  h : Hint,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let c = h.hint_term
  match h.hint_uctx {
    None => (sigma, @engine.mk_ref_e(c.0, c.1))
    Some(ctx) => {
      // Refresh the instance of the hint
      let (sigma, subst) = sigma.fresh_sort_context_instance(ctx)
      let c = @engine.Vars::subst_univs_level_constr(
        subst,
        @engine.mk_ref_e(c.0, c.1),
      )
      (sigma, c)
    }
  }
}

///|
/// [hint_res_pf ?with_evars ?with_classes ?flags h]
pub fn hint_res_pf(
  with_evars? : Bool,
  with_classes? : Bool,
  flags? : @pretyping.UnificationFlags,
  h : Hint,
) -> @engine.Tactic[Unit] {
  @engine.Goal::enter(gl => {
    let clenv = hints_connect_hint_clenv(h, gl)
    @proofs.res_pf(with_evars?, with_classes?, flags?, clenv)
  })
}
