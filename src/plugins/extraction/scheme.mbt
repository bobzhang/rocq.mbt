// Port of plugins/extraction/scheme.ml (+ scheme.mli): production of
// Scheme syntax.
//
// Deviations:
// - Every top-level item is prefixed with [scheme_] (naming convention of
//   the package, see miniml.mbt), except [scheme_descr]. Upstream's
//   [unquote] is [scheme_unquote].
// - The printers raise (the errors of [Common.pp_global], [user_err]);
//   [find_custom]'s [Not_found] (never raised after [is_custom] /
//   [is_inline_custom]) propagates as [@clib.NotFound]; [assert false]
//   and the partial [List.hd] abort.
// - Evaluation order. Where OCaml evaluates the operands of [++] (and the
//   components of a pair) right to left and several of them have effects
//   (the renaming tables and the visible environment updated by
//   [pp_global], warnings, errors), the right ones are computed first.
// - The list/array combinators of [Pp] are the error-polymorphic [bk_*]
//   of pp_raise.mbt.

// Scheme renaming issues.

///|
/// [keywords]
let scheme_keywords : @sorted_set.SortedSet[String] = @sorted_set.SortedSet([
  "define", "let", "lambda", "lambdas", "match", "apply", "car", "cdr", "error",
  "delay", "force", "_", "__",
])

///|
/// [pp_comment s]
fn scheme_pp_comment(s : @lib.Pp) -> @lib.Pp {
  @lib.str(";; ") + @lib.h(s) + fnl()
}

///|
/// [pp_header_comment]
fn scheme_pp_header_comment(c : @lib.Pp?) -> @lib.Pp {
  match c {
    None => @lib.mt()
    Some(com) => scheme_pp_comment(com) + fnl() + fnl()
  }
}

///|
/// [preamble _ _ comment _ usf]
fn scheme_preamble(
  _table : State,
  _mod_name : String,
  comment : @lib.Pp?,
  _used_modules : @sorted_set.SortedSet[@kernel.DirPath],
  usf : UnsafeNeeds,
) -> @lib.Pp {
  scheme_pp_header_comment(comment) +
  @lib.str(";; This extracted scheme code relies on some additional macros\n") +
  @lib.str(
    ";; available at http://www.pps.univ-paris-diderot.fr/~letouzey/scheme\n",
  ) +
  @lib.str("(load \"macros_extr.scm\")\n\n") +
  (if usf.mldummy {
    @lib.str("(define __ (lambda (_) __))\n\n")
  } else {
    @lib.mt()
  })
}

///|
/// [String.map (fun c -> if c == '\'' then '~' else c)]
fn scheme_map_quote(s : String) -> String {
  let buf = StringBuilder()
  for c in s {
    buf.write_char(if c == '\'' { '~' } else { c })
  }
  buf.to_string()
}

///|
/// [pr_id id]
fn scheme_pr_id(id : String) -> @lib.Pp {
  @lib.str(scheme_map_quote(id))
}

///|
/// [paren]
fn scheme_paren(st : @lib.Pp) -> @lib.Pp {
  pp_par(true, st)
}

///|
/// [pp_abst st l]
fn scheme_pp_abst(st : @lib.Pp, l : @list.List[String]) -> @lib.Pp {
  match l {
    Empty => abort("Scheme.pp_abst: assert false")
    More(id, tail=Empty) =>
      scheme_paren(
        @lib.str("lambda ") + scheme_paren(scheme_pr_id(id)) + @lib.spc() + st,
      )
    l =>
      scheme_paren(
        @lib.str("lambdas ") +
        scheme_paren(@lib.prlist_with_sep(@lib.spc, scheme_pr_id, l)) +
        @lib.spc() +
        st,
      )
  }
}

///|
/// [pp_apply st _ args]
fn scheme_pp_apply(
  st : @lib.Pp,
  _par : Bool,
  args : @list.List[@lib.Pp],
) -> @lib.Pp {
  match args {
    Empty => st
    More(a, tail=Empty) => @lib.hov(2, scheme_paren(st + @lib.spc() + a))
    args =>
      @lib.hov(
        2,
        scheme_paren(
          @lib.str("@ ") + st + @lib.prlist_strict(x => @lib.spc() + x, args),
        ),
      )
  }
}

// The pretty-printer for Scheme syntax

///|
/// [pp_global table k r]
fn scheme_pp_global(table : State, k : Kind, r : Global) -> @lib.Pp raise {
  if is_inline_custom(r) {
    @lib.str(find_custom(r))
  } else {
    @lib.str(pp_global(table, k, r))
  }
}

// Pretty-printing of expressions.

///|
/// [List.hd]
fn[A] scheme_list_hd(l : @list.List[A]) -> A {
  match l {
    More(x, ..) => x
    Empty => abort("List.hd: empty list")
  }
}

///|
/// [pp_expr table env args t]
fn scheme_pp_expr(
  table : State,
  env : Env,
  args : @list.List[@lib.Pp],
  t : MlAst,
) -> @lib.Pp raise {
  let apply = (st : @lib.Pp) => scheme_pp_apply(st, true, args)
  match t {
    MLrel(n) => {
      let id = get_db_name(n, env)
      apply(scheme_pr_id(id))
    }
    MLapp(f, args_) => {
      let stl = args_.map(a => scheme_pp_expr(table, env, @list.List([]), a))
      scheme_pp_expr(table, env, stl + args, f)
    }
    MLlam(_) as a => {
      let (fl, a_) = collect_lams(a)
      let (fl, env_) = push_vars(fl.map(id_of_mlid), env)
      apply(
        scheme_pp_abst(
          scheme_pp_expr(table, env_, @list.List([]), a_),
          fl.rev(),
        ),
      )
    }
    MLletin(id, a1, a2) => {
      let (i, env_) = push_vars(@list.List([id_of_mlid(id)]), env)
      // OCaml evaluates the operands of [++] right to left
      let pp_a2 = scheme_pp_expr(table, env_, @list.List([]), a2)
      let pp_a1 = scheme_pp_expr(table, env, @list.List([]), a1)
      apply(
        @lib.hv(
          0,
          @lib.hov(
            2,
            scheme_paren(
              @lib.str("let ") +
              scheme_paren(
                scheme_paren(
                  scheme_pr_id(scheme_list_hd(i)) + @lib.spc() + pp_a1,
                ),
              ) +
              @lib.spc() +
              @lib.hov(0, pp_a2),
            ),
          ),
        ),
      )
    }
    MLglob(r) => apply(scheme_pp_global(table, Term, r))
    MLcons(_, r, args_) => {
      if !args.is_empty() {
        abort("Scheme.pp_expr: assert (List.is_empty args)")
      }
      // OCaml evaluates the operands of [++] right to left
      let pargs = bk_prlist_with_sep(
        @lib.spc,
        a => scheme_pp_cons_args(table, env, a),
        args_,
      )
      let st = @lib.str("`") +
        scheme_paren(
          scheme_pp_global(table, Cons, r) +
          (if args_.is_empty() { @lib.mt() } else { @lib.spc() }) +
          pargs,
        )
      if is_coinductive(table.get_table(), r) {
        scheme_paren(@lib.str("delay ") + st)
      } else {
        st
      }
    }
    MLtuple(_) => @lib.user_err(@lib.str("Cannot handle tuples in Scheme yet."))
    MLcase(_, _, pv) if !is_regular_match(pv) =>
      @lib.user_err(@lib.str("Cannot handle general patterns in Scheme yet."))
    MLcase(_, t, pv) if is_custom_match(pv) => {
      let mkfun = (tr : MlBranch) => {
        let (ids, _, e) = tr
        if !ids.is_empty() {
          named_lams(ids.rev(), e)
        } else {
          dummy_lams(ast_lift(1, e), 1)
        }
      }
      // OCaml evaluates the operands of [++] right to left
      let pt = scheme_pp_expr(table, env, @list.List([]), t)
      let pbr = bk_prvect(
        tr => scheme_pp_expr(table, env, @list.List([]), mkfun(tr)) + fnl(),
        pv,
      )
      apply(
        scheme_paren(
          @lib.hov(2, @lib.str(find_custom_match(pv)) + fnl() + pbr + pt),
        ),
      )
    }
    MLcase(typ, t, pv) => {
      let e = if !is_coinductive_type(table.get_table(), typ) {
        scheme_pp_expr(table, env, @list.List([]), t)
      } else {
        scheme_paren(
          @lib.str("force") +
          @lib.spc() +
          scheme_pp_expr(table, env, @list.List([]), t),
        )
      }
      apply(
        @lib.v(
          3,
          scheme_paren(
            @lib.str("match ") + e + fnl() + scheme_pp_pat(table, env, pv),
          ),
        ),
      )
    }
    MLfix(i, ids, defs) => {
      let (ids_, env_) = push_vars(@list.List(ids).rev(), env)
      scheme_pp_fix(table, env_, i, (ids_.rev().to_array(), defs), args)
    }
    MLexn(s) =>
      // An [MLexn] may be applied, but I don't really care.
      scheme_paren(@lib.str("error") + @lib.spc() + @lib.qs(s))
    MLdummy(_) => @lib.str("__") // An [MLdummy] may be applied, but I don't really care.
    MLmagic(a) => scheme_pp_expr(table, env, args, a)
    MLaxiom(s) =>
      scheme_paren(
        @lib.str("error \"AXIOM TO BE REALIZED (") +
        @lib.str(s) +
        @lib.str(")\""),
      )
    MLuint(_) =>
      scheme_paren(
        @lib.str("Prelude.error \"EXTRACTION OF UINT NOT IMPLEMENTED\""),
      )
    MLfloat(_) =>
      scheme_paren(
        @lib.str("Prelude.error \"EXTRACTION OF FLOAT NOT IMPLEMENTED\""),
      )
    MLstring(_) =>
      scheme_paren(
        @lib.str("Prelude.error \"EXTRACTION OF STRING NOT IMPLEMENTED\""),
      )
    MLparray(_) =>
      scheme_paren(
        @lib.str("Prelude.error \"EXTRACTION OF PARRAY NOT IMPLEMENTED\""),
      )
  }
}

///|
/// [pp_cons_args table env e]
fn scheme_pp_cons_args(table : State, env : Env, e : MlAst) -> @lib.Pp raise {
  match e {
    MLcons(_, r, args) if is_coinductive(table.get_table(), r) => {
      // OCaml evaluates the operands of [++] right to left
      let pargs = bk_prlist_with_sep(
        @lib.spc,
        a => scheme_pp_cons_args(table, env, a),
        args,
      )
      scheme_paren(
        scheme_pp_global(table, Cons, r) +
        (if args.is_empty() { @lib.mt() } else { @lib.spc() }) +
        pargs,
      )
    }
    e => @lib.str(",") + scheme_pp_expr(table, env, @list.List([]), e)
  }
}

///|
/// [pp_one_pat table env (ids,p,t)]
fn scheme_pp_one_pat(
  table : State,
  env : Env,
  br : MlBranch,
) -> (@lib.Pp, @lib.Pp) raise {
  let (ids, p, t) = br
  let r = match p {
    Pusual(r) => r
    Pcons(r, _) => r // cf. the check [is_regular_match] above
    _ => abort("Scheme.pp_one_pat: assert false")
  }
  let (ids, env_) = push_vars(ids.rev_map(id_of_mlid), env)
  let args = if ids.is_empty() {
    @lib.mt()
  } else {
    @lib.str(" ") + @lib.prlist_with_sep(@lib.spc, scheme_pr_id, ids.rev())
  }
  // OCaml evaluates the components of the pair right to left
  let s2 = scheme_pp_expr(table, env_, @list.List([]), t)
  let s1 = scheme_pp_global(table, Cons, r) + args
  (s1, s2)
}

///|
/// [pp_pat table env pv]
fn scheme_pp_pat(
  table : State,
  env : Env,
  pv : Array[MlBranch],
) -> @lib.Pp raise {
  bk_prvect_with_sep(
    fnl,
    x => {
      let (s1, s2) = scheme_pp_one_pat(table, env, x)
      @lib.hov(
        2,
        @lib.str("((") + s1 + @lib.str(")") + @lib.spc() + s2 + @lib.str(")"),
      )
    },
    pv,
  )
}

///|
/// [pp_fix table env j (ids,bl) args]: names of the functions ([ids]) are
/// already pushed in [env], and passed here just for convenience.
fn scheme_pp_fix(
  table : State,
  env : Env,
  j : Int32,
  fix : (Array[String], Array[MlAst]),
  args : @list.List[@lib.Pp],
) -> @lib.Pp raise {
  let (ids, bl) = fix
  scheme_paren(
    @lib.str("letrec ") +
    @lib.v(
      0,
      scheme_paren(
        bk_prvect_with_sep(
          fnl,
          (fiti : (String, MlAst)) => {
            let (fi, ti) = fiti
            scheme_paren(
              scheme_pr_id(fi) +
              @lib.spc() +
              scheme_pp_expr(table, env, @list.List([]), ti),
            )
          },
          ids.mapi((i, id) => (id, bl[i])),
        ),
      ) +
      fnl() +
      @lib.hov(2, scheme_pp_apply(scheme_pr_id(ids[j]), true, args)),
    ),
  )
}

// Pretty-printing of a declaration.

///|
/// [pp_decl table d]
fn scheme_pp_decl(table : State, d : MlDecl) -> @lib.Pp raise {
  match d {
    Dind(_) => @lib.mt()
    Dtype(_) => @lib.mt()
    Dfix(rv, defs, _) => {
      let names = rv.map(r => {
        if is_inline_custom(r) {
          @lib.mt()
        } else {
          scheme_pp_global(table, Term, r)
        }
      })
      bk_prvecti(
        (i, r) => {
          let void_ = is_inline_custom(r) ||
            (!is_custom(r) && defs[i] is MLexn("UNUSED"))
          if void_ {
            @lib.mt()
          } else {
            @lib.hov(
              2,
              scheme_paren(
                @lib.str("define ") +
                names[i] +
                @lib.spc() +
                (if is_custom(r) {
                  @lib.str(find_custom(r))
                } else {
                  scheme_pp_expr(
                    table,
                    empty_env(table),
                    @list.List([]),
                    defs[i],
                  )
                }),
              ) +
              fnl(),
            ) +
            fnl()
          }
        },
        rv,
      )
    }
    Dterm(r, a, _) =>
      if is_inline_custom(r) {
        @lib.mt()
      } else {
        // OCaml evaluates the operands of [++] right to left
        let body = if is_custom(r) {
          @lib.str(find_custom(r))
        } else {
          scheme_pp_expr(table, empty_env(table), @list.List([]), a)
        }
        @lib.hov(
          2,
          scheme_paren(
            @lib.str("define ") +
            scheme_pp_global(table, Term, r) +
            @lib.spc() +
            body,
          ),
        ) +
        fnl2()
      }
  }
}

///|
/// [pp_structure_elem table (l,e)]
fn scheme_pp_structure_elem(
  table : State,
  e : (String, MlStructureElem),
) -> @lib.Pp raise {
  match e {
    (_, SEdecl(d)) => scheme_pp_decl(table, d)
    (_, SEmodule(m)) => scheme_pp_module_expr(table, m.ml_mod_expr)
    (_, SEmodtype(_)) => @lib.mt() // for the moment we simply discard module type
  }
}

///|
/// [pp_module_expr table me]
fn scheme_pp_module_expr(table : State, me : MlModuleExpr) -> @lib.Pp raise {
  match me {
    MEstruct(_, sel) =>
      bk_prlist_strict(e => scheme_pp_structure_elem(table, e), sel)
    MEfunctor(_) => @lib.mt() // for the moment we simply discard unapplied functors
    MEident(_) | MEapply(_) => abort("Scheme.pp_module_expr: assert false") // should be expanded in extract_env
  }
}

///|
/// [pp_struct table s]
fn scheme_pp_struct(table : State, s : MlStructure) -> @lib.Pp raise {
  let pp_sel = (x : (@kernel.ModPath, MlModuleStructure)) => {
    let (mp, sel) = x
    table.with_visibility(mp, @list.List([]), table => {
      bk_prlist_strict(e => scheme_pp_structure_elem(table, e), sel)
    })
  }
  bk_prlist_strict(pp_sel, s)
}

///|
/// [file_naming state mp]
fn scheme_file_naming(state : State, mp : @kernel.DirPath) -> String {
  file_of_modfile(state.get_table(), mp)
}

///|
/// [unquote s]
fn scheme_unquote(s : String) -> String {
  scheme_map_quote(s)
}

///|
/// [scheme_descr]
pub let scheme_descr : LanguageDescr[State] = {
  keywords: scheme_keywords,
  file_suffix: ".scm",
  file_naming: (s, mp) => scheme_file_naming(s, mp),
  preamble: (t, n, c, u, usf) => scheme_preamble(t, n, c, u, usf),
  pp_struct: (t, s) => scheme_pp_struct(t, s),
  sig_suffix: None,
  sig_preamble: (_, _, _, _, _) => @lib.mt(),
  pp_sig: (_, _) => @lib.mt(),
  pp_decl: (t, d) => scheme_pp_decl(t, d),
  unquote: scheme_unquote,
  upper_types: false,
  char_type: None,
  string_type: None,
  modular: false,
  id_of_filename: _ => "Main",
}
