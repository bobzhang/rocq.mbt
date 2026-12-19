// Port of plugins/extraction/haskell.ml (+ haskell.mli): production of
// Haskell syntax.
//
// Deviations:
// - Every top-level item is prefixed with [haskell_] (naming convention of
//   the package, see miniml.mbt), except [haskell_descr].
// - The printers raise (the errors of [Common.pp_global], [user_err]);
//   [find_custom]'s [Not_found] (never raised after [is_custom] /
//   [is_inline_custom]) propagates as [@clib.NotFound], and the
//   [Not_found] of [find_type_custom] is caught as upstream; [assert
//   false], [assert] and the partial [List.hd] / [List.nth] (on a negative
//   index) abort.
// - Evaluation order. Where OCaml evaluates the operands of [++] (and the
//   components of a pair) right to left and several of them have effects
//   (the renaming tables and the visible environment updated by
//   [pp_global], warnings, errors), the right ones are computed first.
// - [String.uncapitalize_ascii] / [String.capitalize_ascii] are Table's
//   [tbl_uncapitalize_ascii] / [tbl_capitalize_ascii]; [Id.of_string] of
//   [id_of_filename] checks the identifier with
//   [Unicode.ident_refutation].
// - The list/array combinators of [Pp] are the error-polymorphic [bk_*]
//   of pp_raise.mbt.

// Haskell renaming issues.

///|
/// [pr_lower_id id]
fn haskell_pr_lower_id(id : String) -> @lib.Pp {
  @lib.str(tbl_uncapitalize_ascii(id))
}

///|
/// [pr_upper_id id]
fn haskell_pr_upper_id(id : String) -> @lib.Pp {
  @lib.str(tbl_capitalize_ascii(id))
}

///|
/// [keywords]
let haskell_keywords : @sorted_set.SortedSet[String] = @sorted_set.SortedSet([
  "Any", "case", "class", "data", "default", "deriving", "do", "else", "family",
  "forall", "foreign", "if", "import", "in", "infix", "infixl", "infixr", "instance",
  "let", "mdo", "module", "newtype", "of", "proc", "rec", "then", "type", "where",
  "_", "__", "as", "qualified", "hiding", "unit", "unsafeCoerce",
])

///|
/// [pp_comment s]
fn haskell_pp_comment(s : @lib.Pp) -> @lib.Pp {
  @lib.str("-- ") + s + fnl()
}

///|
/// [pp_bracket_comment s]
fn haskell_pp_bracket_comment(s : @lib.Pp) -> @lib.Pp {
  @lib.str("{- ") + @lib.hov(0, s) + @lib.str(" -}")
}

// Note: do not shorten [str "foo" ++ fnl ()] into [str "foo\n"], the '\n'
// character interacts badly with the Format boxing mechanism

///|
/// [preamble table mod_name comment used_modules usf]
fn haskell_preamble(
  table : State,
  mod_name : String,
  comment : @lib.Pp?,
  used_modules : @sorted_set.SortedSet[@kernel.DirPath],
  usf : UnsafeNeeds,
) -> @lib.Pp {
  let pp_import = (dp : @kernel.DirPath) => {
    @lib.str("import qualified " + string_of_modfile(table.get_table(), dp)) +
    fnl()
  }
  (if !(usf.magic || usf.tunknown) {
    @lib.mt()
  } else {
    @lib.str("{-# OPTIONS_GHC -cpp -XMagicHash #-}") +
    fnl() +
    @lib.str("{- For Hugs, use the option -F\"cpp -P -traditional\" -}") +
    fnl2()
  }) +
  (match comment {
    None => @lib.mt()
    Some(com) => haskell_pp_bracket_comment(com) + fnl2()
  }) +
  @lib.str("module ") +
  haskell_pr_upper_id(mod_name) +
  @lib.str(" where") +
  fnl2() +
  @lib.str("import qualified Prelude") +
  fnl() +
  @lib.prlist(pp_import, @list.List(used_modules.to_array())) +
  fnl() +
  (if !(usf.magic || usf.tunknown) {
    @lib.mt()
  } else {
    @lib.str("#ifdef __GLASGOW_HASKELL__") +
    fnl() +
    @lib.str("import qualified GHC.Base") +
    fnl() +
    @lib.str("#if __GLASGOW_HASKELL__ >= 900") +
    fnl() +
    @lib.str("import qualified GHC.Exts") +
    fnl() +
    @lib.str("#endif") +
    fnl() +
    @lib.str("#else") +
    fnl() +
    @lib.str("-- HUGS") +
    fnl() +
    @lib.str("import qualified IOExts") +
    fnl() +
    @lib.str("#endif") +
    fnl2()
  }) +
  (if !usf.magic {
    @lib.mt()
  } else {
    @lib.str("#ifdef __GLASGOW_HASKELL__") +
    fnl() +
    @lib.str("unsafeCoerce :: a -> b") +
    fnl() +
    @lib.str("#if __GLASGOW_HASKELL__ >= 900") +
    fnl() +
    @lib.str("unsafeCoerce = GHC.Exts.unsafeCoerce#") +
    fnl() +
    @lib.str("#else") +
    fnl() +
    @lib.str("unsafeCoerce = GHC.Base.unsafeCoerce#") +
    fnl() +
    @lib.str("#endif") +
    fnl() +
    @lib.str("#else") +
    fnl() +
    @lib.str("-- HUGS") +
    fnl() +
    @lib.str("unsafeCoerce :: a -> b") +
    fnl() +
    @lib.str("unsafeCoerce = IOExts.unsafeCoerce") +
    fnl() +
    @lib.str("#endif") +
    fnl2()
  }) +
  (if !usf.tunknown {
    @lib.mt()
  } else {
    @lib.str("#ifdef __GLASGOW_HASKELL__") +
    fnl() +
    @lib.str("type Any = GHC.Base.Any") +
    fnl() +
    @lib.str("#else") +
    fnl() +
    @lib.str("-- HUGS") +
    fnl() +
    @lib.str("type Any = ()") +
    fnl() +
    @lib.str("#endif") +
    fnl2()
  }) +
  (if !usf.mldummy {
    @lib.mt()
  } else {
    @lib.str("__ :: any") +
    fnl() +
    @lib.str("__ = Prelude.error \"Logical or arity value used\"") +
    fnl2()
  })
}

///|
/// [pp_abst l]
fn haskell_pp_abst(l : @list.List[String]) -> @lib.Pp {
  match l {
    Empty => @lib.mt()
    l =>
      @lib.str("\\") +
      @lib.prlist_with_sep(() => @lib.str(" "), @lib.str, l) +
      @lib.str(" ->") +
      @lib.spc()
  }
}

// The pretty-printer for haskell syntax

///|
/// [pp_global table k r]
fn haskell_pp_global(table : State, k : Kind, r : Global) -> @lib.Pp raise {
  if is_inline_custom(r) {
    @lib.str(find_custom(r))
  } else {
    @lib.str(pp_global(table, k, r))
  }
}

///|
/// [List.hd]
fn[A] haskell_list_hd(l : @list.List[A]) -> A {
  match l {
    More(x, ..) => x
    Empty => abort("List.hd: empty list")
  }
}

///|
/// [List.nth l i] ([None] for [Failure _]).
fn[A] haskell_list_nth_opt(l : @list.List[A], i : Int32) -> A? {
  if i < 0 {
    abort("List.nth: invalid argument")
  }
  l.nth(i)
}

// Pretty-printing of types. [par] is a boolean indicating whether
// parentheses are needed or not.

///|
/// [pp_type table par vl t]
fn haskell_pp_type(
  table : State,
  par : Bool,
  vl : @list.List[String],
  t : MlType,
) -> @lib.Pp raise {
  @lib.hov(0, haskell_pp_type_rec(table, vl, par, t))
}

///|
/// The [pp_rec] of [pp_type].
fn haskell_pp_type_rec(
  table : State,
  vl : @list.List[String],
  par : Bool,
  t : MlType,
) -> @lib.Pp raise {
  match t {
    Tmeta(_) | TvarPrime(_) => abort("Haskell.pp_type: assert false")
    Tvar(i) =>
      match haskell_list_nth_opt(vl, i - 1) {
        Some(id) => @lib.str(id)
        None => @lib.str("a") + @lib.int(i)
      }
    Tglob(r, Empty) => haskell_pp_global(table, Type, r)
    Tglob(gr, l) if !keep_singleton() &&
      @library.check_ref(sig_type_name, gr.glob) =>
      haskell_pp_type(table, true, vl, haskell_list_hd(l))
    Tglob(r, l) => {
      // OCaml evaluates the operands of [++] right to left
      let pl = bk_prlist_with_sep(
        @lib.spc,
        t => haskell_pp_type(table, true, vl, t),
        l,
      )
      pp_par(par, haskell_pp_global(table, Type, r) + @lib.spc() + pl)
    }
    Tarr(t1, t2) => {
      // OCaml evaluates the operands of [++] right to left
      let p2 = haskell_pp_type_rec(table, vl, false, t2)
      let p1 = haskell_pp_type_rec(table, vl, true, t1)
      pp_par(par, p1 + @lib.spc() + @lib.str("->") + @lib.spc() + p2)
    }
    Tdummy(_) => @lib.str("()")
    Tunknown => @lib.str("Any")
    Taxiom => @lib.str("() -- AXIOM TO BE REALIZED") + fnl()
  }
}

// Pretty-printing of expressions. [par] indicates whether parentheses are
// needed or not. [env] is the list of names for the de Bruijn variables.
// [args] is the list of collected arguments (already pretty-printed).

///|
/// [expr_needs_par]
fn haskell_expr_needs_par(t : MlAst) -> Bool {
  match t {
    MLlam(_) => true
    MLcase(_) => false // now that we use the case ... of { ... } syntax
    _ => false
  }
}

///|
/// [pp_expr table par env args t]
fn haskell_pp_expr(
  table : State,
  par : Bool,
  env : Env,
  args : @list.List[@lib.Pp],
  t : MlAst,
) -> @lib.Pp raise {
  let apply = (st : @lib.Pp) => pp_apply(st, par, args)
  let apply2 = (st : @lib.Pp) => pp_apply2(st, par, args)
  let nil : @list.List[@lib.Pp] = @list.List([])
  match t {
    MLrel(n) => {
      let id = get_db_name(n, env)
      // Try to survive to the occurrence of a Dummy rel.
      // TODO: we should get rid of this hack (cf. BZ#592)
      let id = if id == dummy_name { "__" } else { id }
      apply(@lib.str(id))
    }
    MLapp(f, args_) => {
      let stl = args_.map(a => haskell_pp_expr(table, true, env, nil, a))
      haskell_pp_expr(table, par, env, stl + args, f)
    }
    MLlam(_) as a => {
      let (fl, a_) = collect_lams(a)
      let (fl, env_) = push_vars(fl.map(id_of_mlid), env)
      let st = haskell_pp_abst(fl.rev()) +
        haskell_pp_expr(table, false, env_, nil, a_)
      apply2(st)
    }
    MLletin(id, a1, a2) => {
      let (i, env_) = push_vars(@list.List([id_of_mlid(id)]), env)
      let pp_id = @lib.str(haskell_list_hd(i))
      let pp_a1 = haskell_pp_expr(table, false, env, nil, a1)
      let pp_a2 = haskell_pp_expr(
        table,
        !par && haskell_expr_needs_par(a2),
        env_,
        nil,
        a2,
      )
      let pp_def = @lib.str("let {") +
        @lib.cut() +
        @lib.hov(1, pp_id + @lib.str(" = ") + pp_a1 + @lib.str("}"))
      apply2(
        @lib.hv(
          0,
          @lib.hv(0, @lib.hv(1, pp_def) + @lib.spc() + @lib.str("in")) +
          @lib.spc() +
          @lib.hov(0, pp_a2),
        ),
      )
    }
    MLglob(r) => apply(haskell_pp_global(table, Term, r))
    MLcons(_, r, a) as c => {
      if !args.is_empty() {
        abort("Haskell.pp_expr: assert (List.is_empty args)")
      }
      if is_native_char(c) {
        pp_native_char(c)
      } else if is_native_string(c) {
        pp_native_string(c)
      } else {
        match a {
          Empty => haskell_pp_global(table, Cons, r)
          More(a, tail=Empty) => {
            // OCaml evaluates the operands of [++] right to left
            let pa = haskell_pp_expr(table, true, env, nil, a)
            pp_par(par, haskell_pp_global(table, Cons, r) + @lib.spc() + pa)
          }
          _ => {
            // OCaml evaluates the operands of [++] right to left
            let pa = bk_prlist_with_sep(
              @lib.spc,
              x => haskell_pp_expr(table, true, env, nil, x),
              a,
            )
            pp_par(par, haskell_pp_global(table, Cons, r) + @lib.spc() + pa)
          }
        }
      }
    }
    MLtuple(l) => {
      if !args.is_empty() {
        abort("Haskell.pp_expr: assert (List.is_empty args)")
      }
      pp_boxed_tuple(x => haskell_pp_expr(table, true, env, nil, x), l)
    }
    MLcase(_, t, pv) if is_custom_match(pv) => {
      if !is_regular_match(pv) {
        @lib.user_err(
          @lib.str("Cannot mix yet user-given match and general patterns."),
        )
      }
      let mkfun = (tr : MlBranch) => {
        let (ids, _, e) = tr
        if !ids.is_empty() {
          named_lams(ids.rev(), e)
        } else {
          dummy_lams(ast_lift(1, e), 1)
        }
      }
      let pp_branch = (tr : MlBranch) => {
        haskell_pp_expr(table, true, env, nil, mkfun(tr)) + fnl()
      }
      // OCaml evaluates the operands of [++] right to left
      let pt = haskell_pp_expr(table, true, env, nil, t)
      let pbr = bk_prvect(pp_branch, pv)
      let inner = @lib.str(find_custom_match(pv)) + fnl() + pbr + pt
      apply2(@lib.hov(2, inner))
    }
    MLcase(_, t, pv) => {
      // OCaml evaluates the operands of [++] right to left
      let ppv = haskell_pp_pat(table, env, pv)
      apply2(
        @lib.v(
          0,
          @lib.str("case ") +
          haskell_pp_expr(table, false, env, nil, t) +
          @lib.str(" of {") +
          fnl() +
          ppv,
        ),
      )
    }
    MLfix(i, ids, defs) => {
      let (ids_, env_) = push_vars(@list.List(ids).rev(), env)
      haskell_pp_fix(table, par, env_, i, (ids_.rev().to_array(), defs), args)
    }
    MLexn(s) =>
      // An [MLexn] may be applied, but I don't really care.
      pp_par(par, @lib.str("Prelude.error") + @lib.spc() + @lib.qs(s))
    MLdummy(k) =>
      // An [MLdummy] may be applied, but I don't really care.
      match msg_of_implicit(k) {
        "" => @lib.str("__")
        s =>
          @lib.str("__") + @lib.spc() + haskell_pp_bracket_comment(@lib.str(s))
      }
    MLmagic(a) =>
      pp_apply(
        @lib.str("unsafeCoerce"),
        par,
        args.prepend(haskell_pp_expr(table, true, env, nil, a)),
      )
    MLaxiom(s) =>
      pp_par(
        par,
        @lib.str("Prelude.error \"AXIOM TO BE REALIZED (") +
        @lib.str(s) +
        @lib.str(")\""),
      )
    MLuint(_) =>
      pp_par(
        par,
        @lib.str("Prelude.error \"EXTRACTION OF UINT NOT IMPLEMENTED\""),
      )
    MLfloat(_) =>
      pp_par(
        par,
        @lib.str("Prelude.error \"EXTRACTION OF FLOAT NOT IMPLEMENTED\""),
      )
    MLstring(_) =>
      pp_par(
        par,
        @lib.str("Prelude.error \"EXTRACTION OF STRING NOT IMPLEMENTED\""),
      )
    MLparray(_) =>
      pp_par(
        par,
        @lib.str("Prelude.error \"EXTRACTION OF ARRAY NOT IMPLEMENTED\""),
      )
  }
}

///|
/// [pp_cons_pat table par r ppl]
fn haskell_pp_cons_pat(
  table : State,
  par : Bool,
  r : Global,
  ppl : @list.List[@lib.Pp],
) -> @lib.Pp raise {
  pp_par(
    par,
    haskell_pp_global(table, Cons, r) +
    space_if(!ppl.is_empty()) +
    @lib.prlist_with_sep(@lib.spc, x => x, ppl),
  )
}

///|
/// [pp_gen_pat table par ids env p]
fn haskell_pp_gen_pat(
  table : State,
  par : Bool,
  ids : @list.List[String],
  env : Env,
  p : MlPattern,
) -> @lib.Pp raise {
  match p {
    Pcons(r, l) =>
      haskell_pp_cons_pat(
        table,
        par,
        r,
        l.map(p => haskell_pp_gen_pat(table, true, ids, env, p)),
      )
    Pusual(r) => haskell_pp_cons_pat(table, par, r, ids.map(@lib.str))
    Ptuple(l) =>
      pp_boxed_tuple(p => haskell_pp_gen_pat(table, false, ids, env, p), l)
    Pwild => @lib.str("_")
    Prel(n) => @lib.str(get_db_name(n, env))
  }
}

///|
/// [pp_one_pat table env (ids,p,t)]
fn haskell_pp_one_pat(table : State, env : Env, br : MlBranch) -> @lib.Pp raise {
  let (ids, p, t) = br
  let (ids_, env_) = push_vars(ids.rev_map(id_of_mlid), env)
  // OCaml evaluates the operands of [++] right to left
  let pt = haskell_pp_expr(
    table,
    haskell_expr_needs_par(t),
    env_,
    @list.List([]),
    t,
  )
  let pp = haskell_pp_gen_pat(table, false, ids_.rev(), env_, p)
  @lib.hov(2, @lib.str(" ") + pp + @lib.str(" ->") + @lib.spc() + pt)
}

///|
/// [pp_pat table env pv]
fn haskell_pp_pat(
  table : State,
  env : Env,
  pv : Array[MlBranch],
) -> @lib.Pp raise {
  bk_prvecti(
    (i, _) => {
      haskell_pp_one_pat(table, env, pv[i]) +
      (if i == pv.length() - 1 { @lib.str("}") } else { @lib.str(";") + fnl() })
    },
    pv,
  )
}

///|
/// [pp_fix table par env i (ids,bl) args]: names of the functions ([ids])
/// are already pushed in [env], and passed here just for convenience.
fn haskell_pp_fix(
  table : State,
  par : Bool,
  env : Env,
  i : Int32,
  fix : (Array[String], Array[MlAst]),
  args : @list.List[@lib.Pp],
) -> @lib.Pp raise {
  let (ids, bl) = fix
  pp_par(
    par,
    @lib.v(
      0,
      @lib.v(
        1,
        @lib.str("let {") +
        fnl() +
        bk_prvect_with_sep(
          () => @lib.str(";") + fnl(),
          (fiti : (String, MlAst)) => {
            let (fi, ti) = fiti
            haskell_pp_function(table, env, @lib.str(fi), ti)
          },
          ids.mapi((k, a) => (a, bl[k])),
        ) +
        @lib.str("}"),
      ) +
      fnl() +
      @lib.str("in ") +
      pp_apply(@lib.str(ids[i]), false, args),
    ),
  )
}

///|
/// [pp_function table env f t]
fn haskell_pp_function(
  table : State,
  env : Env,
  f : @lib.Pp,
  t : MlAst,
) -> @lib.Pp raise {
  let (bl, t_) = collect_lams(t)
  let (bl, env_) = push_vars(bl.map(id_of_mlid), env)
  f +
  pr_binding(bl.rev()) +
  @lib.str(" =") +
  fnl() +
  @lib.str("  ") +
  @lib.hov(2, haskell_pp_expr(table, false, env_, @list.List([]), t_))
}

// Pretty-printing of inductive types declaration.

///|
/// [pp_logical_ind packet]
fn haskell_pp_logical_ind(packet : MlIndPacket) -> @lib.Pp {
  haskell_pp_bracket_comment(
    @lib.str(packet.ip_typename) +
    @lib.str(" : logical inductive") +
    fnl() +
    @lib.str("with constructors : ") +
    @lib.prvect_with_sep(@lib.spc, @lib.str, packet.ip_consnames),
  )
}

///|
/// [pp_singleton table packet]
fn haskell_pp_singleton(table : State, packet : MlIndPacket) -> @lib.Pp raise {
  let name = haskell_pp_global(table, Type, packet.ip_typename_ref)
  let l = rename_tvars(haskell_keywords, packet.ip_vars)
  @lib.hov(
    2,
    @lib.str("type ") +
    name +
    @lib.spc() +
    @lib.prlist_with_sep(@lib.spc, @lib.str, l) +
    (if !l.is_empty() { @lib.str(" ") } else { @lib.mt() }) +
    @lib.str("=") +
    @lib.spc() +
    haskell_pp_type(table, false, l, haskell_list_hd(packet.ip_types[0])) +
    fnl() +
    haskell_pp_comment(
      @lib.str("singleton inductive, whose constructor was ") +
      @lib.str(packet.ip_consnames[0]),
    ),
  )
}

///|
/// [pp_one_ind table p pl cv]
fn haskell_pp_one_ind(
  table : State,
  p : MlIndPacket,
  pl : @list.List[String],
  cv : Array[@list.List[MlType]],
) -> @lib.Pp raise {
  let pl = rename_tvars(haskell_keywords, pl)
  let pp_constructor = (rl : (Global, @list.List[MlType])) => {
    let (r, l) = rl
    // OCaml evaluates the operands of [++] right to left
    let pargs = match l {
      Empty => @lib.mt()
      _ =>
        @lib.str(" ") +
        bk_prlist_with_sep(
          () => @lib.str(" "),
          t => haskell_pp_type(table, true, pl, t),
          l,
        )
    }
    haskell_pp_global(table, Cons, r) + pargs
  }
  // OCaml evaluates the operands of [++] right to left
  let pcons = if cv.is_empty() {
    @lib.str(" () -- empty inductive")
  } else {
    fnl() +
    @lib.str(" ") +
    @lib.v(
      0,
      @lib.str("  ") +
      bk_prvect_with_sep(
        () => fnl() + @lib.str("| "),
        pp_constructor,
        cv.mapi((i, c) => (p.ip_consnames_ref[i], c)),
      ),
    )
  }
  @lib.str(if cv.is_empty() { "type " } else { "data " }) +
  haskell_pp_global(table, Type, p.ip_typename_ref) +
  @lib.prlist_strict(id => @lib.str(" ") + haskell_pr_lower_id(id), pl) +
  @lib.str(" =") +
  pcons
}

///|
/// [pp_ind table first i ind]
fn haskell_pp_ind(
  table : State,
  first : Bool,
  i : Int32,
  ind : MlInd,
) -> @lib.Pp raise {
  if i >= ind.ind_packets.length() {
    if first {
      @lib.mt()
    } else {
      fnl()
    }
  } else {
    let p = ind.ind_packets[i]
    let ip = p.ip_typename_ref
    if is_custom(ip) {
      haskell_pp_ind(table, first, i + 1, ind)
    } else if p.ip_logical {
      // OCaml evaluates the operands of [++] right to left
      let rest = haskell_pp_ind(table, first, i + 1, ind)
      haskell_pp_logical_ind(p) + rest
    } else {
      // OCaml evaluates the operands of [++] right to left
      let rest = haskell_pp_ind(table, false, i + 1, ind)
      haskell_pp_one_ind(table, p, p.ip_vars, p.ip_types) + fnl() + rest
    }
  }
}

// Pretty-printing of a declaration.

///|
/// [pp_decl table d]
fn haskell_pp_decl(table : State, d : MlDecl) -> @lib.Pp raise {
  match d {
    Dind(i) if i.ind_kind is Singleton =>
      haskell_pp_singleton(table, i.ind_packets[0]) + fnl()
    Dind(i) => @lib.hov(0, haskell_pp_ind(table, true, 0, i))
    Dtype(r, l, t) =>
      if is_inline_custom(r) {
        @lib.mt()
      } else {
        let l = rename_tvars(haskell_keywords, l)
        let st = match (Some(find_type_custom(r)) catch { _ => None }) {
          Some((ids, s)) =>
            @lib.prlist(id => @lib.str(id + " "), ids) +
            @lib.str("=") +
            @lib.spc() +
            @lib.str(s)
          None =>
            @lib.prlist(id => @lib.str(id) + @lib.str(" "), l) +
            (if t is Taxiom {
              @lib.str("= () -- AXIOM TO BE REALIZED") + fnl()
            } else {
              @lib.str("=") + @lib.spc() + haskell_pp_type(table, false, l, t)
            })
        }
        @lib.hov(
          2,
          @lib.str("type ") +
          haskell_pp_global(table, Type, r) +
          @lib.spc() +
          st,
        ) +
        fnl2()
      }
    Dfix(rv, defs, typs) => {
      let names = rv.map(r => {
        if is_inline_custom(r) {
          @lib.mt()
        } else {
          haskell_pp_global(table, Term, r)
        }
      })
      bk_prvecti(
        (i, r) => {
          let void_ = is_inline_custom(r) ||
            (!is_custom(r) && defs[i] is MLexn("UNUSED"))
          if void_ {
            @lib.mt()
          } else {
            // OCaml evaluates the operands of [++] right to left
            let def = if is_custom(r) {
              names[i] + @lib.str(" = ") + @lib.str(find_custom(r))
            } else {
              haskell_pp_function(table, empty_env(table), names[i], defs[i])
            }
            @lib.hov(
              2,
              names[i] +
              @lib.str(" :: ") +
              haskell_pp_type(table, false, @list.List([]), typs[i]),
            ) +
            fnl() +
            def +
            fnl2()
          }
        },
        rv,
      )
    }
    Dterm(r, a, t) =>
      if is_inline_custom(r) {
        @lib.mt()
      } else {
        let e = haskell_pp_global(table, Term, r)
        // OCaml evaluates the operands of [++] right to left
        let def = if is_custom(r) {
          @lib.hov(0, e + @lib.str(" = ") + @lib.str(find_custom(r)) + fnl2())
        } else {
          @lib.hov(
            0,
            haskell_pp_function(table, empty_env(table), e, a) + fnl2(),
          )
        }
        @lib.hov(
          2,
          e +
          @lib.str(" :: ") +
          haskell_pp_type(table, false, @list.List([]), t),
        ) +
        fnl() +
        def
      }
  }
}

///|
/// [pp_structure_elem table (l,e)]
fn haskell_pp_structure_elem(
  table : State,
  e : (String, MlStructureElem),
) -> @lib.Pp raise {
  match e {
    (_, SEdecl(d)) => haskell_pp_decl(table, d)
    (_, SEmodule(m)) => haskell_pp_module_expr(table, m.ml_mod_expr)
    (_, SEmodtype(_)) => @lib.mt() // for the moment we simply discard module type
  }
}

///|
/// [pp_module_expr table me]
fn haskell_pp_module_expr(table : State, me : MlModuleExpr) -> @lib.Pp raise {
  match me {
    MEstruct(_, sel) =>
      bk_prlist_strict(e => haskell_pp_structure_elem(table, e), sel)
    MEfunctor(_) => @lib.mt() // for the moment we simply discard unapplied functors
    MEident(_) | MEapply(_) => abort("Haskell.pp_module_expr: assert false") // should be expanded in extract_env
  }
}

///|
/// [pp_struct table s]
fn haskell_pp_struct(table : State, s : MlStructure) -> @lib.Pp raise {
  let pp_sel = (x : (@kernel.ModPath, MlModuleStructure)) => {
    let (mp, sel) = x
    table.with_visibility(mp, @list.List([]), table => {
      bk_prlist_strict(e => haskell_pp_structure_elem(table, e), sel)
    })
  }
  bk_prlist_strict(pp_sel, s)
}

///|
/// [file_naming state mp]
fn haskell_file_naming(state : State, mp : @kernel.DirPath) -> String {
  file_of_modfile(state.get_table(), mp)
}

///|
/// [id_of_filename f]
fn haskell_id_of_filename(f : String) -> String raise {
  match @clib.Unicode::ident_refutation(f) {
    None => f
    Some(_) =>
      // [Id.of_string] raised a [UserError]
      @lib.user_err(
        @lib.str("Extraction: provided filename is not a valid identifier"),
      )
  }
}

///|
/// [haskell_descr]
pub let haskell_descr : LanguageDescr[State] = {
  keywords: haskell_keywords,
  file_suffix: ".hs",
  file_naming: (s, mp) => haskell_file_naming(s, mp),
  preamble: (t, n, c, u, usf) => haskell_preamble(t, n, c, u, usf),
  pp_struct: (t, s) => haskell_pp_struct(t, s),
  sig_suffix: None,
  sig_preamble: (_, _, _, _, _) => @lib.mt(),
  pp_sig: (_, _) => @lib.mt(),
  pp_decl: (t, d) => haskell_pp_decl(t, d),
  unquote: s => s,
  upper_types: true,
  char_type: Some("Prelude.Char"),
  string_type: Some("Prelude.String"),
  modular: true,
  id_of_filename: f => haskell_id_of_filename(f),
}
