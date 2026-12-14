// Port of plugins/ssr/ssrprinters.ml (+ ssrprinters.mli): printers of the
// ssreflect abstract syntax (hypotheses, occurrence and clear switches,
// simplification flags, intro patterns, terms) and the debug flag
// "ssreflect".
//
// Deviations:
// - Printers raise (the term printers externalise and call hooks, which
//   may raise): [pr_list] (= [Pp.prlist_with_sep]) is error-polymorphic and
//   applies its element printer from left to right, then builds the same
//   document as [Pp.prlist_with_sep]. The printers of terms
//   ([pr_term], [pr_ast_closure_term], [pr_view2], [pr_ipat], [pr_ipats],
//   [pr_iorpat], [prl_constr_expr], [prl_glob_constr]) raise.
// - [pp_concat hd ?sep l] takes its optional argument last
//   ([pp_concat(hd, l, sep?)]).
// - [pr_guarded]'s argument [guard] is [guard_] ([guard] is a MoonBit
//   keyword) and reads the printed string as an [Array[Char]] (the guards
//   only test ASCII characters, so this is equivalent to OCaml's byte
//   indexing); the document is printed with [Pp.string_of_ppcmds] for
//   OCaml's [Format.str_formatter].
// - [Id.print id] is [Pp.str id] (identifiers are strings).
// - [let debug_ssr = CDebug.create ~name:"ssreflect" ()] is a registering
//   top-level [let] (see init_order.mbt); its type is [@lib.CDebugT] (the
//   message is a thunk, OCaml's [unit -> Pp.t]).

///|
/// [pr_spc ()]
pub fn pr_spc() -> @lib.Pp {
  @lib.str(" ")
}

///|
/// [pr_bar ()]
pub fn pr_bar() -> @lib.Pp {
  @lib.cut() + @lib.str("|")
}

///|
/// [pr_list] (= [Pp.prlist_with_sep])
pub fn[A] pr_list(
  sep : () -> @lib.Pp,
  pr : (A) -> @lib.Pp raise?,
  l : @list.List[A],
) -> @lib.Pp raise? {
  let pps = []
  for x in l {
    pps.push(pr(x))
  }
  @lib.prlist_with_sep(sep, x => x, @list.List(pps[:]))
}

///|
/// [pp_concat hd ?(sep=str", ") l]: [hd] followed by the elements of [l]
/// separated by [sep] ([hd] alone if [l] is empty).
pub fn pp_concat(
  hd : @lib.Pp,
  l : @list.List[@lib.Pp],
  sep~ : @lib.Pp = @lib.str(", "),
) -> @lib.Pp {
  match l {
    Empty => hd
    More(x, tail=xs) => hd + xs.fold(init=x, (acc, x) => acc + sep + x)
  }
}

// Term printing utilities functions for deciding bracketing.

///|
/// [pr_paren prx x]
fn[A] ssrp_pr_paren(prx : (A) -> @lib.Pp raise, x : A) -> @lib.Pp raise {
  @lib.hov(1, @lib.str("(") + prx(x) + @lib.str(")"))
}

///|
/// [skip_wschars s i] (string lexing utilities)
fn ssrp_skip_wschars(s : Array[Char], i : Int32) -> Int32 {
  let mut i = i
  while s[i] >= '\n' && s[i] <= ' ' {
    i = i + 1
  }
  i
}

///|
/// [guard_term kind s i]: we also guard characters that might interfere
/// with the ssreflect tactic syntax.
fn ssrp_guard_term(kind : SsrTermKind, s : Array[Char], i : Int32) -> Bool {
  match s[i] {
    '(' => false
    '{' | '/' | '=' => true
    _ => kind == @ssrmatching.InParens
  }
}

///|
/// [pr_guarded guard prc c] ([guard] is [guard_]): we also guard characters
/// that might interfere with the ssreflect tactic syntax; [guard s i] tells
/// whether the printed [c] (followed by ["$"]) needs brackets, [i] being
/// the position of its first non-blank character.
pub fn[A] pr_guarded(
  guard_ : (Array[Char], Int32) -> Bool,
  prc : (A) -> @lib.Pp raise,
  c : A,
) -> @lib.Pp raise {
  let s = (@lib.string_of_ppcmds(prc(c)) + "$").to_array()
  if guard_(s, ssrp_skip_wschars(s, 0)) {
    ssrp_pr_paren(prc, c)
  } else {
    prc(c)
  }
}

///|
/// [prl_constr_expr c] ([with_global_env_evm pr_lconstr_expr])
pub fn prl_constr_expr(c : @interp.ConstrExpr) -> @lib.Pp raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  @printing.pr_lconstr_expr(flags=@printing.current_flags(), env, sigma, c)
}

///|
/// [pr_glob_constr] ([with_global_env_evm Printer.pr_glob_constr_env])
fn ssrp_pr_glob_constr(c : @lib.DAst[@pretyping.GlobConstrR]) -> @lib.Pp raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  @printing.pr_glob_constr_env(env, sigma, c)
}

///|
/// [prl_glob_constr c] ([with_global_env_evm Printer.pr_lglob_constr_env])
pub fn prl_glob_constr(c : @lib.DAst[@pretyping.GlobConstrR]) -> @lib.Pp raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  @printing.pr_lglob_constr_env(env, sigma, c)
}

///|
/// [pr_glob_constr_and_expr]
fn ssrp_pr_glob_constr_and_expr(c : @interp.GlobConstrAndExpr) -> @lib.Pp raise {
  match c {
    (_, Some(c)) => {
      let env = @library.Global::env()
      let sigma = @engine.EvarMap::from_env(env)
      @printing.pr_constr_expr(flags=@printing.current_flags(), env, sigma, c)
    }
    (c, None) => ssrp_pr_glob_constr(c)
  }
}

///|
/// [pr_term (k, c)]: an (old) ssr term, bracketed when its kind or first
/// character requires it.
pub fn pr_term(t : SsrTerm) -> @lib.Pp raise {
  let (k, c) = t
  pr_guarded(
    (s, i) => ssrp_guard_term(k, s, i),
    ssrp_pr_glob_constr_and_expr,
    c,
  )
}

///|
/// [pr_hyp (SsrHyp (_, id))]
pub fn pr_hyp(h : SsrHyp) -> @lib.Pp {
  let SsrHyp((_, id)) = h
  @lib.str(id)
}

///|
/// [pr_hyps] (= [pr_list pr_spc pr_hyp])
pub fn pr_hyps(hyps : SsrHyps) -> @lib.Pp {
  pr_list(pr_spc, pr_hyp, hyps)
}

///|
/// [pr_occ]: an occurrence switch.
pub fn pr_occ(occ : SsrOcc) -> @lib.Pp {
  match occ {
    Some((true, occ)) =>
      if occ.is_empty() {
        @lib.mt()
      } else {
        @lib.str("{-") + pr_list(pr_spc, @lib.int, occ) + @lib.str("}")
      }
    Some((false, occ)) =>
      if occ.is_empty() {
        @lib.mt()
      } else {
        @lib.str("{+") + pr_list(pr_spc, @lib.int, occ) + @lib.str("}")
      }
    None => @lib.str("{}")
  }
}

///|
/// [pr_clear_ne clr]: a clear switch (nothing if empty).
pub fn pr_clear_ne(clr : SsrClear) -> @lib.Pp {
  if clr.is_empty() {
    @lib.mt()
  } else {
    @lib.str("{") + pr_hyps(clr) + @lib.str("}")
  }
}

///|
/// [pr_clear sep clr]
pub fn pr_clear(sep : () -> @lib.Pp, clr : SsrClear) -> @lib.Pp {
  sep() + pr_clear_ne(clr)
}

///|
/// [pr_dir]: a rewrite direction.
pub fn pr_dir(d : SsrDir) -> @lib.Pp {
  match d {
    L2R => @lib.str("->")
    R2L => @lib.str("<-")
  }
}

///|
/// [pr_simpl]: a simplification flag.
pub fn pr_simpl(s : SsrSimpl) -> @lib.Pp {
  match s {
    Simpl(-1) => @lib.str("/=")
    Cut(-1) => @lib.str("//")
    Simpl(n) => @lib.str("/") + @lib.int(n) + @lib.str("=")
    Cut(n) => @lib.str("/") + @lib.int(n) + @lib.str("/")
    SimplCut(-1, -1) => @lib.str("//=")
    SimplCut(n, -1) => @lib.str("/") + @lib.int(n) + @lib.str("/=")
    SimplCut(-1, n) => @lib.str("//") + @lib.int(n) + @lib.str("=")
    SimplCut(n, m) =>
      @lib.str("/") + @lib.int(n) + @lib.str("/") + @lib.int(m) + @lib.str("=")
    Nop => @lib.mt()
  }
}

// New terms

///|
/// [pr_ast_closure_term { body }]
pub fn pr_ast_closure_term(t : AstClosureTerm) -> @lib.Pp raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  @printing.pr_constr_expr(flags=@printing.current_flags(), env, sigma, t.body)
}

///|
/// [pr_view2] (= [pr_list mt (fun c -> str "/" ++ pr_ast_closure_term c)])
pub fn pr_view2(v : @list.List[AstClosureTerm]) -> @lib.Pp raise {
  pr_list(@lib.mt, c => @lib.str("/") + pr_ast_closure_term(c), v)
}

///|
/// [pr_ipat]: an intro pattern.
pub fn pr_ipat(p : SsrIpat) -> @lib.Pp raise {
  match p {
    IPatId(id) => @lib.str(id)
    IPatSimpl(sim) => pr_simpl(sim)
    IPatClear(clr) => pr_clear(@lib.mt, clr)
    IPatCase(Regular(iorpat)) =>
      @lib.hov(1, @lib.str("[") + pr_iorpat(iorpat) + @lib.str("]"))
    IPatCase(Block(m)) =>
      @lib.hov(1, @lib.str("[") + pr_block(m) + @lib.str("]"))
    IPatDispatch(Regular(iorpat)) =>
      @lib.hov(1, @lib.str("(") + pr_iorpat(iorpat) + @lib.str(")"))
    IPatDispatch(Block(m)) =>
      @lib.hov(1, @lib.str("(") + pr_block(m) + @lib.str(")"))
    IPatInj(iorpat) =>
      @lib.hov(1, @lib.str("[=") + pr_iorpat(iorpat) + @lib.str("]"))
    IPatRewrite(occ, dir) => pr_occ(occ) + pr_dir(dir)
    IPatAnon(All) => @lib.str("*")
    IPatAnon(Drop) => @lib.str("_")
    IPatAnon(One(_)) => @lib.str("?")
    IPatView(v) => pr_view2(v)
    IPatAnon(Temporary) => @lib.str("+")
    IPatNoop => @lib.str("-")
    IPatAbstractVars(l) =>
      @lib.str("[:") + pr_list(@lib.spc, @lib.str, l) + @lib.str("]")
    IPatFastNondep => @lib.str(">")
  }
}

///|
/// [pr_ipats ipats] (= [pr_list spc pr_ipat ipats])
pub fn pr_ipats(ipats : SsrIpats) -> @lib.Pp raise {
  pr_list(@lib.spc, pr_ipat, ipats)
}

///|
/// [pr_iorpat iorpat] (= [pr_list pr_bar pr_ipats iorpat])
pub fn pr_iorpat(iorpat : SsrIpatss) -> @lib.Pp raise {
  pr_list(pr_bar, pr_ipats, iorpat)
}

///|
/// [pr_block]: an [id_block] ([^id], [^~id], [^~n]).
pub fn pr_block(b : IdBlock) -> @lib.Pp {
  match b {
    Prefix(id) => @lib.str("^") + @lib.str(id)
    SuffixId(id) => @lib.str("^~") + @lib.str(id)
    SuffixNum(n) => @lib.str("^~") + @lib.int(n)
  }
}

///|
/// [let debug_ssr = CDebug.create ~name:"ssreflect" ()]: prints the message
/// (a thunk) when the debug flag "ssreflect" is set.
pub let debug_ssr : @lib.CDebugT = @lib.CDebug::create(name="ssreflect") catch {
  _ => abort("Ssrprinters: the debug name ssreflect is already used")
}
