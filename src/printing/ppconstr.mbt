// Port of printing/ppconstr.ml (first part: tags, levels, flags, notation
// hunks, sorts, references, records, patterns and binders; the term
// printer itself is in ppconstr_part2.mbt).
//
// Deviations:
// * [Ppconstr.flags] is [PpFlags].
// * Printers raise: the term printer calls hooks (generic argument
//   printers) and [find_notation_printing_rule], whose OCaml exceptions
//   propagate. The list combinators of [Pp] are replaced by the
//   error-polymorphic helpers of pp_raise.mbt (same documents).
// * Evaluation order. OCaml evaluates the operands of [++] (and function
//   arguments) right to left; this is observable through the comments
//   consumed by [pr_with_comments] / [pr_com_at] in beautification mode
//   (and through which error is raised first). The printers below compute
//   the side-effecting operands in the OCaml order with explicit [let]s.
// * [max_int] (used as the level of a notation that would capture what
//   follows it) is MoonBit's [Int] maximum.
// * [Sorts.Quality.Constants.pr] has no kernel counterpart; it is the
//   private [pr_qconst].
// * [Not_found] from [find_notation_printing_rule] (no printing rule for a
//   notation) is [@library.NotFound], propagated as in OCaml.

///|
/// [Tag] module: the tags of term documents.
pub let tag_keyword_name : String = "constr.keyword"

///|
pub let tag_evar_name : String = "constr.evar"

///|
pub let tag_univ_name : String = "constr.type"

///|
pub let tag_notation_name : String = "constr.notation"

///|
pub let tag_variable_name : String = "constr.variable"

///|
pub let tag_reference_name : String = "constr.reference"

///|
pub let tag_path_name : String = "constr.path"

///|
fn tag_keyword(s : @lib.Pp) -> @lib.Pp {
  @lib.tag(tag_keyword_name, s)
}

///|
fn tag_evar(s : @lib.Pp) -> @lib.Pp {
  @lib.tag(tag_evar_name, s)
}

///|
fn tag_type(s : @lib.Pp) -> @lib.Pp {
  @lib.tag(tag_univ_name, s)
}

///|
fn tag_unparsing(unp : Unparsing, s : @lib.Pp) -> @lib.Pp {
  match unp {
    UnpTerminal(_) => @lib.tag(tag_notation_name, s)
    _ => s
  }
}

///|
fn tag_path(s : @lib.Pp) -> @lib.Pp {
  @lib.tag(tag_path_name, s)
}

///|
fn tag_ref(s : @lib.Pp) -> @lib.Pp {
  @lib.tag(tag_reference_name, s)
}

///|
fn tag_var(s : @lib.Pp) -> @lib.Pp {
  @lib.tag(tag_variable_name, s)
}

///|
fn keyword(s : String) -> @lib.Pp {
  tag_keyword(@lib.str(s))
}

///|
fn sep_v() -> @lib.Pp {
  @lib.str(",") + @lib.spc()
}

///|
/// [pr_tight_coma]
pub fn pr_tight_coma() -> @lib.Pp {
  @lib.str(",") + @lib.cut()
}

///|
let latom : Int32 = 0

///|
let lprod : Int32 = 200

///|
let llambda : Int32 = 200

///|
let lif : Int32 = 200

///|
let lletin : Int32 = 200

///|
let lletpattern : Int32 = 200

///|
let lfix : Int32 = 200

///|
let lcast : Int32 = 100

///|
let larg : Int32 = 9

///|
let lapp : Int32 = @interp.app_level

///|
let lposint : Int32 = 0

///|
/// Must be consistent with Notation "- x".
let lnegint : Int32 = 35

///|
/// [ltop]
pub let ltop : @interp.EntryRelativeLevel = LevelLe(200)

///|
let lproj : Int32 = 1

///|
let ldelim : Int32 = 1

///|
let lcase_type : @interp.EntryRelativeLevel = LevelLe(100)

///|
/// [lsimpleconstr]
pub let lsimpleconstr : @interp.EntryRelativeLevel = LevelLe(8)

///|
let lsimplepatt : @interp.EntryRelativeLevel = LevelLe(1)

///|
let no_after : Int32? = None

///|
let max_int : Int32 = 2147483647

///|
/// [Ppconstr.flags]
#derive(Eq, Debug)
pub(all) struct PpFlags {
  parentheses : Bool
}

///|
/// [of_extern_flags]
pub fn of_extern_flags(f : @pretyping.ExternFlags) -> PpFlags {
  { parentheses: f.parentheses, }
}

///|
/// [current_flags]
pub fn current_flags() -> PpFlags {
  of_extern_flags(@pretyping.ExternFlags::current())
}

///|
/// [of_printing_flags]
pub fn of_printing_flags(f : @pretyping.PrintingFlags) -> PpFlags {
  of_extern_flags(f.extern_)
}

///|
/// [List.sep_last]: the last element and the others.
fn[A] sep_last(l : @list.List[A]) -> (A, @list.List[A]) {
  let a = l.to_array()
  match a.pop() {
    Some(last) => (last, @list.List(a))
    None => abort("Failure: List.sep_last")
  }
}

///|
fn overlap_right_left(
  which : @interp.NotationWithOptionalScope?,
  s : @interp.Notation,
  lev_after : Int32?,
) -> Bool raise @library.NotFound {
  let unpl = find_notation_printing_rule(which, s).notation_printing_unparsing
  fn aux(l : @list.List[Unparsing]) -> Bool {
    match l {
      Empty => false
      More(UnpMetaVar(subentry), tail=Empty)
      | More(UnpListMetaVar(subentry, _), tail=Empty) =>
        if subentry.notation_subentry is InConstrEntry {
          @interp.may_capture_cont_after(
            lev_after,
            subentry.notation_relative_level,
          )
        } else {
          // Handled in constextern.ml
          false
        }
      More(UnpBox(_, sub), tail=Empty) => aux(sub.map(x => x.1))
      More(_, tail=l) => aux(l)
    }
  }

  aux(unpl)
}

///|
fn prec_of_prim_token(t : @interp.PrimToken) -> Int32 {
  match t {
    Number((SPlus, _)) => lposint
    Number((SMinus, _)) => lnegint
    String(_) => latom
  }
}

///|
fn adjust_level(
  flags~ : PpFlags,
  side : @interp.Side?,
  lev_after : Int32?,
  l_not : Int32,
  prec : @interp.EntryRelativeLevel,
) -> (Int32?, @interp.EntryRelativeLevel) {
  match side {
    Some(_) if flags.parentheses => (no_after, LevelLe(0))
    Some(Right) =>
      (
        if @interp.may_capture_cont_after(lev_after, prec) {
          no_after
        } else {
          lev_after
        },
        prec,
      )
    Some(Left) => (Some(l_not), prec)
    None => (no_after, prec) // should we care about the separator being possibly empty?
  }
}

///|
/// Printer of the constr arguments of a notation: [pr lev_after prec c].
type PrConstr = (Int32?, @interp.EntryRelativeLevel, @interp.ConstrExpr) -> @lib.Pp raise

///|
/// Printer of the pattern/binder arguments of a notation:
/// [pr_patt prec style bk c].
type PrPattBinder = (
  @interp.EntryRelativeLevel,
  PatternQuoteStyle,
  @pretyping.BindingKind,
  @interp.CasesPatternExpr,
) -> @lib.Pp raise

///|
/// Printer of the binder-list arguments of a notation:
/// [pr_binders sep isopen withquote bl].
type PrBinders = (
  () -> @lib.Pp raise,
  Bool,
  Bool,
  @list.List[@interp.LocalBinderExpr],
) -> @lib.Pp raise

///|
fn print_hunks(
  flags~ : PpFlags,
  l_not : Int32,
  lev_after : Int32?,
  pr : PrConstr,
  pr_patt : PrPattBinder,
  pr_binders : PrBinders,
  subst : @interp.NotationSubstitution,
  unps : @list.List[Unparsing],
) -> @lib.Pp raise {
  let env : Ref[@interp.NotationSubstitution] = Ref(subst)
  fn pop() -> @interp.NotationArgTypeExpr raise {
    match env.val {
      More(a, tail=r) => {
        env.val = r
        a
      }
      Empty => raise Failure("hd")
    }
  }

  fn ret(unp : Unparsing, pp1 : @lib.Pp, pp2 : @lib.Pp) -> @lib.Pp {
    tag_unparsing(unp, pp1) + pp2
  }

  fn pr_constr(
    lev_after : Int32?,
    prec : @interp.EntryRelativeLevel,
    a : @interp.NotationArgKind[
      @interp.ConstrExpr,
      @interp.KindedCasesPatternExpr,
      @list.List[@interp.LocalBinderExpr],
    ],
  ) -> @lib.Pp raise {
    match a {
      NtnTypeArgConstr(c) => pr(lev_after, prec, c)
      NtnTypeArgPattern((c, bk)) => pr_patt(prec, NotQuotedPattern, bk, c)
      _ => abort("Assert_failure: Ppconstr.print_hunks")
    }
  }

  // Warning:
  //  The following function enforces a very precise order of
  //  evaluation of sub-components.
  //  Do not modify it unless you know what you are doing!
  fn aux(l : @list.List[Unparsing]) -> @lib.Pp raise {
    match l {
      Empty => @lib.mt()
      More(UnpMetaVar(subentry) as unp, tail=l) => {
        let (lev_after, prec) = adjust_level(
          flags~,
          subentry.notation_position,
          lev_after,
          l_not,
          subentry.notation_relative_level,
        )
        let pp1 = match pop() {
          NtnTypeArg(c) => pr_constr(lev_after, prec, c)
          _ => abort("Assert_failure: Ppconstr.print_hunks")
        }
        let pp2 = aux(l)
        ret(unp, pp1, pp2)
      }
      More(UnpBinderMetaVar(subentry, style) as unp, tail=l) => {
        let (c, bk) = match pop() {
          NtnTypeArg(NtnTypeArgPattern((c, bk))) => (c, bk)
          _ => abort("Assert_failure: Ppconstr.print_hunks")
        }
        let pp2 = aux(l)
        let pp1 = pr_patt(subentry.notation_relative_level, style, bk, c)
        ret(unp, pp1, pp2)
      }
      More(UnpListMetaVar(subentry, sl) as unp, tail=l) => {
        let prec = subentry.notation_relative_level
        let (lev_after_, prec_) = adjust_level(
          flags~,
          subentry.notation_position,
          lev_after,
          l_not,
          prec,
        )
        let cl = match pop() {
          NtnTypeArgList(l) =>
            l.map(x => {
              match x {
                NtnTypeArg(c) => c
                _ => abort("Assert_failure: Ppconstr.print_hunks")
              }
            })
          _ => abort("Assert_failure: Ppconstr.print_hunks")
        }
        let pp1 = match cl {
          Empty => abort("Assert_failure: Ppconstr.print_hunks")
          More(c, tail=Empty) => pr_constr(lev_after_, prec_, c)
          More(c1, tail=cl) => {
            let (cn, cl) = sep_last(cl)
            // right to left, as OCaml evaluates [a ++ b ++ c ++ d]
            let p4 = pr_constr(lev_after, prec_, cn)
            let p3 = aux(sl)
            let p2 = prlist_r(
              c => {
                let pc = pr_constr(
                  if sl.is_empty() {
                    Some(l_not)
                  } else {
                    no_after
                  },
                  prec,
                  c,
                )
                let ps = aux(sl)
                ps + pc
              },
              cl,
            )
            let p1 = pr_constr(lev_after_, prec, c1)
            p1 + p2 + p3 + p4
          }
        }
        let pp2 = aux(l)
        ret(unp, pp1, pp2)
      }
      More(UnpBinderListMetaVar(isopen, withquote, sl) as unp, tail=l) => {
        let cl = match pop() {
          NtnTypeArg(NtnTypeArgBinders(cl)) => cl
          _ => abort("Assert_failure: Ppconstr.print_hunks")
        }
        let pp2 = aux(l)
        let pp1 = pr_binders(() => aux(sl), isopen, withquote, cl)
        ret(unp, pp1, pp2)
      }
      More(UnpTerminal(s) as unp, tail=l) => {
        let pp2 = aux(l)
        let pp1 = @lib.str(s)
        ret(unp, pp1, pp2)
      }
      More(UnpBox(b, sub) as unp, tail=l) => {
        let pp1 = ppcmd_of_box(b, aux(sub.map(x => x.1)))
        let pp2 = aux(l)
        ret(unp, pp1, pp2)
      }
      More(UnpCut(cut) as unp, tail=l) => {
        let pp2 = aux(l)
        let pp1 = ppcmd_of_cut(cut)
        ret(unp, pp1, pp2)
      }
    }
  }

  aux(unps)
}

///|
fn pr_notation(
  flags~ : PpFlags,
  lev_after : Int32?,
  pr : PrConstr,
  pr_patt : PrPattBinder,
  pr_binders : PrBinders,
  which : @interp.NotationWithOptionalScope?,
  s : @interp.Notation,
  env : @interp.NotationSubstitution,
) -> @lib.Pp raise {
  let { notation_printing_unparsing: unpl, notation_printing_level: level, } = find_notation_printing_rule(
    which, s,
  )
  print_hunks(flags~, level, lev_after, pr, pr_patt, pr_binders, env, unpl)
}

///|
fn pr_delimiters(
  depth : @interp.DelimiterDepth,
  key : String,
  strm : @lib.Pp,
) -> @lib.Pp {
  strm + @interp.pr_scope_delimiter((depth, key))
}

///|
fn pr_generalization(bk : @pretyping.BindingKind, c : @lib.Pp) -> @lib.Pp {
  let (hd, tl) = match bk {
    NonMaxImplicit => ("[", "]")
    MaxImplicit => ("{", "}")
    Explicit => ("(", ")")
  }
  // TODO: syntax Abstraction Kind
  @lib.str("`") + @lib.str(hd) + c + @lib.str(tl)
}

///|
/// [pr_com_at n]: the comments ending before position [n].
pub fn pr_com_at(n : Int32) -> @lib.Pp {
  if n != 0 {
    @lib.comment(extract_comments(n))
  } else {
    @lib.mt()
  }
}

///|
/// [pr_with_comments ?loc pp]
pub fn pr_with_comments(loc? : @lib.Loc, pp : @lib.Pp) -> @lib.Pp {
  pr_located(x => x, (loc, pp))
}

///|
fn pr_with_comments_opt(loc : @lib.Loc?, pp : @lib.Pp) -> @lib.Pp {
  pr_located(x => x, (loc, pp))
}

///|
/// [pr_sep_com sep f c]
pub fn pr_sep_com(
  sep : () -> @lib.Pp,
  f : (@interp.ConstrExpr) -> @lib.Pp raise?,
  c : @interp.ConstrExpr,
) -> @lib.Pp raise? {
  let pc = f(c)
  let ps = sep()
  pr_with_comments_opt(@interp.constr_loc(c), ps + pc)
}

///|
/// [Names.Id.print]
pub fn pr_id(id : String) -> @lib.Pp {
  @lib.str(id)
}

///|
/// [pr_patvar]
pub fn pr_patvar(id : String) -> @lib.Pp {
  pr_id(id)
}

///|
/// [pr_qualid]
pub fn pr_qualid(sp : @library.Qualid) -> @lib.Pp {
  let (sl, id) = @library.repr_qualid(sp)
  let id = tag_ref(pr_id(id))
  let sl = if sl.ids.is_empty() {
    @lib.mt()
  } else {
    // [DirPath] stores its identifiers outermost first ([List.rev
    // (DirPath.repr sl)] in OCaml)
    let res = []
    for dir in sl.ids {
      res.push(tag_path(pr_id(dir)) + @lib.str("."))
    }
    @lib.seq(res[:])
  }
  sl + id
}

///|
/// [pr_sort_name_expr]
pub fn pr_sort_name_expr(s : @interp.SortNameExpr) -> @lib.Pp {
  match s {
    CSProp => @lib.str("SProp")
    CProp => @lib.str("Prop")
    CSet => @lib.str("Set")
    CType(qid) => pr_qualid(qid)
    CRawType(s) => s.raw_pr()
  }
}

///|
/// [pr_univ_level_expr]
pub fn pr_univ_level_expr(l : @interp.UnivLevelExpr) -> @lib.Pp {
  match l {
    UNamed(s) => tag_type(pr_sort_name_expr(s))
    UAnonymous(rigid=UnivRigid) => tag_type(@lib.str("Type"))
    UAnonymous(rigid=UnivFlexible(b)) => {
      if b {
        abort("Assert_failure: Ppconstr.pr_univ_level_expr")
      }
      tag_type(@lib.str("_"))
    }
  }
}

///|
fn pr_univ_expr(x : (@interp.SortNameExpr, Int32)) -> @lib.Pp {
  let (u, n) = x
  tag_type(pr_sort_name_expr(u)) +
  (match n {
    0 => @lib.mt()
    _ => @lib.str("+") + @lib.int(n)
  })
}

///|
fn pr_univ(
  l : @pretyping.GlobSortGen[@list.List[(@interp.SortNameExpr, Int32)]],
) -> @lib.Pp {
  match l {
    UNamed(More(x, tail=Empty)) => pr_univ_expr(x)
    UNamed(l) =>
      @lib.str("max(") +
      @lib.prlist_with_sep(() => @lib.str(","), pr_univ_expr, l) +
      @lib.str(")")
    UAnonymous(rigid=UnivRigid) => tag_type(@lib.str("Type"))
    UAnonymous(rigid=UnivFlexible(_)) => tag_type(@lib.str("_"))
  }
}

///|
/// [Sorts.Quality.Constants.pr]
fn pr_qconst(q : @kernel.QConst) -> @lib.Pp {
  match q {
    QProp => @lib.str("Prop")
    QSProp => @lib.str("SProp")
    QType => @lib.str("Type")
  }
}

///|
/// [pr_quality_expr]
pub fn pr_quality_expr(q : @interp.QualityExpr) -> @lib.Pp {
  match q {
    CQAnon(_) => tag_type(@lib.str("_"))
    CQVar(qid) => tag_type(pr_qualid(qid))
    CRawQuality(q) => tag_type(q.raw_pr())
    CQConstant(q) => tag_type(pr_qconst(q))
  }
}

///|
fn pr_relevance(r : @interp.RelevanceExpr) -> @lib.Pp {
  match r {
    CRelevant => @lib.str("Relevant")
    CIrrelevant => @lib.str("Irrelevant")
    CRelevanceVar(q) => pr_quality_expr(q)
  }
}

///|
fn pr_relevance_info(r : @interp.RelevanceExpr?) -> @lib.Pp {
  match r {
    None => @lib.mt()
    Some(r) => @lib.str("(* ") + pr_relevance(r) + @lib.str(" *) ")
  }
}

///|
fn pr_quality_univ(
  x : (
    @interp.QualityExpr?,
    @pretyping.GlobSortGen[@list.List[(@interp.SortNameExpr, Int32)]],
  ),
) -> @lib.Pp {
  let (q, l) = x
  match q {
    None | Some(CQAnon(_)) => pr_univ(l)
    Some(q) =>
      pr_quality_expr(q) + @lib.spc() + @lib.str(";") + @lib.spc() + pr_univ(l)
  }
}

///|
fn[A] pr_univ_annot(pr : (A) -> @lib.Pp, x : A) -> @lib.Pp {
  @lib.hov(2, @lib.str("@{") + pr(x) + @lib.str("}"))
}

///|
/// [pr_sort_expr]
pub fn pr_sort_expr(s : @interp.SortExpr) -> @lib.Pp {
  match s {
    (None, UNamed(More((CSProp, 0), tail=Empty))) => tag_type(@lib.str("SProp"))
    (None, UNamed(More((CProp, 0), tail=Empty))) => tag_type(@lib.str("Prop"))
    (None, UNamed(More((CSet, 0), tail=Empty))) => tag_type(@lib.str("Set"))
    (None, UAnonymous(rigid=UnivRigid)) => tag_type(@lib.str("Type"))
    (None, l) =>
      @lib.hov(0, tag_type(@lib.str("Type")) + pr_univ_annot(pr_univ, l))
    (Some(CQAnon(_)), UAnonymous(rigid=UnivRigid)) => tag_type(@lib.str("Univ"))
    u =>
      @lib.hov(
        0,
        tag_type(@lib.str("Univ")) + pr_univ_annot(pr_quality_univ, u),
      )
  }
}

///|
fn pr_inside_universe_instance(i : @interp.InstanceExpr) -> @lib.Pp {
  let ql = i.univannot_qualities
  let ul = i.univannot_levels
  (if ql.is_empty() {
    @lib.mt()
  } else {
    @lib.prlist_with_sep(@lib.spc, pr_quality_expr, ql) + @lib.strbrk(" ; ")
  }) +
  @lib.prlist_with_sep(@lib.spc, pr_univ_level_expr, ul)
}

///|
fn pr_universe_instance_expr(l : @interp.InstanceExpr?) -> @lib.Pp {
  @lib.pr_opt_no_spc(x => pr_univ_annot(pr_inside_universe_instance, x), l)
}

///|
fn pr_reference(qid : @library.Qualid) -> @lib.Pp {
  if @library.qualid_is_ident(qid) {
    tag_var(pr_id(@library.qualid_basename(qid)))
  } else {
    pr_qualid(qid)
  }
}

///|
fn pr_cref(r : @library.Qualid, us : @interp.InstanceExpr?) -> @lib.Pp {
  // for some reason the hov 0 around an reference without univ instance
  // makes printing worse
  if us is Some(_) {
    @lib.hov(0, pr_reference(r) + pr_universe_instance_expr(us))
  } else {
    pr_reference(r)
  }
}

///|
fn pr_expl_args(
  pr : PrConstr,
  lev_after : Int32?,
  arg : (@interp.ConstrExpr, @lib.CAst[@interp.Explicitation]?),
) -> @lib.Pp raise {
  let (a, expl) = arg
  match expl {
    None => pr(lev_after, LevelLt(lapp), a)
    Some({ v: pos, .. }) => {
      let pr_pos = match pos {
        ExplByName(id) => pr_id(id)
        ExplByPos(p) => @lib.int(p)
      }
      let pa = pr(no_after, ltop, a)
      @lib.str("(") + pr_pos + @lib.str(":=") + pa + @lib.str(")")
    }
  }
}

///|
fn is_anonymous_hole(h : @engine.GlobEvarKind?) -> Bool {
  match h {
    Some(GNamedHole(_, _)) => false
    _ => true
  }
}

///|
fn pr_opt_type_spc(pr : PrConstr, t : @interp.ConstrExpr) -> @lib.Pp raise {
  match t.v {
    CHole(h) if is_anonymous_hole(h) => @lib.mt()
    _ =>
      @lib.str(" :") +
      pr_sep_com(() => @lib.brk(1, 4), c => pr(no_after, ltop, c), t)
  }
}

///|
fn pr_prim_token(t : @interp.PrimToken) -> @lib.Pp {
  match t {
    Number(n) => @interp.signed_print(n)
    String(s) => @lib.qs(s)
  }
}

///|
fn pr_evar_expr(
  pr : PrConstr,
  id : @lib.CAst[String],
  l : @list.List[(@lib.CAst[String], @interp.ConstrExpr)],
) -> @lib.Pp raise {
  let args = match l {
    Empty => @lib.mt()
    l => {
      let f = (x : (@lib.CAst[String], @interp.ConstrExpr)) => {
        let (id, c) = x
        let pc = pr(no_after, ltop, c)
        pr_lident(id) + @lib.str(":=") + pc
      }
      @lib.str("@{") +
      @lib.hov(0, prlist_with_sep_r(@lib.pr_semicolon, f, l.rev())) +
      @lib.str("}")
    }
  }
  @lib.hov(0, tag_evar(@lib.str("?") + pr_lident(id)) + args)
}

// Assuming "{" and "}" brackets, prints
// - if there is enough room
//   { a; b; c }
// - otherwise
//   {
//    a;
//    b;
//    c
//   }
// Alternatively, replace outer hv with h to get instead:
//   { a;
//     b;
//     c }
// Replace the inner hv with hov to respectively get instead (if enough room):
//   {
//    a; b;
//    c
//   }
// or
//   { a; b;
//     c }

///|
fn pr_record_default(def : @lib.Pp?) -> @lib.Pp {
  match def {
    None => @lib.mt()
    Some(def) => def + @lib.str(" with") + @lib.spc()
  }
}

///|
/// [pr_record left right def pr l]
pub fn[A] pr_record(
  left : String,
  right : String,
  def : @lib.Pp?,
  pr : (A) -> @lib.Pp raise?,
  l : @list.List[A],
) -> @lib.Pp raise? {
  match l {
    Empty => {
      if def is Some(_) {
        abort("Assert_failure: Ppconstr.pr_record")
      }
      @lib.str(left) + @lib.str(" ") + @lib.str(right)
    }
    l => {
      let fields = prlist_with_sep_r(@lib.pr_semicolon, pr, l)
      @lib.hv(
        0,
        @lib.str(left) +
        @lib.brk(1, @clib.CString::byte_length(left)) +
        pr_record_default(def) +
        @lib.hv(0, fields) +
        @lib.brk(1, 0) +
        @lib.str(right),
      )
    }
  }
}

///|
/// [pr_record_body left right pr def l]
pub fn[A] pr_record_body(
  left : String,
  right : String,
  pr : (A) -> @lib.Pp raise?,
  def : @lib.Pp?,
  l : @list.List[(@library.Qualid, A)],
) -> @lib.Pp raise? {
  let pr_defined_field = (x : (@library.Qualid, A)) => {
    let (id, c) = x
    let pc = pr(c)
    @lib.hov(2, pr_reference(id) + @lib.str(" :=") + pc)
  }
  pr_record(left, right, def, pr_defined_field, l)
}

///|
let las : Int32 = lapp

///|
let lpator : Int32 = 0

///|
let lpatrec : Int32 = 0

///|
let lpatcast : @interp.EntryRelativeLevel = LevelLe(100)

///|
let lpattop : @interp.EntryRelativeLevel = LevelLe(200)

///|
fn pr_patt_args(
  flags~ : PpFlags,
  pr : PrConstr,
  lev_after : Int32?,
  args : @list.List[@interp.CasesPatternExpr],
) -> @lib.Pp raise {
  match args {
    Empty => @lib.mt()
    args => {
      let (last, args) = sep_last(args)
      let plast = pr_patt_gen(
        flags~,
        @lib.spc,
        pr,
        lev_after,
        LevelLt(lapp),
        last,
      )
      let pargs = prlist_r(
        p => pr_patt_gen(flags~, @lib.spc, pr, Some(lapp), LevelLt(lapp), p),
        args,
      )
      pargs + plast
    }
  }
}

///|
/// [pr_patt ~flags sep pr lev_after inh p] (the version with a separator).
fn pr_patt_gen(
  flags~ : PpFlags,
  sep : () -> @lib.Pp,
  pr : PrConstr,
  lev_after : Int32?,
  inh : @interp.EntryRelativeLevel,
  p : @interp.CasesPatternExpr,
) -> @lib.Pp raise {
  fn ret(cmds : (Int32?) -> @lib.Pp raise, prec : Int32) -> @lib.Pp raise {
    let no_surround = @interp.prec_less(prec, inh)
    let lev_after = if no_surround { lev_after } else { no_after }
    let pp = cmds(lev_after)
    let pp = if no_surround { pp } else { @lib.surround(pp) }
    let ps = sep()
    pr_with_comments_opt(p.loc, ps + pp)
  }

  match p.v {
    CPatRecord(l) =>
      ret(
        _ => {
          pr_record_body(
            "{|",
            "|}",
            p => pr_patt_gen(flags~, @lib.spc, pr, no_after, lpattop, p),
            None,
            l,
          )
        },
        lpatrec,
      )
    CPatAlias(p, na) =>
      ret(
        lev_after => {
          let pna = pr_lname(na)
          let pp = pr_patt_gen(flags~, @lib.mt, pr, lev_after, LevelLe(las), p)
          pp + @lib.str(" as ") + pna
        },
        las,
      )
    CPatCstr(c, None, Empty) => ret(_ => pr_reference(c), latom)
    CPatCstr(c, None, args) =>
      ret(
        lev_after => {
          let pargs = pr_patt_args(flags~, pr, lev_after, args)
          pr_reference(c) + pargs
        },
        lapp,
      )
    CPatCstr(c, Some(args), Empty) =>
      ret(
        lev_after => {
          let pargs = pr_patt_args(flags~, pr, lev_after, args)
          @lib.str("@") + pr_reference(c) + pargs
        },
        lapp,
      )
    CPatCstr(c, Some(expl_args), extra_args) =>
      ret(
        lev_after => {
          let pextra = pr_patt_args(flags~, pr, lev_after, extra_args)
          let pexpl = pr_patt_args(flags~, pr, lev_after, expl_args)
          @lib.surround(@lib.str("@") + pr_reference(c) + pexpl) + pextra
        },
        lapp,
      )
    CPatAtom(None) => ret(_ => @lib.str("_"), latom)
    CPatAtom(Some(r)) => ret(_ => pr_reference(r), latom)
    CPatOr(pl) =>
      ret(
        lev_after => {
          let pp = (p : @interp.CasesPatternExpr) => {
            @lib.hov(0, pr_patt_gen(flags~, @lib.mt, pr, lev_after, lpattop, p))
          }
          @lib.surround(@lib.hov(0, prlist_with_sep_r(@lib.pr_spcbar, pp, pl)))
        },
        lpator,
      )
    CPatNotation(
      _,
      { ntn_key: "( _ )", .. },
      More(NtnTypeArg(NtnTypeArgPattern((p, _bk))), tail=Empty),
      Empty,
    ) =>
      ret(
        _ => {
          pr_patt_gen(flags~, () => @lib.str("("), pr, no_after, lpattop, p) +
          @lib.str(")")
        },
        latom,
      )
    CPatNotation(which, s, l, args) => {
      let l_not = find_notation_printing_rule(which, s).notation_printing_level
      let no_inner_surrounding = args.is_empty() ||
        @interp.prec_less(l_not, LevelLt(lapp))
      ret(
        lev_after => {
          let lev_after_ = if no_inner_surrounding {
            lev_after
          } else {
            no_after
          }
          let strm_not = pr_notation(
            flags~,
            lev_after,
            pr,
            (prec, style, bk, c) => {
              pr_patt_binder(flags~, pr, prec, style, bk, c)
            },
            (_, _, _, _) => abort("Assert_failure: Ppconstr.pr_patt"),
            which,
            s,
            l,
          )
          let pargs = pr_patt_args(flags~, pr, lev_after_, args)
          (if args.is_empty() {
            strm_not
          } else if overlap_right_left(which, s, lev_after) {
            @lib.surround(strm_not)
          } else if @interp.prec_less(l_not, LevelLt(lapp)) {
            strm_not
          } else {
            @lib.surround(strm_not)
          }) +
          pargs
        },
        if !args.is_empty() {
          lapp
        } else if no_inner_surrounding {
          l_not
        } else {
          latom
        },
      )
    }
    CPatPrim(p) => ret(_ => pr_prim_token(p), latom)
    CPatDelimiters(depth, k, p) =>
      ret(
        _ => {
          pr_delimiters(
            depth,
            k,
            pr_patt_gen(flags~, @lib.mt, pr, Some(1), lsimplepatt, p),
          )
        },
        1,
      )
    CPatCast(p, t) =>
      ret(
        lev_after => {
          let pt = pr(lev_after, LevelLe(lprod), t)
          let pp = pr_patt_gen(flags~, @lib.mt, pr, Some(1), lpatcast, p)
          pp + @lib.spc() + @lib.str(":") + @lib.ws(1) + pt
        },
        1,
      )
  }
}

///|
fn pr_patt_binder(
  flags~ : PpFlags,
  pr : PrConstr,
  prec : @interp.EntryRelativeLevel,
  style : PatternQuoteStyle,
  bk : @pretyping.BindingKind,
  c : @interp.CasesPatternExpr,
) -> @lib.Pp raise {
  match bk {
    MaxImplicit =>
      @lib.str("{") +
      pr_patt_gen(flags~, @lib.mt, pr, no_after, lpattop, c) +
      @lib.str("}")
    NonMaxImplicit =>
      @lib.str("[") +
      pr_patt_gen(flags~, @lib.mt, pr, no_after, lpattop, c) +
      @lib.str("]")
    Explicit =>
      match (style, c.v) {
        (NotQuotedPattern, _) | (_, CPatAtom(_)) =>
          pr_patt_gen(flags~, @lib.mt, pr, no_after, prec, c)
        (QuotedPattern, _) =>
          @lib.str("'") + pr_patt_gen(flags~, @lib.mt, pr, no_after, prec, c)
      }
  }
}

///|
/// [pr_patt ~flags pr lev_after inh p] (with an empty separator).
fn pr_patt(
  flags~ : PpFlags,
  pr : PrConstr,
  lev_after : Int32?,
  inh : @interp.EntryRelativeLevel,
  p : @interp.CasesPatternExpr,
) -> @lib.Pp raise {
  pr_patt_gen(flags~, @lib.mt, pr, lev_after, inh, p)
}

///|
fn pr_eqn(
  flags~ : PpFlags,
  pr : PrConstr,
  eqn : @interp.BranchExpr,
) -> @lib.Pp raise {
  let (pl, rhs) = eqn.v
  let prhs = pr_sep_com(@lib.spc, c => pr(no_after, ltop, c), rhs)
  let ppl = prlist_with_sep_r(
    @lib.pr_spcbar,
    (p : @list.List[@interp.CasesPatternExpr]) => {
      @lib.hov(
        0,
        prlist_with_sep_r(sep_v, p => pr_patt(flags~, pr, no_after, ltop, p), p),
      )
    },
    pl,
  )
  @lib.spc() +
  @lib.hov(
    4,
    pr_with_comments_opt(
      eqn.loc,
      @lib.str("| ") + @lib.hov(0, ppl + @lib.str(" =>")) + prhs,
    ),
  )
}

///|
fn begin_of_binder(l_bi : @interp.LocalBinderExpr) -> Int32 {
  let b_loc = (l : @lib.Loc?) => {
    match l {
      Some(l) => l.unloc().0
      None => 0
    }
  }
  match l_bi {
    CLocalDef({ loc, .. }, _, _, _) => b_loc(loc)
    CLocalAssum(More({ loc, .. }, tail=_), _, _, _) => b_loc(loc)
    CLocalPattern({ loc, .. }) => b_loc(loc)
    _ => abort("Assert_failure: Ppconstr.begin_of_binder")
  }
}

///|
fn begin_of_binders(l : @list.List[@interp.LocalBinderExpr]) -> Int32 {
  match l {
    More(b, tail=_) => begin_of_binder(b)
    _ => 0
  }
}

///|
fn surround_impl(k : @pretyping.BindingKind, p : @lib.Pp) -> @lib.Pp {
  match k {
    Explicit => @lib.str("(") + p + @lib.str(")")
    NonMaxImplicit => @lib.str("[") + p + @lib.str("]")
    MaxImplicit => @lib.str("{") + p + @lib.str("}")
  }
}

///|
fn surround_implicit(k : @pretyping.BindingKind, p : @lib.Pp) -> @lib.Pp {
  match k {
    Explicit => p
    NonMaxImplicit => @lib.str("[") + p + @lib.str("]")
    MaxImplicit => @lib.str("{") + p + @lib.str("}")
  }
}

///|
fn pr_binder(
  many : Bool,
  pr : (@interp.ConstrExpr) -> @lib.Pp raise,
  nal : @list.List[@lib.CAst[@kernel.Name]],
  r : @interp.RelevanceExpr?,
  k : @interp.BinderKind,
  t : @interp.ConstrExpr,
) -> @lib.Pp raise {
  let r = pr_relevance_info(r)
  match k {
    Generalized(b_, t_) =>
      match nal {
        More({ v: Anonymous, .. }, tail=Empty) => {
          let pt = pr(t)
          @lib.hov(
            1,
            @lib.str("`") +
            surround_impl(
              b_,
              r + (if t_ { @lib.str("!") } else { @lib.mt() }) + pt,
            ),
          )
        }
        More({ loc, v: Name(id), }, tail=Empty) => {
          let pt = pr(t)
          let pid = pr_lident(@lib.CAst::make(id, loc?))
          @lib.hov(
            1,
            @lib.str("`") +
            surround_impl(
              b_,
              pid +
              @lib.str(" : ") +
              r +
              (if t_ { @lib.str("!") } else { @lib.mt() }) +
              pt,
            ),
          )
        }
        _ =>
          @lib.CErrors::anomaly(
            @lib.str("List of generalized binders have always one element."),
          )
      }
    Default(b) =>
      match t.v {
        CHole(h) if is_anonymous_hole(h) => {
          let s = @lib.prlist_with_sep(@lib.spc, pr_lname, nal)
          @lib.hov(1, r + surround_implicit(b, s))
        }
        _ => {
          let pt = pr(t)
          let s = @lib.prlist_with_sep(@lib.spc, pr_lname, nal) +
            @lib.str(" : ") +
            r +
            pt
          @lib.hov(
            1,
            if many {
              surround_impl(b, s)
            } else {
              surround_implicit(b, s)
            },
          )
        }
      }
  }
}

///|
fn pr_binder_among_many(
  flags~ : PpFlags,
  withquote : Bool,
  pr_c : PrConstr,
  b : @interp.LocalBinderExpr,
) -> @lib.Pp raise {
  match b {
    CLocalAssum(nal, r, k, t) =>
      pr_binder(true, c => pr_c(no_after, ltop, c), nal, r, k, t)
    CLocalDef(na, r, c, topt) => {
      let pc = pr_c(no_after, ltop, c)
      let ptopt = pr_opt_no_spc_r(
        t => @lib.str(" :") + @lib.ws(1) + pr_c(no_after, ltop, t),
        topt,
      )
      @lib.surround(
        pr_lname(na) +
        pr_relevance_info(r) +
        ptopt +
        @lib.str(" :=") +
        @lib.spc() +
        pc,
      )
    }
    CLocalPattern(p) => {
      let pp = pr_patt(flags~, pr_c, no_after, lsimplepatt, p)
      @lib.str(if withquote { "'" } else { "" }) + pp
    }
  }
}

///|
fn pr_undelimited_binders(
  flags~ : PpFlags,
  sep : () -> @lib.Pp raise,
  withquote : Bool,
  pr_c : PrConstr,
  bl : @list.List[@interp.LocalBinderExpr],
) -> @lib.Pp raise {
  // [prlist_with_sep sep] evaluates [sep ()] twice (separator and last
  // separator) before the elements
  let s = sep()
  let lasts = sep()
  prlist_sep_lastsep_r(
    false,
    () => s,
    () => lasts,
    b => pr_binder_among_many(flags~, withquote, pr_c, b),
    bl,
  )
}

///|
fn pr_delimited_binders(
  flags~ : PpFlags,
  kw : (Int32) -> @lib.Pp,
  sep : () -> @lib.Pp raise,
  withquote : Bool,
  pr_c : PrConstr,
  bl : @list.List[@interp.LocalBinderExpr],
) -> @lib.Pp raise {
  let n = begin_of_binders(bl)
  match bl {
    More(CLocalAssum(nal, r, k, t), tail=Empty) => {
      let pb = pr_binder(false, c => pr_c(no_after, ltop, c), nal, r, k, t)
      kw(n) + pb
    }
    More(_, tail=_) as bdl => {
      let pb = pr_undelimited_binders(flags~, sep, withquote, pr_c, bdl)
      kw(n) + pb
    }
    Empty =>
      @lib.CErrors::anomaly(
        @lib.str(
          "The ast is malformed, found lambda/prod without proper binders.",
        ),
      )
  }
}

///|
fn pr_binders_gen(
  flags~ : PpFlags,
  pr_c : PrConstr,
  sep : () -> @lib.Pp raise,
  is_open : Bool,
  withquote : Bool,
  bl : @list.List[@interp.LocalBinderExpr],
) -> @lib.Pp raise {
  if is_open {
    pr_delimited_binders(flags~, pr_com_at, sep, withquote, pr_c, bl)
  } else {
    pr_undelimited_binders(flags~, sep, withquote, pr_c, bl)
  }
}
