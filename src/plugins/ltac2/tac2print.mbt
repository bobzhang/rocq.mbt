// Port of plugins/ltac2/tac2print.ml: printers of Ltac2 types, terms,
// commands and values (types and glob terms; raw terms, commands and
// values are in tac2print_part2.mbt).
//
// Deviations:
// * Printers raise (as in src/printing, see PORTING.md, "Printing"): they
//   propagate the errors of the name tables ([Not_found] of
//   [shortest_qualid_of_*] and of [Tac2env.interp_*] is
//   [@library.NotFound]) and of the printers they call; the list
//   combinators of [@lib] take non-raising functions, so the private
//   [t2print_prlist], [t2print_prlist_with_sep], [t2print_pr_sequence] and
//   [t2print_prvect_with_sep] compute the same documents with raising
//   element printers (applied left to right, as OCaml's [List.map]).
// * Evaluation order: OCaml evaluates the operands of [++] right to left,
//   which is observable through the stateful name generators of
//   [int_name] (e.g. [snd : 'b * 'a -> 'a] in test-suite/output/
//   ltac2_printabout.out) and through the error raised first: the right
//   operands are computed first (explicit [let]s), the documents are
//   glued in OCaml's (left-associative) structure.
// * [CErrors.anomaly] raises [@lib.Anomaly] (as in src/printing); [assert
//   false] aborts, as well as array accesses out of bounds on malformed
//   glob terms ([cbr.(cidx)], [tynames.(i)]). [List.hd], [List.nth],
//   [List.combine] and the [subst.(id)] of the private [subst_type] raise
//   OCaml's [Failure] / [Invalid_argument] ([Failure] /
//   [@clib.InvalidArgument]).
// * The [factorization] type is the private [T2printFactorization], whose
//   [Other] constructor is [FactOther] ([Other] is [OrTuple]'s).
// * [KerName.Map.bindings] (an HMap: reverse iteration order, see
//   PORTING.md, "Orders") is the reversed [SortedMap] iteration.
// * [val_printer = { val_printer : 'a. env -> sigma -> valexpr -> 'a
//   glb_typexpr list -> Pp.t }] is polymorphic in ['a]; MoonBit closures are
//   not, so [ValPrinter]'s function takes the type arguments as
//   [GlbTypexpr[Unit]]: [pr_valexpr] (generic in the type of the type
//   variables) erases the variables of the arguments before calling a
//   registered printer. This is not observable: the printers only pass
//   their arguments back to [pr_valexpr], which never reads a type
//   variable (it prints ["<poly>"]).
// * [printers] (a plain [ref]) is [t2print_printers]; the printers
//   registered at module level and [Hook.set Tac2bt.pr_frame_hook
//   pr_profile_frame] are [init_tac2print_1] / [init_tac2print_2]
//   (init_order.mbt).
// * [Flags.in_debugger] is [@lib.in_debugger].

///|
/// [List.map]-based [Pp.prlist_sep_lastsep] with a raising element printer.
fn[A] t2print_prlist_sep_lastsep(
  no_empty : Bool,
  sep_thunk : () -> @lib.Pp,
  lastsep_thunk : () -> @lib.Pp,
  elem : (A) -> @lib.Pp raise?,
  l : @list.List[A],
) -> @lib.Pp raise? {
  let sep = sep_thunk()
  let lastsep = lastsep_thunk()
  let elems = []
  for x in l {
    elems.push(elem(x))
  }
  let filtered = if no_empty {
    elems.filter(e => !@lib.ismt(e))
  } else {
    elems
  }
  fn insert_seps(es : ArrayView[@lib.Pp]) -> @lib.Pp {
    match es {
      [] => @lib.mt()
      [e] => e
      [h, e] => h + lastsep + e
      [h, .. t] => h + sep + insert_seps(t)
    }
  }

  insert_seps(filtered[:])
}

///|
/// [Pp.prlist]
fn[A] t2print_prlist(
  pr : (A) -> @lib.Pp raise?,
  l : @list.List[A],
) -> @lib.Pp raise? {
  let elems = []
  for x in l {
    elems.push(pr(x))
  }
  @lib.seq(elems[:])
}

///|
/// [Pp.prlist_with_sep]
fn[A] t2print_prlist_with_sep(
  sep : () -> @lib.Pp,
  pr : (A) -> @lib.Pp raise?,
  l : @list.List[A],
) -> @lib.Pp raise? {
  t2print_prlist_sep_lastsep(false, sep, sep, pr, l)
}

///|
/// [Pp.pr_sequence]
fn[A] t2print_pr_sequence(
  pr : (A) -> @lib.Pp raise?,
  l : @list.List[A],
) -> @lib.Pp raise? {
  t2print_prlist_sep_lastsep(true, @lib.spc, @lib.spc, pr, l)
}

///|
/// [Pp.prvect_with_sep]
fn[A] t2print_prvect_with_sep(
  sep : () -> @lib.Pp,
  elem : (A) -> @lib.Pp raise?,
  v : Array[A],
) -> @lib.Pp raise? {
  let res = []
  for i, x in v {
    let e = elem(x)
    let pp = if i == 0 { @lib.mt() } else { sep() }
    res.push(pp + e)
  }
  @lib.seq(res[:])
}

///|
/// [List.combine]
fn[A, B] t2print_list_combine(
  l1 : @list.List[A],
  l2 : @list.List[B],
) -> @list.List[(A, B)] raise {
  guard l1.length() == l2.length() else {
    raise @clib.InvalidArgument("List.combine")
  }
  l1.zip(l2)
}

///|
/// [List.nth]
fn[A] t2print_list_nth(l : @list.List[A], n : Int) -> A raise {
  guard n >= 0 else { raise @clib.InvalidArgument("List.nth") }
  match l.nth(n) {
    Some(x) => x
    None => raise Failure("nth")
  }
}

///|
/// [pr_tacref avoid kn]: prints the shortest name for the constant. Also
/// works for constants not in the nametab (because they're local to
/// another module).
pub fn pr_tacref(
  avoid : @sorted_set.SortedSet[String],
  kn : @kernel.KerName,
) -> @lib.Pp raise {
  @library.pr_qualid(shortest_qualid_of_ltac(avoid, TacConstant(kn))) catch {
    e if @lib.Loc::strip(e) is @library.NotFound &&
      (@lib.in_debugger.val || globals().contains(kn)) =>
      @lib.str(kn.get_modpath().to_string()) +
      @lib.str(".") +
      @lib.str(kn.get_label()) +
      (if @lib.in_debugger.val { @lib.mt() } else { @lib.str(" (* local *)") })
    e => raise e
  }
}

// Utils ---------------------------------------------------------------------

///|
/// [change_kn_label kn id]
fn t2print_change_kn_label(kn : @kernel.KerName, id : String) -> @kernel.KerName {
  let mp = kn.get_modpath()
  @kernel.KerName::make(mp, id)
}

///|
/// [paren p]
fn t2print_paren(p : @lib.Pp) -> @lib.Pp {
  @lib.hov(2, @lib.str("(") + p + @lib.str(")"))
}

///|
/// [fun x -> x] (the alternative of [paren]).
fn t2print_noparen(p : @lib.Pp) -> @lib.Pp {
  p
}

///|
/// [t_list]
let t2print_t_list : @kernel.KerName = @kernel.KerName::make(
  rocq_prefix, "list",
)

///|
/// [c_nil]
let t2print_c_nil : @kernel.KerName = t2print_change_kn_label(
  t2print_t_list, "[]",
)

///|
/// [c_cons]
let t2print_c_cons : @kernel.KerName = t2print_change_kn_label(
  t2print_t_list, "::",
)

// Type printing -------------------------------------------------------------

///|
/// [typ_level]
#derive(Eq, Debug)
pub(all) enum TypLevel {
  T5_l
  T5_r
  T2
  T1
  T0
}

///|
/// [t_unit]
let t2print_t_unit : @kernel.KerName = @kernel.KerName::make(
  rocq_prefix, "unit",
)

///|
/// [pr_typref kn]
pub fn pr_typref(kn : @kernel.KerName) -> @lib.Pp raise {
  @library.pr_qualid(shortest_qualid_of_type(kn))
}

///|
/// The local [pr_glbtype] of [pr_glbtype_gen].
fn[A] t2print_pr_glbtype_rec(
  pr : (A) -> String,
  lvl : TypLevel,
  t : GlbTypexpr[A],
) -> @lib.Pp raise {
  match t {
    GTypVar(n) => {
      let s = pr(n)
      @lib.str("'") + @lib.str(s)
    }
    GTypRef(Other(kn), Empty) => pr_typref(kn)
    GTypRef(Other(kn), More(t, tail=Empty)) => {
      let paren = match lvl {
        T5_r | T5_l | T2 | T1 => t2print_noparen
        T0 => t2print_paren
      }
      let ppkn = pr_typref(kn)
      let ppt = t2print_pr_glbtype_rec(pr, T1, t)
      paren(ppt + @lib.spc() + ppkn)
    }
    GTypRef(Other(kn), tl) => {
      let paren = match lvl {
        T5_r | T5_l | T2 | T1 => t2print_noparen
        T0 => t2print_paren
      }
      let ppkn = pr_typref(kn)
      let pptl = t2print_prlist_with_sep(
        @lib.pr_comma,
        t => t2print_pr_glbtype_rec(pr, lvl, t),
        tl,
      )
      paren(@lib.str("(") + pptl + @lib.str(")") + @lib.spc() + ppkn)
    }
    GTypArrow(t1, t2) => {
      let paren = match lvl {
        T5_r => t2print_noparen
        T5_l | T2 | T1 | T0 => t2print_paren
      }
      let pp2 = t2print_pr_glbtype_rec(pr, T5_r, t2)
      let pp1 = t2print_pr_glbtype_rec(pr, T5_l, t1)
      paren(pp1 + @lib.spc() + @lib.str("->") + @lib.spc() + pp2)
    }
    GTypRef(Tuple(0), Empty) =>
      @library.pr_qualid(shortest_qualid_of_type(t2print_t_unit))
    GTypRef(Tuple(_), tl) => {
      let paren = match lvl {
        T5_r | T5_l => t2print_noparen
        T2 | T1 | T0 => t2print_paren
      }
      paren(
        t2print_prlist_with_sep(
          () => @lib.str(" * "),
          t => t2print_pr_glbtype_rec(pr, T2, t),
          tl,
        ),
      )
    }
  }
}

///|
/// [pr_glbtype_gen pr lvl c]
pub fn[A] pr_glbtype_gen(
  pr : (A) -> String,
  lvl : TypLevel,
  c : GlbTypexpr[A],
) -> @lib.Pp raise {
  @lib.hov(0, t2print_pr_glbtype_rec(pr, lvl, c))
}

///|
/// [pr_glbtype pr c]
pub fn[A] pr_glbtype(name : (A) -> String, t : GlbTypexpr[A]) -> @lib.Pp raise {
  pr_glbtype_gen(name, T5_r, t)
}

///|
/// [int_name ()]: creates a function that gives names to integers. The
/// names are generated on the fly, in the order they are encountered.
pub fn int_name() -> (Int) -> String {
  let vars : Ref[@sorted_map.SortedMap[Int, String]] = Ref(
    @sorted_map.SortedMap::empty(),
  )
  fn(n : Int) -> String {
    match vars.val.get(n) {
      Some(name) => name
      None => {
        let num = vars.val.length()
        let base = num % 26
        let rem = num / 26
        let name = Int::unsafe_to_char(97 + base).to_string()
        let suff = if rem == 0 { "" } else { rem.to_string() }
        let name = name + suff
        vars.val = vars.val.insert(n, name)
        name
      }
    }
  }
}

// Term printing -------------------------------------------------------------

///|
/// [pr_constructor kn]
pub fn pr_constructor(kn : @kernel.KerName) -> @lib.Pp raise {
  @library.pr_qualid(shortest_qualid_of_constructor(kn))
}

///|
/// [pr_projection kn]
pub fn pr_projection(kn : @kernel.KerName) -> @lib.Pp raise {
  @library.pr_qualid(shortest_qualid_of_projection(kn))
}

///|
/// [pr_atom]
fn t2print_pr_atom(a : Atom) -> @lib.Pp {
  match a {
    AtmInt(n) => @lib.int(n)
    AtmStr(s) => @lib.qstring(s)
  }
}

///|
/// [pr_name]
fn t2print_pr_name(na : @kernel.Name) -> @lib.Pp {
  match na {
    Name(id) => @lib.str(id)
    Anonymous => @lib.str("_")
  }
}

///|
/// [find_constructor n empty def]
fn t2print_find_constructor(
  n : Int,
  empty : Bool,
  def : @list.List[(@lib.UserWarn?, String, @list.List[GlbTypexpr[Int]])],
) -> (@lib.UserWarn?, String, @list.List[GlbTypexpr[Int]]) {
  let mut n = n
  let mut def = def
  while true {
    match def {
      Empty => abort("Tac2print.find_constructor: assertion failed")
      More(ans, tail=rem) =>
        match ans.2 {
          Empty =>
            if empty {
              if n == 0 {
                return ans
              } else {
                n = n - 1
                def = rem
              }
            } else {
              def = rem
            }
          More(_) =>
            if !empty {
              if n == 0 {
                return ans
              } else {
                n = n - 1
                def = rem
              }
            } else {
              def = rem
            }
        }
    }
  }
  abort("unreachable")
}

///|
/// [pr_internal_constructor tpe n is_const]
pub fn pr_internal_constructor(
  tpe : @kernel.KerName,
  n : Int,
  is_const : Bool,
) -> @lib.Pp raise {
  let data = match interp_type(tpe) {
    (_, GTydAlg(data)) => data
    _ => abort("Tac2print.pr_internal_constructor: assertion failed")
  }
  let (_, id, _) = t2print_find_constructor(
    n,
    is_const,
    data.galg_constructors,
  )
  let kn = t2print_change_kn_label(tpe, id)
  pr_constructor(kn)
}

///|
/// [order_branches cbr nbr def]
fn t2print_order_branches(
  cbr : Array[GlbTacexpr],
  nbr : Array[(Array[@kernel.Name], GlbTacexpr)],
  def : @list.List[(@lib.UserWarn?, String, @list.List[GlbTypexpr[Int]])],
) -> @list.List[(String, @list.List[@kernel.Name], GlbTacexpr)] {
  fn order(
    cidx : Int,
    nidx : Int,
    def : @list.List[(@lib.UserWarn?, String, @list.List[GlbTypexpr[Int]])],
  ) -> @list.List[(String, @list.List[@kernel.Name], GlbTacexpr)] {
    match def {
      Empty => @list.List([])
      More((_, id, Empty), tail=rem) => {
        let ans = order(cidx + 1, nidx, rem)
        ans.prepend((id, @list.List([]), cbr[cidx]))
      }
      More((_, id, More(_)), tail=rem) => {
        let ans = order(cidx, nidx + 1, rem)
        let (vars, e) = nbr[nidx]
        ans.prepend((id, @list.List(vars[:]), e))
      }
    }
  }

  order(0, 0, def)
}

///|
/// [('a, 'b) factorization]
priv enum T2printFactorization[A, B] {
  FullList(@list.List[A])
  ListPrefix(@list.List[A], A)
  FactOther(B)
}

///|
/// [pr_factorized_constructor pr_rec lvl tpe f]
fn[A] t2print_pr_factorized_constructor(
  pr_rec : (ExpLevel, A) -> @lib.Pp raise,
  lvl : ExpLevel,
  tpe : @kernel.KerName,
  f : T2printFactorization[A, (Int, @list.List[A])],
) -> @lib.Pp raise {
  match f {
    FullList(l) => {
      let pr = e => pr_rec(E4, e)
      @lib.hov(
        2,
        @lib.str("[") +
        t2print_prlist_with_sep(@lib.pr_semicolon, pr, l.rev()) +
        @lib.str("]"),
      )
    }
    ListPrefix(l, e) => {
      let paren = match lvl {
        E0 | E1 | E2 => t2print_paren
        E3 | E4 | E5 => t2print_noparen
      }
      let pr = e => pr_rec(E1, e)
      let pr_cons = () => @lib.spc() + @lib.str("::") + @lib.spc()
      paren(
        @lib.hov(2, t2print_prlist_with_sep(pr_cons, pr, l.prepend(e).rev())),
      )
    }
    FactOther((n, cl)) => {
      let (_, data) = interp_type(tpe)
      match data {
        GTydDef(None) => @lib.str("<abstr>")
        GTydAlg(_) => {
          let paren = match lvl {
            E0 => if cl.is_empty() { t2print_noparen } else { t2print_paren }
            E1 | E2 | E3 | E4 | E5 => t2print_noparen
          }
          let cstr = pr_internal_constructor(tpe, n, cl.is_empty())
          let cl = match cl {
            Empty => @lib.mt()
            _ => @lib.spc() + t2print_pr_sequence(e => pr_rec(E0, e), cl)
          }
          paren(@lib.hov(2, cstr + cl))
        }
        GTydRec(def) => {
          let args = t2print_list_combine(def, cl)
          let pr_arg = (p : ((String, Bool, GlbTypexpr[Int]), A)) => {
            let ((id, _, _), arg) = p
            let kn = t2print_change_kn_label(tpe, id)
            let pparg = pr_rec(E1, arg)
            pr_projection(kn) +
            @lib.spc() +
            @lib.str(":=") +
            @lib.spc() +
            pparg
          }
          let args = t2print_prlist_with_sep(@lib.pr_semicolon, pr_arg, args)
          @lib.hv(0, @lib.str("{") + @lib.spc() + args + @lib.spc() + @lib.str("}"))
        }
        GTydDef(_) | GTydOpn =>
          abort("Tac2print.pr_factorized_constructor: assertion failed")
      }
    }
  }
}

///|
/// The local [pr_pat] of [pr_partial_pat_gen].
fn t2print_pr_pat(lvl : ExpLevel, pat : PartialPat) -> @lib.Pp raise {
  match pat.v {
    PPVar(x) => t2print_pr_name(x)
    PPAtom(a) => t2print_pr_atom(a)
    PPAs(p, x) => {
      let paren = match lvl {
        E0 => t2print_paren
        E1 | E2 | E3 | E4 | E5 => t2print_noparen
      }
      let pp = t2print_pr_pat(E1, p)
      paren(
        @lib.hv(
          0,
          pp + @lib.spc() + @lib.str("as") + @lib.spc() + @lib.str(x),
        ),
      )
    }
    PPRef({ ctyp: None, cnargs: 0, .. }, _) => @lib.str("()")
    PPRef({ ctyp: None, .. }, args) => {
      let paren = match lvl {
        E0 | E1 => t2print_paren
        E2 | E3 | E4 | E5 => t2print_noparen
      }
      paren(t2print_prlist_with_sep(@lib.pr_comma, p => t2print_pr_pat(E1, p), args))
    }
    PPRef({ cindx: Open(kn), .. }, args) => {
      let paren = match lvl {
        E0 => t2print_paren
        E1 | E2 | E3 | E4 | E5 => t2print_noparen
      }
      let c = pr_constructor(kn)
      paren(
        @lib.hov(
          0,
          c + @lib.spc() + t2print_pr_sequence(p => t2print_pr_pat(E0, p), args),
        ),
      )
    }
    PPRef({ ctyp: Some(ctyp), cindx: Closed(i), .. }, args) => {
      // TODO when we have patterns for records this will need an update
      let factorized = if ctyp == t2print_t_list {
        fn factorize(
          accu : @list.List[PartialPat],
          pat : PartialPat,
        ) -> (@list.List[PartialPat], PartialPat?) {
          match pat.v {
            PPRef(_, Empty) => (accu, None)
            PPRef(_, More(e, tail=More(l, tail=Empty))) =>
              factorize(accu.prepend(e), l)
            _ => (accu, Some(pat))
          }
        }

        let (l, e) = factorize(@list.List([]), pat)
        match e {
          None => FullList(l)
          Some(e) => ListPrefix(l, e)
        }
      } else {
        FactOther((i, args))
      }
      t2print_pr_factorized_constructor(t2print_pr_pat, lvl, ctyp, factorized)
    }
    PPExtension(example=None) => @lib.str("*extension*")
    PPExtension(example=Some(a)) => t2print_pr_atom(a)
    PPOr(pats) => {
      let paren = match lvl {
        E0 => t2print_paren
        E1 | E2 | E3 | E4 | E5 => t2print_noparen
      }
      paren(
        @lib.hv(
          0,
          t2print_prlist_with_sep(
            () => @lib.spc() + @lib.str("|") + @lib.spc(),
            p => t2print_pr_pat(E1, p),
            pats,
          ),
        ),
      )
    }
  }
}

///|
/// [pr_partial_pat_gen lvl pat]
fn t2print_pr_partial_pat_gen(
  lvl : ExpLevel,
  pat : PartialPat,
) -> @lib.Pp raise {
  @lib.hov(0, t2print_pr_pat(lvl, pat))
}

///|
/// [pr_partial_pat pat]
pub fn pr_partial_pat(pat : PartialPat) -> @lib.Pp raise {
  t2print_pr_partial_pat_gen(E5, pat)
}

///|
/// [partial_pat_of_glb_pat pat]: lets us share the pattern printing code.
pub fn partial_pat_of_glb_pat(pat : GlbPat) -> PartialPat {
  let pat = match pat {
    GPatVar(x) => PPVar(x)
    GPatAtm(x) => PPAtom(x)
    GPatRef(ctor, pats) => PPRef(ctor, pats.map(partial_pat_of_glb_pat))
    GPatOr(pats) => PPOr(pats.map(partial_pat_of_glb_pat))
    GPatAs(p, x) => PPAs(partial_pat_of_glb_pat(p), x)
  }
  @lib.CAst::make(pat)
}

///|
/// [pr_glb_pat pat]
fn t2print_pr_glb_pat(pat : GlbPat) -> @lib.Pp raise {
  pr_partial_pat(partial_pat_of_glb_pat(pat))
}

///|
/// [avoid_glb_pat avoid pat]
fn t2print_avoid_glb_pat(
  avoid : @sorted_set.SortedSet[String],
  pat : GlbPat,
) -> @sorted_set.SortedSet[String] {
  match pat {
    GPatVar(x) => @engine.add_vname(avoid, x)
    GPatAtm(_) => avoid
    GPatRef(_, pats) => pats.fold(init=avoid, t2print_avoid_glb_pat)
    GPatOr(Empty) => abort("Tac2print.avoid_glb_pat: assertion failed")
    GPatOr(More(p, ..)) => t2print_avoid_glb_pat(avoid, p)
    GPatAs(p, x) => t2print_avoid_glb_pat(avoid.insert(x), p)
  }
}

///|
/// The local [pr_glbexpr] of [pr_glbexpr_gen].
fn t2print_pr_glbexpr(
  lvl : ExpLevel,
  avoid : @sorted_set.SortedSet[String],
  e : GlbTacexpr,
) -> @lib.Pp raise {
  match e {
    GTacAtm(atm) => t2print_pr_atom(atm)
    GTacVar(id) => @lib.str(id)
    GTacRef(gr) => pr_tacref(avoid, gr)
    GTacFun(nas, c) => {
      let avoid = nas.fold(init=avoid, @engine.add_vname)
      let nas = @lib.pr_sequence(t2print_pr_name, nas)
      let paren = match lvl {
        E0 | E1 | E2 | E3 | E4 => t2print_paren
        E5 => t2print_noparen
      }
      let ppc = t2print_pr_glbexpr(E5, avoid, c)
      paren(
        @lib.hov(
          0,
          @lib.hov(2, @lib.str("fun") + @lib.spc() + nas) +
          @lib.spc() +
          @lib.str("=>") +
          @lib.spc() +
          ppc,
        ),
      )
    }
    GTacApp(c, cl) => {
      let paren = match lvl {
        E0 => t2print_paren
        E1 | E2 | E3 | E4 | E5 => t2print_noparen
      }
      let ppcl = t2print_pr_sequence(e => t2print_pr_glbexpr(E0, avoid, e), cl)
      let ppc = t2print_pr_glbexpr(E1, avoid, c)
      paren(@lib.hov(2, ppc + @lib.spc() + ppcl))
    }
    GTacLet(isrec, bnd, e) => {
      let paren = match lvl {
        E0 | E1 | E2 | E3 | E4 => t2print_paren
        E5 => t2print_noparen
      }
      let pprec = if isrec { @lib.str("rec ") } else { @lib.mt() }
      let avoidbnd = bnd.fold(init=avoid, (avoid, b) => @engine.add_vname(
        avoid,
        b.0,
      ))
      let pr_bnd = (b : (@kernel.Name, GlbTacexpr)) => {
        let (na, e) = b
        let avoid = if isrec { avoidbnd } else { avoid }
        // negative offset: the box starts at the | in "let |x := ..."
        // but we want to print with offset 2 from the start of "let"
        let ppe = t2print_pr_glbexpr(E5, avoid, e)
        @lib.hov(
          -2 - (if isrec { 4 } else { 0 }),
          t2print_pr_name(na) + @lib.str(" :=") + @lib.spc() + ppe,
        )
      }
      let bnd = t2print_prlist_with_sep(
        () => @lib.spc() + @lib.str("with "),
        pr_bnd,
        bnd,
      )
      let ppe = t2print_pr_glbexpr(E5, avoidbnd, e)
      paren(
        @lib.v(
          0,
          @lib.hov(
            0,
            @lib.v(0, @lib.str("let ") + pprec + bnd) +
            @lib.spc() +
            @lib.str("in"),
          ) +
          @lib.spc(),
        ) +
        ppe,
      )
    }
    GTacCst(Tuple(0), _, _) => @lib.str("()")
    GTacCst(Tuple(_), _, cl) =>
      t2print_paren(
        t2print_prlist_with_sep(
          () => @lib.str(",") + @lib.spc(),
          e => t2print_pr_glbexpr(E1, avoid, e),
          cl,
        ),
      )
    GTacCst(Other(tpe), n, cl) =>
      t2print_pr_applied_constructor(lvl, avoid, tpe, n, cl)
    GTacCse(e, info, cst_br, ncst_br) => {
      let e = t2print_pr_glbexpr(E5, avoid, e)
      let br = match info {
        Other(kn) =>
          match interp_type(kn) {
            (_, GTydDef(None)) => @lib.str("<abstr>")
            (_, GTydDef(_)) | (_, GTydRec(_)) | (_, GTydOpn) =>
              abort("Tac2print.pr_glbexpr: assertion failed")
            (_, GTydAlg({ galg_constructors: def, .. })) => {
              let br = t2print_order_branches(cst_br, ncst_br, def)
              let pr_branch = (b : (
                String,
                @list.List[@kernel.Name],
                GlbTacexpr,
              )) => {
                let (cstr, vars, p) = b
                let cstr = t2print_change_kn_label(kn, cstr)
                let cstr = pr_constructor(cstr)
                let avoid = vars.fold(init=avoid, @engine.add_vname)
                let vars = match vars {
                  Empty => @lib.mt()
                  _ => @lib.spc() + @lib.pr_sequence(t2print_pr_name, vars)
                }
                let ppp = t2print_pr_glbexpr(E5, avoid, p)
                @lib.hov(
                  4,
                  @lib.str("|") +
                  @lib.spc() +
                  @lib.hov(0, cstr + vars + @lib.spc() + @lib.str("=>")) +
                  @lib.spc() +
                  @lib.hov(2, ppp),
                )
              }
              t2print_prlist_with_sep(@lib.spc, pr_branch, br)
            }
          }
        Tuple(n) => {
          let (vars, p) = if n == 0 { ([], cst_br[0]) } else { ncst_br[0] }
          let avoid = vars.fold(init=avoid, @engine.add_vname)
          let p = t2print_pr_glbexpr(E5, avoid, p)
          let vars = @lib.prvect_with_sep(
            () => @lib.str(",") + @lib.spc(),
            t2print_pr_name,
            vars[:],
          )
          @lib.hov(
            4,
            @lib.str("|") +
            @lib.spc() +
            @lib.hov(0, t2print_paren(vars) + @lib.spc() + @lib.str("=>")) +
            @lib.spc() +
            p,
          )
        }
      }
      @lib.v(
        0,
        @lib.hv(
          0,
          @lib.str("match") + @lib.spc() + e + @lib.spc() + @lib.str("with"),
        ) +
        @lib.spc() +
        br +
        @lib.spc() +
        @lib.str("end"),
      )
    }
    GTacWth(wth) => {
      let e = t2print_pr_glbexpr(E5, avoid, wth.opn_match)
      let pr_pattern = (
        c : @lib.Pp,
        self : @kernel.Name,
        vars : @lib.Pp,
        avoid : @sorted_set.SortedSet[String],
        p : GlbTacexpr,
      ) => {
        let avoid = @engine.add_vname(avoid, self)
        let self = match self {
          Anonymous => @lib.mt()
          Name(id) => @lib.spc() + @lib.str("as") + @lib.spc() + @lib.str(id)
        }
        let ppp = t2print_pr_glbexpr(E5, avoid, p)
        @lib.hov(
          4,
          @lib.str("|") +
          @lib.spc() +
          @lib.hov(0, c + vars + self + @lib.spc() + @lib.str("=>")) +
          @lib.spc() +
          @lib.hov(2, ppp),
        ) +
        @lib.spc()
      }
      let pr_branch = (b : (
        @kernel.KerName,
        (@kernel.Name, Array[@kernel.Name], GlbTacexpr),
      )) => {
        let (cstr, (self, vars, p)) = b
        let cstr = pr_constructor(cstr)
        let avoid = vars.fold(init=avoid, @engine.add_vname)
        let vars = match vars {
          [] => @lib.mt()
          vars =>
            @lib.spc() +
            @lib.pr_sequence(t2print_pr_name, @list.List(vars[:]))
        }
        pr_pattern(cstr, self, vars, avoid, p)
      }
      // [KerName.Map.bindings]: the reverse of the iteration order
      let bindings = wth.opn_branch.fold(init=@list.List([]), (acc, k, v) => acc.prepend(
        (k, v),
      ))
      let br = t2print_prlist(pr_branch, bindings)
      let (def_as, def_p) = wth.opn_default
      let def = pr_pattern(@lib.str("_"), def_as, @lib.mt(), avoid, def_p)
      let br = br + def
      @lib.v(
        0,
        @lib.hv(
          0,
          @lib.str("match") + @lib.spc() + e + @lib.spc() + @lib.str("with"),
        ) +
        @lib.spc() +
        br +
        @lib.str("end"),
      )
    }
    GTacFullMatch(e, brs) => {
      let e = t2print_pr_glbexpr(E5, avoid, e)
      let pr_one_branch = (b : (GlbPat, GlbTacexpr)) => {
        let (pat, br) = b
        let avoid = t2print_avoid_glb_pat(avoid, pat)
        let ppbr = t2print_pr_glbexpr(E5, avoid, br)
        let pppat = t2print_pr_glb_pat(pat)
        @lib.hov(
          4,
          @lib.str("|") +
          @lib.spc() +
          @lib.hov(0, pppat + @lib.spc() + @lib.str("=>")) +
          @lib.spc() +
          @lib.hov(2, ppbr),
        )
      }
      let brs = t2print_prlist_with_sep(@lib.spc, pr_one_branch, brs)
      @lib.v(
        0,
        @lib.hv(
          0,
          @lib.str("match") + @lib.spc() + e + @lib.spc() + @lib.str("with"),
        ) +
        @lib.spc() +
        brs +
        @lib.spc() +
        @lib.str("end"),
      )
    }
    GTacPrj(kn, e, n) =>
      match interp_type(kn) {
        (_, GTydDef(None)) => @lib.str("<abstr>")
        (_, GTydDef(_)) | (_, GTydAlg(_)) | (_, GTydOpn) =>
          abort("Tac2print.pr_glbexpr: assertion failed")
        (_, GTydRec(def)) => {
          let (proj, _, _) = t2print_list_nth(def, n)
          let proj = t2print_change_kn_label(kn, proj)
          let proj = pr_projection(proj)
          let e = t2print_pr_glbexpr(E0, avoid, e)
          @lib.hov(0, e + @lib.str(".") + t2print_paren(proj))
        }
      }
    GTacSet(kn, e, n, r) =>
      match interp_type(kn) {
        (_, GTydDef(None)) => @lib.str("<abstr>")
        (_, GTydDef(_)) | (_, GTydAlg(_)) | (_, GTydOpn) =>
          abort("Tac2print.pr_glbexpr: assertion failed")
        (_, GTydRec(def)) => {
          let (proj, _, _) = t2print_list_nth(def, n)
          let proj = t2print_change_kn_label(kn, proj)
          let proj = pr_projection(proj)
          let e = t2print_pr_glbexpr(E0, avoid, e)
          let r = t2print_pr_glbexpr(E1, avoid, r)
          @lib.hov(
            0,
            e +
            @lib.str(".") +
            t2print_paren(proj) +
            @lib.spc() +
            @lib.str(":=") +
            @lib.spc() +
            r,
          )
        }
      }
    GTacOpn(kn, Empty) => pr_constructor(kn)
    GTacOpn(kn, cl) => {
      let paren = match lvl {
        E0 => t2print_paren
        E1 | E2 | E3 | E4 | E5 => t2print_noparen
      }
      let c = pr_constructor(kn)
      paren(
        @lib.hov(
          0,
          c +
          @lib.spc() +
          t2print_pr_sequence(e => t2print_pr_glbexpr(E0, avoid, e), cl),
        ),
      )
    }
    GTacExt(arg) => {
      let tpe = interp_ml_object_id(arg.tag_id(), arg.tag_repr())
      let env = @library.Global::env()
      let sigma = @engine.EvarMap::from_env(env)
      @lib.hov(0, (tpe.ml_print)(env, sigma, arg))
    }
    GTacPrm(prm) =>
      @lib.hov(
        0,
        @lib.str("@external") +
        @lib.spc() +
        @lib.qstring(prm.mltac_plugin) +
        @lib.spc() +
        @lib.qstring(prm.mltac_tactic),
      )
  }
}

///|
/// The local [pr_applied_constructor] of [pr_glbexpr_gen].
fn t2print_pr_applied_constructor(
  lvl : ExpLevel,
  avoid : @sorted_set.SortedSet[String],
  tpe : @kernel.KerName,
  n : Int,
  cl : @list.List[GlbTacexpr],
) -> @lib.Pp raise {
  let factorized = if tpe == t2print_t_list {
    fn factorize(
      accu : @list.List[GlbTacexpr],
      e : GlbTacexpr,
    ) -> (@list.List[GlbTacexpr], GlbTacexpr?) {
      match e {
        GTacCst(_, 0, Empty) => (accu, None)
        GTacCst(_, 0, More(e, tail=More(l, tail=Empty))) =>
          factorize(accu.prepend(e), l)
        e => (accu, Some(e))
      }
    }

    let (l, e) = factorize(@list.List([]), GTacCst(Other(tpe), n, cl))
    match e {
      None => FullList(l)
      Some(e) => ListPrefix(l, e)
    }
  } else {
    FactOther((n, cl))
  }
  t2print_pr_factorized_constructor(
    (lvl, e) => t2print_pr_glbexpr(lvl, avoid, e),
    lvl,
    tpe,
    factorized,
  )
}

///|
/// [pr_glbexpr_gen lvl ~avoid c]
pub fn pr_glbexpr_gen(
  lvl : ExpLevel,
  avoid~ : @sorted_set.SortedSet[String],
  e : GlbTacexpr,
) -> @lib.Pp raise {
  @lib.hov(0, t2print_pr_glbexpr(lvl, avoid, e))
}

///|
/// [pr_glbexpr ~avoid c]
pub fn pr_glbexpr(
  avoid~ : @sorted_set.SortedSet[String],
  e : GlbTacexpr,
) -> @lib.Pp raise {
  pr_glbexpr_gen(E5, avoid~, e)
}
