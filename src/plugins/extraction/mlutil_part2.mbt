// Port of plugins/extraction/mlutil.ml, second part: the simplification
// of ML terms (factorisation of match branches, generalized
// iota-reduction, [simpl], local prop elimination, [normalize]), the
// special treatment of fixpoints ([optimize_fix]) and the inlining
// decision ([inline]). The first part is mlutil.mbt (whose header lists
// the deviations of the whole module).
//
// Deviations (in addition to those of mlutil.mbt):
// - [match e with p -> b | exception Impossible -> h] is
//   [try e catch { Impossible => h } noraise { p => b }] (the handler
//   covers [e] only, as in OCaml).
// - [census_add]'s internal [Not_found] is an option.
// - [permut_case_fun]'s [max_int] sentinel is MoonBit's maximal [Int]
//   (it is only compared with the numbers of lambdas).
// - [manual_inline_set] ([Cset.t]) is a sorted set of [Constant]s; it is
//   only queried by membership. Its strings are valid qualified names:
//   failing to parse them aborts.

///|
/// [branch_as_fun typ (l,p,c)] tries to see branch [c] as a function [f]
/// applied to [MLcons(r,l)]. For that it transforms any [MLcons(r,l)] in
/// [MLrel 1] and raises [Impossible] if any variable in [l] occurs outside
/// such a [MLcons].
fn branch_as_fun(typ : MlType, br : MlBranch) -> MlAst raise Impossible {
  let (l, p, c) = br
  let nargs = l.length()
  let cons = match p {
    Pusual(r) => MLcons(typ, r, eta_args(nargs))
    Pcons(r, pl) => {
      let pat2rel = (p : MlPattern) => {
        match p {
          Prel(i) => MLrel(i)
          _ => raise Impossible
        }
      }
      MLcons(typ, r, pl.map(pat2rel))
    }
    _ => raise Impossible
  }
  fn genrec(n : Int32, a : MlAst) -> MlAst raise Impossible {
    match a {
      MLrel(i) as c => {
        let i_ = i - n
        if i_ < 1 {
          c
        } else if i_ > nargs {
          MLrel(i - nargs + 1)
        } else {
          raise Impossible
        }
      }
      MLcons(_) as cons_ if eq_ml_ast(cons_, ast_lift(n, cons)) => MLrel(n + 1)
      a => ast_map_lift(genrec, n, a)
    }
  }

  genrec(0, c)
}

///|
/// [branch_as_cst (l,p,c)] tries to see branch [c] as a constant
/// independent from the pattern [MLcons(r,l)]. For that is raises
/// [Impossible] if any variable in [l] occurs in [c], and otherwise
/// returns [c] lifted to appear like a function with one arg (for
/// uniformity with [branch_as_fun]). NB: [MLcons(r,l)] might occur
/// nonetheless in [c], but only when [l] is empty, i.e. when [r] is a
/// constant constructor.
fn branch_as_cst(br : MlBranch) -> MlAst raise Impossible {
  let (l, _, c) = br
  let n = l.length()
  if ast_occurs_itvl(1, n, c) {
    raise Impossible
  }
  ast_lift(1 - n, c)
}

// A branch [MLcons(r,l)->c] can be seen at the same time as a function
// branch and a constant branch, either because:
// - [MLcons(r,l)] doesn't occur in [c]. For example : "A -> B"
// - this constructor is constant (i.e. [l] is empty). For example "A -> A"
// When searching for the best factorisation below, we'll try both.

// The following structure allows recording which element occurred at
// what position, and then finally return the most frequent element and
// its positions.

///|
/// [census_add h k i]
fn census_add(
  h : Ref[@list.List[(MlAst, @sorted_set.SortedSet[Int32])]],
  k : MlAst,
  i : Int32,
) -> Unit {
  fn add(
    k : MlAst,
    v : Int32,
    l : @list.List[(MlAst, @sorted_set.SortedSet[Int32])],
  ) -> @list.List[(MlAst, @sorted_set.SortedSet[Int32])]? {
    match l {
      Empty => None
      More((k_, s) as p, tail=l) =>
        if eq_ml_ast(k, k_) {
          Some(l.prepend((k_, s.insert(v))))
        } else {
          match add(k, v, l) {
            Some(l) => Some(l.prepend(p))
            None => None
          }
        }
    }
  }

  match add(k, i, h.val) {
    Some(l) => h.val = l
    None => h.val = h.val.prepend((k, @sorted_set.SortedSet::singleton(i)))
  }
}

///|
/// [census_max h]
fn census_max(
  h : Ref[@list.List[(MlAst, @sorted_set.SortedSet[Int32])]],
) -> (MlAst, @sorted_set.SortedSet[Int32]) {
  let mut len = 0
  let mut lst = @sorted_set.SortedSet::empty()
  let mut elm = MLaxiom("should not appear")
  h.val.each(es => {
    let (e, s) = es
    let n = s.length()
    if n > len {
      len = n
      lst = s
      elm = e
    }
  })
  (elm, lst)
}

///|
/// [is_opt_pat (_,p,_)]
fn is_opt_pat(br : MlBranch) -> Bool {
  match br.1 {
    Prel(_) | Pwild => true
    _ => false
  }
}

///|
/// [factor_branches o typ br]: return the longest possible list of
/// branches that have the same factorization, either as a function or as
/// a constant.
fn factor_branches(
  o : OptFlag,
  typ : MlType,
  br : Array[MlBranch],
) -> (MlAst, @sorted_set.SortedSet[Int32])? {
  if br.iter().any(is_opt_pat) {
    None // already optimized
  } else {
    let h = Ref(@list.List([]))
    for i in 0..<br.length() {
      if o.opt_case_idr {
        census_add(h, branch_as_fun(typ, br[i]), i) catch {
          Impossible => ()
        }
      }
      if o.opt_case_cst {
        census_add(h, branch_as_cst(br[i]), i) catch {
          Impossible => ()
        }
      }
    }
    let (br_factor, br_set) = census_max(h)
    let n = br_set.length()
    if n == 0 {
      None
    } else if br.length() >= 2 && n < 2 {
      None
    } else {
      Some((br_factor, br_set))
    }
  }
}

// If all branches are functions, try to permute the case and the
// functions.

///|
/// [merge_ids ids ids']
fn merge_ids(
  ids : @list.List[MlIdent],
  ids_ : @list.List[MlIdent],
) -> @list.List[MlIdent] {
  match (ids, ids_) {
    (Empty, l) => l
    (l, Empty) => l
    (More(i, tail=ids), More(i_, tail=ids_)) =>
      merge_ids(ids, ids_).prepend(if i is Dummy { i_ } else { i })
  }
}

///|
/// [is_exn]
fn is_exn(a : MlAst) -> Bool {
  a is MLexn(_)
}

///|
/// [permut_case_fun br acc]
fn permut_case_fun(
  br : Array[MlBranch],
  _acc : @list.List[MlIdent],
) -> (@list.List[MlIdent], Array[MlBranch]) {
  let max_int = 2147483647
  let mut nb = max_int
  br.each(b => {
    let (ids, c) = collect_lams(b.2)
    let n = ids.length()
    if n < nb && !is_exn(c) {
      nb = n
    }
  })
  if nb == max_int || nb == 0 {
    (@list.List([]), br)
  } else {
    let br = br.copy()
    let mut ids = @list.List([])
    for i in 0..<br.length() {
      let (l, p, t) = br[i]
      let local_nb = nb_lams(t)
      if local_nb < nb {
        // t = MLexn ...
        br[i] = (l, p, remove_n_lams(local_nb, t))
      } else {
        let (local_ids, t) = collect_n_lams(nb, t)
        ids = merge_ids(ids, local_ids)
        br[i] = (l, p, permut_rels(nb, l.length(), t))
      }
    }
    (ids, br)
  }
}

// Generalized iota-reduction.
//
// Definition of a generalized iota-redex: it's a [MLcase(e,br)] where the
// head [e] is a [MLcons] or made of [MLcase]'s with [MLcons] as leaf
// branches. A generalized iota-redex is transformed into beta-redexes.

///|
/// [iota_red i lift br (typ,r,a)]: we try to simplify a
/// [MLcase(_,MLcons(typ,r,a),br)]. Argument [i] is the branch we
/// consider, we should lift what comes from [br] by [lift].
fn iota_red(
  i : Int32,
  lift : Int32,
  br : Array[MlBranch],
  cons : (MlType, Global, @list.List[MlAst]),
) -> MlAst raise Impossible {
  let (typ, r, a) = cons
  if i >= br.length() {
    raise Impossible
  }
  let (ids, p, c) = br[i]
  match p {
    Pusual(r_) | Pcons(r_, _) if !eq_global(r_, r) =>
      iota_red(i + 1, lift, br, cons)
    Pusual(_) => {
      let c = named_lams(ids.rev(), c)
      let c = ast_lift(lift, c)
      MLapp(c, a)
    }
    Prel(1) if ids.length() == 1 => {
      let c = MLlam(ids.unsafe_head(), c)
      let c = ast_lift(lift, c)
      MLapp(c, @list.List::singleton(MLcons(typ, r, a)))
    }
    Pwild if ids.is_empty() => ast_lift(lift, c)
    _ => raise Impossible // TODO: handle some more cases
  }
}

///|
/// [iota_gen br hd]: an extension of [iota_red] where we allow to
/// traverse matches in the head of the first match.
fn iota_gen(br : Array[MlBranch], hd : MlAst) -> MlAst raise Impossible {
  fn iota(k : Int32, a : MlAst) -> MlAst raise Impossible {
    match a {
      MLcons(typ, r, a) => iota_red(0, k, br, (typ, r, a))
      MLcase(typ, e, br_) => {
        let new_br = br_.map(b => (b.0, b.1, iota(k + b.0.length(), b.2)))
        MLcase(typ, e, new_br)
      }
      _ => raise Impossible
    }
  }

  iota(0, hd)
}

///|
/// [is_atomic]
fn is_atomic(a : MlAst) -> Bool {
  match a {
    MLrel(_) | MLglob(_) | MLexn(_) | MLdummy(_) => true
    _ => false
  }
}

///|
/// [is_imm_apply]
fn is_imm_apply(a : MlAst) -> Bool {
  a is MLapp(MLrel(1), _)
}

///|
/// [Scanf.sscanf s "%d%!"] on the rest [s] of a string: an optionally
/// signed decimal integer ([_] allowed after the first digit) fitting
/// OCaml's [int], then the end of the string.
fn mlu_scan_int_eof(s : StringView) -> Bool {
  let chars = s.iter().collect()
  let mut pos = 0
  let mut neg = false
  if pos < chars.length() && (chars[pos] == '-' || chars[pos] == '+') {
    neg = chars[pos] == '-'
    pos += 1
  }
  if !(pos < chars.length() && chars[pos] >= '0' && chars[pos] <= '9') {
    return false
  }
  // OCaml's [int] is 63-bit: [-2^62, 2^62-1]
  let limit : Int64 = 1L << 62
  let mut v : Int64 = 0L
  while pos < chars.length() &&
        ((chars[pos] >= '0' && chars[pos] <= '9') || chars[pos] == '_') {
    if chars[pos] != '_' {
      let d = (chars[pos].to_int() - '0'.to_int()).to_int64()
      // [v * 10 + d > limit], checked before computing it (no Int64
      // overflow)
      if v > (limit - d) / 10L {
        // out of the range of [int]: [Scan_failure]
        return false
      }
      v = v * 10L + d
    }
    pos += 1
  }
  if neg {
    if v > limit {
      return false
    }
  } else if v >= limit {
    return false
  }
  pos == chars.length()
}

///|
/// [is_program_branch]: Program creates a let-in named
/// "program_branch_NN" for each branch of match. Unfolding them leads to
/// more natural code (and more dummy removal).
fn is_program_branch(id : MlIdent) -> Bool {
  match id {
    Tmp(_) | Dummy => false
    Id(s) =>
      if s.has_prefix("program_branch_") {
        mlu_scan_int_eof(s[:]["program_branch_".length():])
      } else {
        false
      }
  }
}

///|
/// [expand_linear_let o id e]
fn expand_linear_let(o : OptFlag, id : MlIdent, e : MlAst) -> Bool {
  o.opt_lin_let || is_tmp(id) || is_program_branch(id) || is_imm_apply(e)
}

// The main simplification function.
//
// Some beta-iota reductions + simplifications.

///|
/// [unmagic]
fn unmagic(a : MlAst) -> MlAst {
  match a {
    MLmagic(e) => unmagic(e)
    e => e
  }
}

///|
/// [is_magic]
fn is_magic(a : MlAst) -> Bool {
  a is MLmagic(_)
}

///|
/// [magic_hd a]
fn magic_hd(a : @list.List[MlAst]) -> @list.List[MlAst] {
  match a {
    More(MLmagic(_), ..) => a
    More(e, tail=a) => a.prepend(MLmagic(e))
    Empty => abort("magic_hd: assert false")
  }
}

///|
/// [List.tl a] of [simpl_app] (invariant: [a] is non-empty).
fn mlu_list_tl(a : @list.List[MlAst]) -> @list.List[MlAst] {
  match a {
    More(_, tail=a) => a
    Empty => abort("List.tl: invariant of simpl_app")
  }
}

///|
/// [simpl o a]
fn simpl(o : OptFlag, a : MlAst) -> MlAst {
  match a {
    MLapp(f, Empty) => simpl(o, f)
    MLapp(MLapp(f, a), a_) => simpl(o, MLapp(f, a + a_))
    MLapp(f, a) => {
      // When the head of the application is magic, no need for magic on args
      let a = if is_magic(f) { a.map(unmagic) } else { a }
      let f = simpl(o, f)
      simpl_app(o, a.map(t => simpl(o, t)), f)
    }
    MLcase(typ, e, br) => {
      let br = br.map(b => (b.0, b.1, simpl(o, b.2)))
      simpl_case(o, typ, br, simpl(o, e))
    }
    MLletin(Dummy, _, e) => simpl(o, ast_pop(e))
    MLletin(id, c, e) => {
      let e = simpl(o, e)
      if is_atomic(c) ||
        is_atomic(e) ||
        ({
          let n = nb_occur_match(e)
          n == 0 || (n == 1 && expand_linear_let(o, id, e))
        }) {
        simpl(o, ast_subst(c, e))
      } else {
        MLletin(id, simpl(o, c), e)
      }
    }
    MLfix(i, ids, c) => {
      let n = ids.length()
      if ast_occurs_itvl(1, n, c[i]) {
        MLfix(i, ids, c.map(t => simpl(o, t)))
      } else {
        simpl(o, ast_lift(-n, c[i])) // Dummy fixpoint
      }
    }
    MLmagic(MLmagic(_) as e) => simpl(o, e)
    MLmagic(MLapp(f, l)) => simpl(o, MLapp(MLmagic(f), l))
    MLmagic(MLletin(id, c, e)) => simpl(o, MLletin(id, c, MLmagic(e)))
    MLmagic(MLcase(typ, e, br)) => {
      let br_ = br.map(b => (b.0, b.1, MLmagic(b.2)))
      simpl(o, MLcase(typ, e, br_))
    }
    MLmagic(MLdummy(_) as e) if lang() is Haskell => e
    MLmagic(MLexn(_) as e) => e
    MLlam(_) as e =>
      match atomic_eta_red(e) {
        Some(e_) => e_
        None => ast_map(t => simpl(o, t), e)
      }
    a => ast_map(t => simpl(o, t), a)
  }
}

///|
/// [simpl_app o a f]: invariant : list [a] of arguments is non-empty.
fn simpl_app(o : OptFlag, a : @list.List[MlAst], f : MlAst) -> MlAst {
  match f {
    MLlam(Dummy, t) => simpl(o, MLapp(ast_pop(t), mlu_list_tl(a)))
    MLlam(id, t) =>
      // Beta redex
      match nb_occur_match(t) {
        0 => simpl(o, MLapp(ast_pop(t), mlu_list_tl(a)))
        1 if is_tmp(id) || o.opt_lin_beta =>
          simpl(o, MLapp(ast_subst(a.unsafe_head(), t), mlu_list_tl(a)))
        _ => {
          let a_ = mlu_list_tl(a).map(x => ast_lift(1, x))
          simpl(o, MLletin(id, a.unsafe_head(), MLapp(t, a_)))
        }
      }
    MLmagic(MLlam(id, t)) =>
      // When we've at least one argument, we permute the magic and the
      // lambda, to simplify things a bit (see #2795). Alas, the 1st
      // argument must also be magic then.
      simpl_app(o, magic_hd(a), MLlam(id, MLmagic(t)))
    MLletin(id, e1, e2) if o.opt_let_app =>
      // Application of a letin: we push arguments inside
      MLletin(id, e1, simpl(o, MLapp(e2, a.map(x => ast_lift(1, x)))))
    MLcase(typ, e, br) if o.opt_case_app => {
      // Application of a case: we push arguments inside
      let br_ = br.map(b => {
        let (l, p, t) = b
        let k = l.length()
        let a_ = a.map(x => ast_lift(k, x))
        (l, p, simpl(o, MLapp(t, a_)))
      })
      simpl(o, MLcase(typ, e, br_))
    }
    MLdummy(_) | MLexn(_) as e => e
    // We just discard arguments in those cases.
    f => MLapp(f, a)
  }
}

///|
/// [simpl_case o typ br e]: invariant : all empty matches should now be
/// [MLexn].
fn simpl_case(
  o : OptFlag,
  typ : MlType,
  br : Array[MlBranch],
  e : MlAst,
) -> MlAst {
  let redex = try {
    // Generalized iota-redex
    if !o.opt_case_iot {
      raise Impossible
    }
    Some(iota_gen(br, e))
  } catch {
    Impossible => None
  }
  match redex {
    Some(a) => simpl(o, a)
    None => {
      // Swap the case and the lam if possible
      let (ids, br) = if o.opt_case_fun {
        permut_case_fun(br, @list.List([]))
      } else {
        (@list.List([]), br)
      }
      let n = ids.length()
      if n != 0 {
        simpl(o, named_lams(ids, MLcase(typ, ast_lift(n, e), br)))
        // Can we merge several branches as the same constant or function ?
      } else if lang() is Scheme || is_custom_match(br) {
        MLcase(typ, e, br)
      } else {
        match factor_branches(o, typ, br) {
          Some((f, ints)) if ints.length() == br.length() =>
            // If all branches have been factorized, we remove the match
            simpl(o, MLletin(Tmp(anonymous_name), e, f))
          Some((f, ints)) => {
            let last_br = if ast_occurs(1, f) {
              (@list.List::singleton(Tmp(anonymous_name)), Prel(1), f)
            } else {
              (@list.List([]), Pwild, ast_pop(f))
            }
            let brl_opt = []
            for i, b in br {
              if !ints.contains(i) {
                brl_opt.push(b)
              }
            }
            brl_opt.push(last_br)
            MLcase(typ, e, brl_opt)
          }
          None => MLcase(typ, e, br)
        }
      }
    }
  }
}

// Local prop elimination.
// We try to eliminate as many [prop] as possible inside an [ml_ast].

///|
/// [select_via_bl l args]: in a list, it selects only the elements
/// corresponding to a [Keep] in the boolean list [l].
fn[A] select_via_bl(l : Signature, args : @list.List[A]) -> @list.List[A] {
  match (l, args) {
    (Empty, _) => args
    (More(Keep, tail=l), More(a, tail=args)) =>
      select_via_bl(l, args).prepend(a)
    (More(Kill(_), tail=l), More(_, tail=args)) => select_via_bl(l, args)
    _ => abort("select_via_bl: assert false")
  }
}

///|
/// [is_impl_kill]
fn is_impl_kill(s : Sign) -> Bool {
  s is Kill(Kimplicit(_))
}

///|
/// [kill_some_lams bl (ids,c)] removes some head lambdas according to the
/// signature [bl]. This list is build on the identifier list model:
/// outermost lambda is on the right. [Rels] corresponding to removed
/// lambdas are not supposed to occur (except maybe in the case of
/// Kimplicit), and the other [Rels] are made correct via a [gen_subst].
/// Output is not directly a [ml_ast], compose with [named_lams] if needed.
pub fn kill_some_lams(
  bl : Signature,
  idsc : (@list.List[MlIdent], MlAst),
) -> (@list.List[MlIdent], MlAst) {
  let (ids, c) = idsc
  let n = bl.length()
  let n_ = bl.fold(init=0, (n, b) => if b is Keep { n + 1 } else { n })
  if n == n_ {
    (ids, c)
  } else if n_ == 0 && !bl.any(is_impl_kill) {
    (@list.List([]), ast_lift(-n, c))
  } else {
    let v : Array[MlAst?] = Array::make(n, None)
    fn parse_ids(i : Int32, j : Int32, l : Signature) -> Unit {
      match l {
        Empty => ()
        More(Keep, tail=l) => {
          v[i] = Some(MLrel(j))
          parse_ids(i + 1, j + 1, l)
        }
        More(Kill(Kimplicit(_) as k), tail=l) => {
          v[i] = Some(MLdummy(k))
          parse_ids(i + 1, j, l)
        }
        More(Kill(_), tail=l) => parse_ids(i + 1, j, l)
      }
    }

    parse_ids(0, 1, bl)
    // OCaml evaluates the pair right to left (both are pure)
    let c = gen_subst(v, n_ - n, c)
    (select_via_bl(bl, ids), c)
  }
}

///|
/// [merge_implicits ids s]
fn merge_implicits(ids : @list.List[MlIdent], s : Signature) -> Signature {
  match (ids, s) {
    (Empty, _) => @list.List([])
    (_, Empty) => ids.map(sign_of_id)
    (More(Dummy, tail=ids), More(_, tail=s)) =>
      merge_implicits(ids, s).prepend(Kill(Kprop))
    (More(_, tail=ids), More(Kill(Kimplicit(_)) as k, tail=s)) =>
      merge_implicits(ids, s).prepend(k)
    (More(_, tail=ids), More(_, tail=s)) =>
      merge_implicits(ids, s).prepend(Keep)
  }
}

///|
/// [kill_dummy_lams sign c] uses the last function to kill the lambdas
/// corresponding to a [dummy_name]. It can raise [Impossible] if there is
/// nothing to do, or if there is no lambda left at all. In addition, it
/// now accepts a signature that may mention some implicits.
fn kill_dummy_lams(
  sign : Signature,
  c : MlAst,
) -> ((@list.List[MlIdent], Signature), MlAst) raise Impossible {
  let (ids, c) = collect_lams(c)
  let bl = merge_implicits(ids, sign.rev())
  if !bl.any(b => b is Keep) {
    raise Impossible
  }
  fn fst_kill(n : Int32, bl : Signature) -> Int32 raise Impossible {
    match bl {
      Empty => raise Impossible
      More(Kill(_), ..) => n
      More(Keep, tail=bl) => fst_kill(n + 1, bl)
    }
  }

  let fk = fst_kill(0, bl) - 1
  let skip = if fk > 0 { fk } else { 0 }
  let (ids_skip, ids) = mlu_list_chop(skip, ids)
  let (_, bl) = mlu_list_chop(skip, bl)
  let c = named_lams(ids_skip, c)
  let (ids_, c) = kill_some_lams(bl, (ids, c))
  ((ids, bl), named_lams(ids_, c))
}

///|
/// [eta_expansion_sign s (ids,c)] takes a function [fun idn ... id1 -> c]
/// and a signature [s] and builds a eta-long version. For example, if
/// [s = [Keep;Keep;Kill Prop;Keep]] then the output is :
/// [fun idn ... id1 x x _ x -> (c' 4 3 __ 1)] with [c' = lift 4 c].
fn eta_expansion_sign(
  s : Signature,
  idsc : (@list.List[MlIdent], MlAst),
) -> (@list.List[MlIdent], MlAst) {
  let (ids, c) = idsc
  fn abs(
    ids : @list.List[MlIdent],
    rels : @list.List[MlAst],
    i : Int32,
    l : Signature,
  ) -> (@list.List[MlIdent], MlAst) {
    match l {
      Empty => {
        let a = rels.rev_map(x => {
          match x {
            MLrel(x) => MLrel(i - x)
            a => a
          }
        })
        (ids, MLapp(ast_lift(i - 1, c), a))
      }
      More(Keep, tail=l) =>
        abs(ids.prepend(anonymous()), rels.prepend(MLrel(i)), i + 1, l)
      More(Kill(k), tail=l) =>
        abs(ids.prepend(Dummy), rels.prepend(MLdummy(k)), i + 1, l)
    }
  }

  abs(ids, @list.List([]), 1, s)
}

///|
/// [case_expunge s e]: if [s = [b1; ... ; bn]] then [case_expunge]
/// decomposes [e] in [n] lambdas (with eta-expansion if needed) and
/// removes all dummy lambdas corresponding to [Kill _] in [s].
pub fn case_expunge(s : Signature, e : MlAst) -> (@list.List[MlIdent], MlAst) {
  let m = s.length()
  let n = nb_lams(e)
  let p = if m <= n {
    collect_n_lams(m, e)
  } else {
    eta_expansion_sign(mlu_list_skipn(n, s), collect_lams(e))
  }
  kill_some_lams(s.rev(), p)
}

///|
/// [term_expunge s (ids,c)] takes a function [fun idn ... id1 -> c] and a
/// signature [s] and remove dummy lams. The difference with
/// [case_expunge] is that we here leave one dummy lambda if all lambdas
/// are logical dummy and the target language is strict.
pub fn term_expunge(
  s : Signature,
  idsc : (@list.List[MlIdent], MlAst),
) -> MlAst {
  let (ids, c) = idsc
  if s.is_empty() {
    c
  } else {
    let (ids, c) = kill_some_lams(s.rev(), (ids, c))
    if ids.is_empty() &&
      !(lang() is Haskell) &&
      sign_kind(s) is UnsafeLogicalSig {
      MLlam(Dummy, ast_lift(1, c))
    } else {
      named_lams(ids, c)
    }
  }
}

///|
/// [kill_dummy_args (ids,bl) r t] looks for occurrences of [MLrel r] in
/// [t] and purge the args of [MLrel r] corresponding to a [Kill] in [bl].
/// It makes eta-expansion if needed.
fn kill_dummy_args(
  idsbl : (@list.List[MlIdent], Signature),
  r : Int32,
  t : MlAst,
) -> MlAst {
  let (ids, bl) = idsbl
  let m = ids.length()
  let sign = bl.rev()
  fn found(n : Int32, a : MlAst) -> Bool {
    match a {
      MLrel(r_) if r_ == r + n => true
      MLmagic(e) => found(n, e)
      _ => false
    }
  }

  fn killrec(n : Int32, a : MlAst) -> MlAst {
    match a {
      MLapp(e, a) if found(n, e) => {
        let d = m - a.length()
        let k = if d > 0 { d } else { 0 }
        let a = a.map(x => killrec(n, x))
        let a = a.map(x => ast_lift(k, x))
        let a = select_via_bl(sign, a + eta_args(k))
        named_lams(mlu_list_firstn(k, ids), MLapp(ast_lift(k, e), a))
      }
      e if found(n, e) => {
        let a = select_via_bl(sign, eta_args(m))
        named_lams(ids, MLapp(ast_lift(m, e), a))
      }
      e => ast_map_lift(killrec, n, e)
    }
  }

  killrec(0, t)
}

// The main function for local [dummy] elimination.

///|
/// [sign_of_args a]
fn sign_of_args(a : @list.List[MlAst]) -> Signature {
  a.map(x => {
    match x {
      MLdummy(k) => Kill(k)
      _ => Keep
    }
  })
}

///|
/// [kill_dummy]
fn kill_dummy(a : MlAst) -> MlAst {
  match a {
    MLfix(i, fi, c) =>
      try kill_dummy_fix(i, c, @list.List([])) catch {
        Impossible => MLfix(i, fi, c.map(kill_dummy))
      } noraise {
        (k, c) => ast_subst(MLfix(i, fi, c), kill_dummy_args(k, 1, MLrel(1)))
      }
    MLapp(MLfix(i, fi, c), a) => {
      let a = a.map(kill_dummy)
      // Heuristics: if some arguments are implicit args, we try to
      // eliminate the corresponding arguments of the fixpoint
      try kill_dummy_fix(i, c, sign_of_args(a)) catch {
        Impossible => MLapp(MLfix(i, fi, c.map(kill_dummy)), a)
      } noraise {
        (k, c) => {
          let fake = MLapp(MLrel(1), a.map(x => ast_lift(1, x)))
          let fake_ = kill_dummy_args(k, 1, fake)
          ast_subst(MLfix(i, fi, c), fake_)
        }
      }
    }
    MLletin(id, MLfix(i, fi, c), e) =>
      try kill_dummy_fix(i, c, @list.List([])) catch {
        Impossible =>
          MLletin(id, MLfix(i, fi, c.map(kill_dummy)), kill_dummy(e))
      } noraise {
        (k, c) => {
          let e = kill_dummy(kill_dummy_args(k, 1, e))
          MLletin(id, MLfix(i, fi, c), e)
        }
      }
    MLletin(id, c, e) => {
      let c = kill_dummy(c)
      try kill_dummy_lams(@list.List([]), c) catch {
        Impossible => MLletin(id, c, kill_dummy(e))
      } noraise {
        (k, c) => {
          let e = kill_dummy(kill_dummy_args(k, 1, e))
          if is_atomic(c) {
            ast_subst(c, e)
          } else {
            MLletin(id, c, e)
          }
        }
      }
    }
    a => ast_map(kill_dummy, a)
  }
}

///|
/// [kill_dummy_hd]: similar function, but acting only on head lambdas and
/// let-ins.
fn kill_dummy_hd(a : MlAst) -> MlAst {
  match a {
    MLlam(id, e) => MLlam(id, kill_dummy_hd(e))
    MLletin(id, c, e) =>
      try kill_dummy_lams(@list.List([]), kill_dummy_hd(c)) catch {
        Impossible => MLletin(id, kill_dummy(c), kill_dummy_hd(e))
      } noraise {
        (k, c) => {
          let e = kill_dummy_hd(kill_dummy_args(k, 1, e))
          let c = kill_dummy(c)
          if is_atomic(c) {
            ast_subst(c, e)
          } else {
            MLletin(id, c, e)
          }
        }
      }
    a => a
  }
}

///|
/// [kill_dummy_fix i c s]
fn kill_dummy_fix(
  i : Int32,
  c : Array[MlAst],
  s : Signature,
) -> ((@list.List[MlIdent], Signature), Array[MlAst]) raise Impossible {
  let n = c.length()
  let (k, ci) = kill_dummy_lams(s, kill_dummy_hd(c[i]))
  let c = c.copy()
  c[i] = ci
  for j in 0..<n {
    c[j] = kill_dummy(kill_dummy_args(k, n - i, c[j]))
  }
  (k, c)
}

// Putting things together.

///|
/// [normalize a]
pub fn normalize(a : MlAst) -> MlAst {
  let o = optims()
  for a = a {
    let a_ = if o.opt_kill_dum { kill_dummy(simpl(o, a)) } else { simpl(o, a) }
    if eq_ml_ast(a, a_) {
      break a
    } else {
      continue a_
    }
  }
}

// Special treatment of fixpoint for pretty-printing purpose.

///|
/// [general_optimize_fix f ids n args m c]
fn general_optimize_fix(
  f : String,
  ids : @list.List[MlIdent],
  n : Int32,
  args : @list.List[MlAst],
  m : Int32,
  c : MlAst,
) -> MlAst raise Impossible {
  let v = Array::makei(n, i => i)
  let aux = (i : Int32, a : MlAst) => {
    match a {
      MLrel(j) if v[j - 1] >= 0 =>
        if ast_occurs(j + 1, c) {
          raise Impossible
        } else {
          v[j - 1] = -i - 1
        }
      _ => raise Impossible
    }
  }
  let mut i = 0
  for a in args {
    aux(i, a)
    i += 1
  }
  let args_f = @list.List(v).rev_map(i => MLrel(i + m + 1))
  let new_f = anonym_tmp_lams(MLapp(MLrel(n + m + 1), args_f), m)
  let new_c = named_lams(ids, normalize(MLapp(ast_subst(new_f, c), args)))
  MLfix(0, [f], [new_c])
}

///|
/// [optimize_fix a]
pub fn optimize_fix(a : MlAst) -> MlAst {
  if !optims().opt_fix_fun {
    a
  } else {
    let (ids, a_) = collect_lams(a)
    let n = ids.length()
    if n == 0 {
      a
    } else {
      match a_ {
        MLfix(_, [f], [c]) => {
          let new_f = MLapp(MLrel(n + 1), eta_args(n))
          let new_c = named_lams(ids, normalize(ast_subst(new_f, c)))
          MLfix(0, [f], [new_c])
        }
        MLapp(a_, args) => {
          let m = args.length()
          match a_ {
            MLfix(_, _, _) if test_eta_args_lift(0, n, args) &&
              !ast_occurs_itvl(1, m, a_) => a_
            MLfix(_, [f], [c]) =>
              general_optimize_fix(f, ids, n, args, m, c) catch {
                Impossible => a
              }
            _ => a
          }
        }
        _ => a
      }
    }
  }
}

// Inlining.
//
// Utility functions used in the decision of inlining.

///|
/// [ml_size_branch size pv]
fn ml_size_branch(size : (MlAst) -> Int32, pv : Array[MlBranch]) -> Int32 {
  pv.fold(init=0, (a, b) => a + size(b.2))
}

///|
/// [ml_size]
fn ml_size(a : MlAst) -> Int32 {
  match a {
    MLapp(t, l) => l.length() + ml_size(t) + ml_size_list(l)
    MLlam(_, t) => 1 + ml_size(t)
    MLcons(_, _, l) | MLtuple(l) => ml_size_list(l)
    MLcase(_, t, pv) => 1 + ml_size(t) + ml_size_branch(ml_size, pv)
    MLfix(_, _, f) => ml_size_array(f)
    MLletin(_, _, t) => ml_size(t)
    MLmagic(t) => ml_size(t)
    MLparray(t, def) => ml_size_array(t) + ml_size(def)
    MLglob(_)
    | MLrel(_)
    | MLexn(_)
    | MLdummy(_)
    | MLaxiom(_)
    | MLuint(_)
    | MLfloat(_)
    | MLstring(_) => 0
  }
}

///|
/// [ml_size_list]
fn ml_size_list(l : @list.List[MlAst]) -> Int32 {
  l.fold(init=0, (a, t) => a + ml_size(t))
}

///|
/// [ml_size_array]
fn ml_size_array(a : Array[MlAst]) -> Int32 {
  a.fold(init=0, (a, t) => a + ml_size(t))
}

///|
/// [is_fix]
fn is_fix(a : MlAst) -> Bool {
  a is MLfix(_)
}

// Strictness
//
// A variable is strict if the evaluation of the whole term implies the
// evaluation of this variable. Non-strict variables can be found behind
// Match, for example. Expanding a term [t] is a good idea when it begins
// by at least one non-strict lambda, since the corresponding argument to
// [t] might be unevaluated in the expanded code.

///|
/// [exception Toplevel] (private)
priv suberror MluToplevel

///|
/// [lift n l]
fn mlu_lift(n : Int32, l : @list.List[Int32]) -> @list.List[Int32] {
  l.map(x => n + x)
}

///|
/// [pop n l]
fn mlu_pop(
  n : Int32,
  l : @list.List[Int32],
) -> @list.List[Int32] raise MluToplevel {
  l.map(x => if x <= n { raise MluToplevel } else { x - n })
}

///|
/// [List.merge Int.compare l1 l2]
fn mlu_list_merge(
  l1 : @list.List[Int32],
  l2 : @list.List[Int32],
) -> @list.List[Int32] {
  match (l1, l2) {
    (Empty, l) | (l, Empty) => l
    (More(h1, tail=t1), More(h2, tail=t2)) =>
      if h1 <= h2 {
        mlu_list_merge(t1, l2).prepend(h1)
      } else {
        mlu_list_merge(l1, t2).prepend(h2)
      }
  }
}

///|
/// [non_stricts add cand t]: returns a list of de Bruijn indices of
/// non-strict variables, or raises [Toplevel] if it has an internal
/// non-strict variable. In fact, not all variables are checked for
/// strictness, only the ones which de Bruijn index is in the candidates
/// list [cand]. The flag [add] controls the behaviour when going through
/// a lambda: should we add the corresponding variable to the candidates?
/// We use this flag to check only the external lambdas, those that will
/// correspond to arguments.
fn non_stricts(
  add : Bool,
  cand : @list.List[Int32],
  t : MlAst,
) -> @list.List[Int32] raise MluToplevel {
  match t {
    MLlam(_, t) => {
      let cand = mlu_lift(1, cand)
      let cand = if add { cand.prepend(1) } else { cand }
      mlu_pop(1, non_stricts(add, cand, t))
    }
    MLrel(n) => cand.filter(m => m != n)
    MLapp(t, l) => {
      let cand = non_stricts(false, cand, t)
      l.fold(init=cand, (c, t) => non_stricts(false, c, t))
    }
    MLcons(_, _, l) => l.fold(init=cand, (c, t) => non_stricts(false, c, t))
    MLletin(_, t1, t2) => {
      let cand = non_stricts(false, cand, t1)
      mlu_pop(1, non_stricts(add, mlu_lift(1, cand), t2))
    }
    MLfix(_, i, f) => {
      let n = i.length()
      let cand = mlu_lift(n, cand)
      let cand = f.fold(init=cand, (c, t) => non_stricts(false, c, t))
      mlu_pop(n, cand)
    }
    MLcase(_, t, v) => {
      // The only interesting case: for a variable to be non-strict, it is
      // sufficient that it appears non-strict in at least one branch, so
      // we make an union (in fact a merge).
      let cand = non_stricts(false, cand, t)
      v.fold(init=@list.List([]), (c, b) => {
        let n = b.0.length()
        let cand = mlu_lift(n, cand)
        let cand = mlu_pop(n, non_stricts(add, cand, b.2))
        mlu_list_merge(cand, c)
      })
      // [merge] may duplicates some indices, but I don't mind.
    }
    MLmagic(t) => non_stricts(add, cand, t)
    _ => cand
  }
}

///|
/// [is_not_strict t]: the real test: we are looking for internal
/// non-strict variables, so we start with no candidates, and the only
/// positive answer is via the [Toplevel] exception.
fn is_not_strict(t : MlAst) -> Bool {
  ignore(non_stricts(true, @list.List([]), t)) catch {
    MluToplevel => return true
  }
  false
}

// Inlining decision
//
// [inline_test] answers the following question: If we could inline [t]
// (the user said nothing special), should we inline ?
//
// We expand small terms with at least one non-strict variable (i.e. a
// variable that may not be evaluated).
//
// Furthermore we don't expand fixpoints.
//
// Moreover, as mentioned by X. Leroy (bug #2241), inlining a constant
// from inside an opaque module might break types. To avoid that, we
// require below that both [r] and its body are globally visible. This
// isn't fully satisfactory, since [r] might not be visible (functor), and
// anyway it might be interesting to inline [r] at least inside its own
// structure. But to be safe, we adopt this restriction for the moment.

///|
/// [inline_test r t]
fn inline_test(r : Global, t : MlAst) -> Bool {
  if !auto_inline() {
    false
  } else {
    let c = match r.glob {
      ConstRef(c) => c
      _ => abort("inline_test: assert false")
    }
    let has_body = @library.Global::env().mem_constant(c) &&
      @kernel.constant_has_body(@library.Global::lookup_constant(c))
    has_body &&
    ({
      let t1 = eta_red(t)
      let t2 = collect_lams(t1).1
      !is_fix(t2) && ml_size(t) < 12 && is_not_strict(t)
    })
  }
}

///|
/// [con_of_string s]
fn con_of_string(s : String) -> @kernel.Constant {
  let (d, id) = @library.split_dirpath(@library.dirpath_of_string(s)) catch {
    _ => abort("con_of_string: invalid name " + s)
  }
  @kernel.KerPair::make2(MPfile(d), id)
}

///|
/// [manual_inline_set]
let manual_inline_set : @sorted_set.SortedSet[@kernel.Constant] = [
  "Corelib.Init.Wf.well_founded_induction_type", "Corelib.Init.Wf.well_founded_induction",
  "Corelib.Init.Wf.Acc_iter", "Corelib.Init.Wf.Fix_F", "Corelib.Init.Wf.Fix", "Corelib.Init.Datatypes.andb",
  "Corelib.Init.Datatypes.orb", "Corelib.Init.Logic.eq_rec_r", "Corelib.Init.Logic.eq_rect_r",
  "Corelib.Init.Specif.proj1_sig",
].rev_fold(init=@sorted_set.SortedSet::empty(), (s, x) => {
  s.insert(con_of_string(x))
})

///|
/// [manual_inline g]
fn manual_inline(g : Global) -> Bool {
  match g.glob {
    ConstRef(c) => manual_inline_set.contains(c)
    _ => false
  }
}

///|
/// [inline table r t]: if the user doesn't say he wants to keep [t], we
/// inline in two cases:
/// - the user explicitly requests it
/// - [expansion_test] answers that the inlining is a good idea, and we
///   are free to act (AutoInline is set)
pub fn inline(table : Table, r : Global, t : MlAst) -> Bool {
  !to_keep(r) && // The user DOES want to keep it
  !is_inline_custom(r) &&
  (
    to_inline(r) || // The user DOES want to inline it
    (
      !(lang() is Haskell) &&
      (
        is_projection(table, r) ||
        is_recursor(table, r) ||
        manual_inline(r) ||
        inline_test(r, t)
      )
    )
  )
}
