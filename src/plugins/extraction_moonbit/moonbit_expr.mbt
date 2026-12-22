// Not in upstream: the printing of MiniML terms by the MoonBit backend, in
// the typed representation ([mb_texpr]) and in the universal one
// ([mb_uexpr], every value a [RocqObj]). See PORTING.md, "Extraction to
// MoonBit".
//
// Terms are printed as strings; a multi-line term has its continuation
// lines indented absolutely ([ind] is the indentation of the line where
// the term starts) and its first line not indented.

///|
/// Local functions in scope (their MoonBit arity; 0 is a function of no
/// argument, called as [f()]).
type LocalAr = @sorted_map.SortedMap[String, Int32]

///|
fn mb_simple_head(h : String) -> Bool {
  if mb_is_path(h) {
    return true
  }
  // a path applied to arguments: [f(a, b)], whose first parenthesis closes
  // at the end
  let chars = h.to_array()
  let mut i = 0
  while i < chars.length() &&
        (
          mb_is_ident_char(chars[i]) ||
          chars[i] == '@' ||
          chars[i] == ':' ||
          chars[i] == '.'
        ) {
    i = i + 1
  }
  if i == 0 || i >= chars.length() || chars[i] != '(' || h.has_prefix("fn(") {
    return false
  }
  let mut depth = 0
  let mut in_str = false
  let mut k = i
  while k < chars.length() {
    let ch = chars[k]
    if in_str {
      if ch == '\\' {
        k = k + 1
      } else if ch == '"' {
        in_str = false
      }
    } else if ch == '"' {
      in_str = true
    } else if ch == '\'' {
      // a character literal, which may be a quote or a parenthesis
      k = k + 1
      while k < chars.length() && chars[k] != '\'' {
        k = k + (if chars[k] == '\\' { 2 } else { 1 })
      }
    } else if ch == '(' {
      depth = depth + 1
    } else if ch == ')' {
      depth = depth - 1
      if depth == 0 {
        return k == chars.length() - 1
      }
    }
    k = k + 1
  }
  false
}

///|
/// The subject of a [match] or the condition of an [if]: MoonBit rejects
/// a [match] or an [if] expression there without parentheses.
fn mb_subject(s : String) -> String {
  if s.has_prefix("match ") || s.has_prefix("if ") {
    "(" + s + ")"
  } else {
    s
  }
}

///|
fn mb_paren(h : String) -> String {
  if mb_simple_head(h) {
    h
  } else {
    "(" + h + ")"
  }
}

///|
/// Curried application (typed).
fn mb_app(h : String, args : ArrayView[String]) -> String {
  if args.is_empty() {
    return h
  }
  let buf = StringBuilder()
  buf.write_string(mb_paren(h))
  for a in args {
    buf.write_string("(" + a + ")")
  }
  buf.to_string()
}

///|
/// Application in the universal representation: up to three arguments at
/// once.
fn mb_uapp(h : String, args : ArrayView[String]) -> String {
  let mut acc = h
  let n = args.length()
  for i = 0; i < n; i = i + 3 {
    let k = mb_min(3, n - i)
    acc = "rocq_app" +
      (if k == 1 { "" } else { k.to_string() }) +
      "(" +
      acc +
      ", " +
      args[i:i + k].join(", ") +
      ")"
  }
  acc
}

///|
/// The function of parameters [xs] in the universal representation:
/// [RocqObj::Fun], [Fun2] or [Fun3], nested beyond three parameters.
/// [body] is printed by [mb_ulam_depth] levels deeper if [ind] is given.
fn mb_ulam(xs : ArrayView[String], body : String, ind? : Int32) -> String {
  let n = xs.length()
  let mut s = body
  // the first group is outermost, as in [mb_uapp]
  for g = mb_ulam_depth(n) - 1; g >= 0; g = g - 1 {
    let ps = xs[3 * g:mb_min(3 * g + 3, n)]
    let (a, b) = match ind {
      Some(ind) => (mb_nl(ind + 2 * (g + 1)), mb_nl(ind + 2 * g))
      None => (" ", " ")
    }
    s = "RocqObj::Fun" +
      (if ps.length() == 1 { "" } else { ps.length().to_string() }) +
      "(fn(" +
      ps.join(", ") +
      ") {" +
      a +
      s +
      b +
      "})"
  }
  s
}

///|
/// The number of nested functions of [mb_ulam] for [n] parameters.
fn mb_ulam_depth(n : Int32) -> Int32 {
  (n + 2) / 3
}

///|
/// A call of a function of arity [k] ([thunk]: no parameter, called as
/// [f()]) on [args]: saturated, over-applied or eta-expanded.
fn mb_call(
  c : Ctx,
  univ : Bool,
  head : String,
  k : Int32,
  thunk : Bool,
  args : Array[String],
) -> String {
  let app = if univ { mb_uapp } else { mb_app }
  if thunk {
    return app(head + "()", args[:])
  }
  if k == 0 {
    return app(head, args[:])
  }
  let n = args.length()
  if n >= k {
    app(mb_paren(head) + "(" + args[:k].join(", ") + ")", args[k:])
  } else {
    let (binds, args) = mb_bind_args(c, args)
    let xs = Array::makei(k - n, _ => c.fresh("x"))
    let mut s = mb_paren(head) + "(" + (args + xs).join(", ") + ")"
    if univ {
      s = mb_ulam(xs[:], s)
    } else {
      for i = xs.length() - 1; i >= 0; i = i - 1 {
        s = "fn(" + xs[i] + ") { " + s + " }"
      }
    }
    mb_with_binds(binds, s)
  }
}

///|
/// A MoonBit string literal.
fn mb_string_lit(s : String) -> String {
  let buf = StringBuilder()
  buf.write_char('"')
  for c in s {
    match c {
      '"' => buf.write_string("\\\"")
      '\\' => buf.write_string("\\\\")
      '\n' => buf.write_string("\\n")
      _ =>
        if c.to_int() < 32 || c.to_int() == 127 {
          buf.write_string("\\u{" + c.to_int().to_string(radix=16) + "}")
        } else {
          buf.write_char(c)
        }
    }
  }
  buf.write_char('"')
  buf.to_string()
}

///|
/// A MoonBit [Bytes] literal.
fn mb_bytes_lit(b : Bytes) -> String {
  let buf = StringBuilder()
  buf.write_string("b\"")
  for x in b {
    let i = x.to_int()
    if i >= 32 && i < 127 && i != 34 && i != 92 {
      buf.write_char(i.unsafe_to_char())
    } else {
      let h = i.to_string(radix=16)
      buf.write_string("\\x" + (if h.length() == 1 { "0" + h } else { h }))
    }
  }
  buf.write_char('"')
  buf.to_string()
}

///|
/// A [Double] literal (bit-exact on every backend).
fn mb_float_lit(f : Double) -> String {
  let bits = f.reinterpret_as_int64()
  "Int64::reinterpret_as_double(" + bits.to_string() + "L)"
}

///|
fn mb_abort(s : String) -> String {
  "abort(" + mb_string_lit(s) + ")"
}

///|
/// The fields of a record printed as a [struct] (all fields named, not
/// coinductive), [None] otherwise.
fn mb_struct_fields(c : Ctx, indr : @extraction.Global) -> Array[String]? raise {
  match mb_inds.val.get(mb_canon(indr)) {
    Some({ ind: { ind_kind: Record(fields), ind_packets, .. }, .. }) if ind_packets.length() ==
      1 &&
      !fields.is_empty() &&
      fields.iter().all(f => f is Some(_)) =>
      Some(fields.map(f => mb_global(c, Term, f.unwrap())).to_array())
    _ => None
  }
}

///|
/// A custom constructor applied to [args] (typed).
fn mb_custom_ctor(s : String, args : Array[String]) -> String {
  if args.is_empty() {
    s
  } else if s == "" {
    if args.length() == 1 {
      args[0]
    } else {
      "(" + args.join(", ") + ")"
    }
  } else {
    mb_paren(s) + "(" + args.join(", ") + ")"
  }
}

///|
/// A custom constructor in a pattern.
fn mb_custom_ctor_pat(s : String, ps : Array[String]) -> String raise {
  if ps.is_empty() {
    s
  } else if s == "" {
    if ps.length() == 1 {
      ps[0]
    } else {
      "(" + ps.join(", ") + ")"
    }
  } else if mb_is_path(s) {
    s + "(" + ps.join(", ") + ")"
  } else {
    mb_fail(
      "the custom constructor \"" +
      s +
      "\" cannot be used in a pattern: give a match function to Extract Inductive",
    )
  }
}

///|
fn mb_custom_ctor_of(r : @extraction.Global) -> String? {
  if @extraction.is_custom(r) {
    Some(@extraction.find_custom(r)) catch {
      _ => None
    }
  } else {
    None
  }
}

///|
/// Is [p] the custom constructor [s] ([true] / [false])?
fn mb_is_bool_patt(p : @extraction.MlPattern, s : String) -> Bool {
  let r = match p {
    Pusual(r) | Pcons(r, Empty) => r
    _ => return false
  }
  match mb_custom_ctor_of(r) {
    Some(x) => x == s
    None => false
  }
}

///|
fn mb_is_ifthenelse(pv : Array[@extraction.MlBranch]) -> Bool {
  match pv {
    [(Empty, p1, _), (Empty, p2, _)] =>
      mb_is_bool_patt(p1, "true") && mb_is_bool_patt(p2, "false")
    _ => false
  }
}

///|
/// The function of a branch of a custom match.
fn mb_branch_fun(br : @extraction.MlBranch) -> @extraction.MlAst {
  let (ids, _, e) = br
  if !ids.is_empty() {
    @extraction.named_lams(ids.rev(), e)
  } else {
    @extraction.dummy_lams(@extraction.ast_lift(1, e), 1)
  }
}

///|
fn mb_remove_all(la : LocalAr, names : @list.List[String]) -> LocalAr {
  let mut la = la
  for n in names {
    la = la.remove(n)
  }
  la
}

///|
/// The name of a bound variable, [_] for an anonymous one.
fn mb_var(id : String) -> String {
  if id == @extraction.dummy_name {
    "_"
  } else {
    mb_local(id)
  }
}

///|
fn mb_block(ind : Int32, stmts : Array[String], last : String) -> String {
  let buf = StringBuilder()
  buf.write_string("{")
  for s in stmts {
    buf.write_string(mb_nl(ind + 2) + s)
  }
  buf.write_string(mb_nl(ind + 2) + last)
  buf.write_string(mb_nl(ind) + "}")
  buf.to_string()
}

// Evaluation order.
//
// OCaml's native compiler (checked with ocamlopt 5.3, without flambda)
// evaluates the arguments of an application right to left and the
// function last; when the function is known and over-applied, all the
// arguments before the first call; a partial application evaluates its
// arguments and builds a closure; [(fun x y -> b) e1 e2] is evaluated
// right to left too. The arguments of a constructor (also [lazy (C (a,
// b))], inside the lazy value), the components of a tuple, the fields of a
// record (in the order of the declaration of the type, the order in which
// extraction prints them), the elements of an array literal: right to
// left. [let x = e1 in e2], [let (x, y) = e in ..] and the scrutinee of a
// [match] are evaluated first, the operands of [&&] and [||] left to right
// (lazily). One exception: a [match] whose scrutinee is a tuple
// expression, [match (e1, e2) with], evaluates [e1] first (the tuple is
// not built); extraction prints a [match] with a single branch as [let
// (x, y) = (e1, e2) in], which is right to left.
//
// MoonBit evaluates everything left to right, the function first, and a
// curried call [f(a)(b)] calls [f(a)] before it evaluates [b]. Extracted
// code calls foreign functions with side effects (the fresh variables and
// the oracles of Jasmin's compiler), so the printers bind the components
// that are not effect-free ([mb_pure]: syntactically, or calls of the
// constants that call no foreign code or closure, [mb_compute_pure]) to
// variables with [let], right to left, before the application or the
// construction, whenever MoonBit's order could differ from OCaml's: when
// two of them are effectful, or, in an application, when one argument is
// and the function is effectful too or the argument is evaluated after a
// call (a curried or over-applied call). Otherwise the code is printed as
// before.

///|
/// The bound on the depth of the terms that [mb_pure] examines (beyond, a
/// term is taken as effectful), constructors and tuples not counted.
const MB_PURE_FUEL : Int32 = 8

///|
/// Is the custom constant [r], inlined, an operator of [mb_infix_op] ([&&],
/// [||]: lazy, left to right, like OCaml's)?
fn mb_glob_infix(r : @extraction.Global) -> Bool {
  if !@extraction.is_inline_custom(r) {
    return false
  }
  let s = @extraction.find_custom(r) catch { _ => return false }
  mb_infix_op(s) is Some(_)
}

///|
/// Is a reference to the constant [r] effect-free? Only an inlined custom
/// constant that is not a function may not be: its text is evaluated at
/// each use, as in OCaml. (A constant printed as a thunk is computed at its
/// first use, not at the start; its computation is taken as pure.)
fn mb_glob_pure(r : @extraction.Global) -> Bool {
  if !@extraction.is_inline_custom(r) {
    return true
  }
  if mb_ginfo.val.get(r) is Some(i) && i.arity > 0 {
    return true
  }
  let s = @extraction.find_custom(r) catch { _ => return true }
  let s = s.trim(chars=" ").to_owned()
  // a call [fn_tick(1)] is not a function [fn(x) { .. }]
  let is_fn = ["fn(", "fn ", "(fn(", "(fn "].iter().any(p => s.has_prefix(p))
  mb_is_stable_path(s) || mb_is_literal(s) || is_fn
}

///|
/// The extracted constants whose calls have no effect ([mb_compute_pure]),
/// with the number of arguments they can be applied to without effect
/// (their arity, or more when they return such a function: [Definition
/// add := Z.add]).
let mb_pure_globals : Ref[@sorted_map.SortedMap[@extraction.Global, Int32]] = Ref(
  @sorted_map.SortedMap::empty(),
)

///|
fn mb_max(a : Int32, b : Int32) -> Int32 {
  if a > b {
    a
  } else {
    b
  }
}

///|
/// The number of arguments the value of [t] can be applied to without
/// effect (under [mb_pure_globals]; [t] itself is assumed effect-free).
fn mb_value_arity(t : @extraction.MlAst) -> Int32 {
  match t {
    MLlam(_, b) => 1 + mb_value_arity(b)
    MLmagic(a) | MLletin(_, _, a) => mb_value_arity(a)
    MLglob(r) => {
      let k = match mb_ginfo.val.get(r) {
        Some(i) if !i.thunk => i.arity - 1
        _ => 0
      }
      let p = match mb_pure_globals.val.get(r) {
        Some(p) if !@extraction.is_custom(r) => p
        _ => if mb_glob_infix(r) { 2 } else { 0 }
      }
      mb_max(0, mb_max(k, p))
    }
    MLapp(f, a) => mb_max(0, mb_value_arity(f) - a.length())
    MLfix(i, _, defs) => @extraction.nb_lams(defs[i])
    MLcase(_, _, pv) => {
      let mut m = 1000
      for br in pv {
        let k = mb_value_arity(br.2)
        if k < m {
          m = k
        }
      }
      m
    }
    _ => 0
  }
}

///|
/// Is [f] applied to [n] arguments effect-free: a partial application of a
/// known function (a closure is built, no call), a call (not
/// over-applied) of an effect-free constant ([mb_compute_pure]), or a lazy
/// Boolean operator?
fn mb_partial_app(f : @extraction.MlAst, n : Int32) -> Bool {
  match f {
    MLglob(r) =>
      match mb_ginfo.val.get(r) {
        Some(i) if !i.thunk && i.arity > n => true
        _ =>
          (match mb_pure_globals.val.get(r) {
            Some(k) => k >= n && !@extraction.is_custom(r)
            None => false
          }) ||
          (n == 2 && mb_glob_infix(r))
      }
    MLmagic(f) => mb_partial_app(f, n)
    _ => false
  }
}

///|
/// Is [t] effect-free, functions included: does no application in it
/// (under the lambdas too) call anything but the effect-free constants
/// ([mb_pure_globals]), its own local functions or lambdas, with at most
/// their arity of arguments? An application of a variable (a closure given
/// from outside, maybe a foreign one), of a custom constant (foreign code)
/// or an over-application (the result may be such a closure) is not.
/// [loc]: for each variable (de Bruijn), the arity of the local function it
/// is, -1 if it is not one.
fn mb_deep_pure(t : @extraction.MlAst, loc : @list.List[Int32]) -> Bool {
  let push = (n : Int32, l : @list.List[Int32]) => {
    let mut l = l
    for _ in 0..<n {
      l = l.prepend(-1)
    }
    l
  }
  match t {
    MLrel(_)
    | MLdummy(_)
    | MLuint(_)
    | MLfloat(_)
    | MLstring(_)
    | MLexn(_)
    | MLaxiom(_) => true
    MLglob(r) => mb_glob_pure(r)
    MLlam(_, b) => mb_deep_pure(b, loc.prepend(-1))
    MLletin(_, a1, a2) =>
      mb_deep_pure(a1, loc) &&
      mb_deep_pure(
        a2,
        loc.prepend(if a1 is MLlam(_) { @extraction.nb_lams(a1) } else { -1 }),
      )
    MLcons(_, _, a) | MLtuple(a) => a.iter().all(x => mb_deep_pure(x, loc))
    MLcase(_, e, pv) =>
      mb_deep_pure(e, loc) &&
      pv.iter().all(br => mb_deep_pure(br.2, push(br.0.length(), loc)))
    MLfix(_, ids, defs) => {
      // inside the definitions, variable 1 is the last function
      let mut l = loc
      for j in 0..<ids.length() {
        l = l.prepend(@extraction.nb_lams(defs[j]))
      }
      defs.iter().all(d => mb_deep_pure(d, l))
    }
    MLmagic(a) => mb_deep_pure(a, loc)
    MLparray(t, d) =>
      t.iter().all(x => mb_deep_pure(x, loc)) && mb_deep_pure(d, loc)
    MLapp(f, a) =>
      a.iter().all(x => mb_deep_pure(x, loc)) &&
      mb_deep_pure_head(f, a.length(), loc)
  }
}

///|
/// [mb_deep_pure] of the function [f] of an application to [n] arguments,
/// and of the call.
fn mb_deep_pure_head(
  f : @extraction.MlAst,
  n : Int32,
  loc : @list.List[Int32],
) -> Bool {
  match f {
    MLmagic(g) => mb_deep_pure_head(g, n, loc)
    MLglob(_) => mb_partial_app(f, n)
    MLrel(i) =>
      match loc.nth(i - 1) {
        Some(k) => k >= n
        None => false
      }
    MLfix(i, _, defs) =>
      @extraction.nb_lams(defs[i]) >= n && mb_deep_pure(f, loc)
    MLlam(_) => @extraction.nb_lams(f) >= n && mb_deep_pure(f, loc)
    _ => false
  }
}

///|
/// Compute [mb_pure_globals] for the constants defined in [s] (the
/// greatest fixpoint, starting from the number of arrows of the types: a
/// constant is effect-free if its body is, assuming the constants still in
/// the set are; recursion does not make a function effectful). The constants of the packages printed before keep their
/// status.
fn mb_compute_pure(s : @extraction.MlStructure) -> Unit {
  let cands : Array[(@extraction.Global, @extraction.MlAst, Int32)] = []
  fn collect(
    sel : @extraction.MlModuleStructure,
    cands : Array[(@extraction.Global, @extraction.MlAst, Int32)],
  ) -> Unit {
    for e in sel {
      match e.1 {
        SEdecl(Dterm(r, a, t)) =>
          cands.push((r, a, mb_max(@extraction.nb_lams(a), mb_nb_arrows(t))))
        SEdecl(Dfix(rv, defs, typs)) =>
          for i, r in rv {
            cands.push(
              (
                r,
                defs[i],
                mb_max(@extraction.nb_lams(defs[i]), mb_nb_arrows(typs[i])),
              ),
            )
          }
        SEmodule({ ml_mod_expr: MEstruct(_, sel), .. }) => collect(sel, cands)
        _ => ()
      }
    }
  }

  for e in s {
    collect(e.1, cands)
  }
  let cands = cands.filter(c => !@extraction.is_custom(c.0))
  for c in cands {
    mb_pure_globals.val = mb_pure_globals.val.insert(c.0, c.2)
  }
  // the arities only decrease, and the set only shrinks
  let mut changed = true
  while changed {
    changed = false
    for c in cands {
      match mb_pure_globals.val.get(c.0) {
        Some(k) =>
          if !mb_deep_pure(c.1, @list.List([])) {
            mb_pure_globals.val = mb_pure_globals.val.remove(c.0)
            changed = true
          } else {
            let k2 = mb_value_arity(c.1)
            if k2 < k {
              mb_pure_globals.val = mb_pure_globals.val.insert(c.0, k2)
              changed = true
            }
          }
        None => ()
      }
    }
  }
}

///|
/// Is [t] syntactically effect-free: does evaluating it call no function
/// (but to build a closure)? [MLexn] and [MLaxiom] count as effect-free:
/// they stop the program (and a [let] of [abort(..)] would have no type).
fn mb_pure(t : @extraction.MlAst, fuel : Int32) -> Bool {
  if fuel <= 0 {
    return false
  }
  let pure = x => mb_pure(x, fuel - 1)
  match t {
    MLrel(_)
    | MLlam(_)
    | MLfix(_)
    | MLdummy(_)
    | MLuint(_)
    | MLfloat(_)
    | MLstring(_)
    | MLexn(_)
    | MLaxiom(_) => true
    MLglob(r) => mb_glob_pure(r)
    MLmagic(a) => mb_pure(a, fuel)
    // constructors do not use fuel: literal lists and strings are deep
    MLcons(_, _, a) | MLtuple(a) => a.iter().all(x => mb_pure(x, fuel))
    MLletin(_, a1, a2) => pure(a1) && pure(a2)
    MLcase(_, e, pv) => pure(e) && pv.iter().all(br => pure(br.2))
    MLparray(t, d) => t.iter().all(pure) && pure(d)
    MLapp(f, a) => mb_partial_app(f, a.length()) && a.iter().all(pure)
  }
}

///|
/// Is the printed argument [s] a variable or a literal?
fn mb_trivial(s : String) -> Bool {
  mb_is_stable_path(s) || mb_is_literal(s)
}

///|
/// The number of the first arguments of an application of [f] to [n]
/// arguments that MoonBit evaluates before the first call: those of the
/// first call of a known function (all of them when it is partially
/// applied), one for a curried call.
fn mb_first_group(
  la : LocalAr,
  env : @extraction.Env,
  f : @extraction.MlAst,
  n : Int32,
) -> Int32 {
  let k = match f {
    MLglob(r) =>
      match mb_ginfo.val.get(r) {
        Some(i) if !i.thunk => i.arity
        // [f()(x)]: the call [f()] comes first
        Some(_) => return 0
        None => 0
      }
    MLrel(i) =>
      match la.get(@extraction.get_db_name(i, env)) {
        Some(k) => k
        None => 0
      }
    MLfix(i, _, defs) => @extraction.collect_lams(defs[i]).0.length()
    MLmagic(f) => return mb_first_group(la, env, f, n)
    _ => 0
  }
  if k <= 0 {
    1
  } else if n < k {
    n
  } else {
    k
  }
}

///|
/// Must the effectful arguments of an application of [f] ([impure]: for
/// each argument, those of the term then those passed by an enclosing
/// application) be bound first, right to left, to follow OCaml's order?
fn mb_app_reorder(
  la : LocalAr,
  env : @extraction.Env,
  f : @extraction.MlAst,
  impure : Array[Bool],
) -> Bool {
  let mut h = f
  while h is MLmagic(x) {
    h = x
  }
  if h is MLglob(r) && mb_glob_infix(r) {
    return false
  }
  let cnt = impure.filter(x => x).length()
  if cnt == 0 {
    return false
  }
  // printed without its arguments: they are evaluated before
  if h is (MLexn(_) | MLaxiom(_) | MLdummy(_)) {
    return true
  }
  if cnt >= 2 || !mb_pure(f, MB_PURE_FUEL) {
    return true
  }
  let g = mb_first_group(la, env, f, impure.length())
  for i in g..<impure.length() {
    if impure[i] {
      return true
    }
  }
  false
}

///|
/// Bind the printed components [pa] for which [impure] holds to fresh
/// variables, right to left (OCaml's order): the [let]s, [pa] updated.
fn mb_bind_rtl(
  c : Ctx,
  univ : Bool,
  pa : Array[String],
  impure : Array[Bool],
) -> Array[String] {
  let binds = []
  for i = pa.length() - 1; i >= 0; i = i - 1 {
    if impure[i] {
      let x = c.fresh_ord()
      binds.push(
        "let " + x + (if univ { " : RocqObj" } else { "" }) + " = " + pa[i],
      )
      pa[i] = x
    }
  }
  binds
}

///|
/// The components of [l] that are not effect-free, if two of them are
/// (they must then be bound right to left; [None]: print as usual).
fn mb_impure_comps(l : Array[@extraction.MlAst]) -> Array[Bool]? {
  let impure = l.map(x => !mb_pure(x, MB_PURE_FUEL))
  if impure.filter(x => x).length() >= 2 {
    Some(impure)
  } else {
    None
  }
}

///|
/// Is [e], the scrutinee of a [match] with the branches [pv], printed by
/// OCaml's extraction as a tuple expression after [match] (several
/// branches, not an [if]), which OCaml evaluates left to right?
fn mb_lr_scrutinee(
  e : @extraction.MlAst,
  pv : Array[@extraction.MlBranch],
) -> Bool {
  if pv.length() < 2 || mb_is_ifthenelse(pv) {
    return false
  }
  match e {
    MLtuple(_) => true
    MLcons(_, r, _) => mb_custom_ctor_of(r) is Some("")
    _ => false
  }
}

// The typed printer.

///|
/// Is [a], bound by a local [let], inlined? Local functions are: MoonBit
/// does not generalize local definitions, and a function that is
/// polymorphic in Rocq ([let len := fun A (l : list A) => .. in ..]) may
/// be used at several types. Its type arguments may have been removed by
/// the optimizations, and the backend has no types to tell: every local
/// function is inlined (a function is a value: the meaning is unchanged).
///
/// So is a constructor applied to values, one of which abstracts a type
/// (or a proof): [let p := (fun A (x : A) => x, tt) in ..].
fn mb_inline_let(a : @extraction.MlAst) -> Bool {
  a is MLlam(_) || (mb_is_value(a) && mb_has_type_lam(a))
}

///|
/// Is [a] a function, a variable, or a constructor applied to values?
fn mb_is_value(a : @extraction.MlAst) -> Bool {
  match a {
    MLlam(_) | MLrel(_) | MLdummy(_) => true
    MLcons(_, _, l) | MLtuple(l) => l.iter().all(mb_is_value)
    _ => false
  }
}

///|
/// Has the value [a] a component [fun _ => ..]?
fn mb_has_type_lam(a : @extraction.MlAst) -> Bool {
  match a {
    MLlam(Dummy, _) => true
    MLcons(_, _, l) | MLtuple(l) => l.iter().any(mb_has_type_lam)
    _ => false
  }
}

///|
fn mb_texpr(
  c : Ctx,
  env : @extraction.Env,
  la : LocalAr,
  ind : Int32,
  t : @extraction.MlAst,
  args : Array[String],
) -> String raise {
  match t {
    MLrel(n) => {
      let id = @extraction.get_db_name(n, env)
      if id == @extraction.dummy_name {
        return "()"
      }
      match la.get(id) {
        Some(k) => mb_call(c, false, mb_local(id), k, k == 0, args)
        None => mb_app(mb_local(id), args[:])
      }
    }
    MLapp(f, a) => {
      let a = a.to_array()
      let impure = a.map(x => !mb_pure(x, MB_PURE_FUEL)) +
        args.map(s => !mb_trivial(s))
      if mb_app_reorder(la, env, f, impure) {
        // OCaml's order (see "Evaluation order")
        let pa = a.map(x => mb_texpr(c, env, la, ind + 2, x, [])) + args
        let binds = mb_bind_rtl(c, false, pa, impure)
        return mb_block(ind, binds, mb_texpr(c, env, la, ind + 2, f, pa))
      }
      let stl = a.map(x => mb_texpr(c, env, la, ind, x, []))
      mb_texpr(c, env, la, ind, f, stl + args)
    }
    MLlam(_) => {
      let (fl, body) = @extraction.collect_lams(t)
      let (names, env_) = @extraction.push_vars(
        fl.map(@extraction.id_of_mlid),
        env,
      )
      let la = mb_remove_all(la, names)
      let names = names.rev().to_array()
      let n = names.length()
      let b = mb_texpr(c, env_, la, ind + 2 * n, body, [])
      let mut s = b
      for i = n - 1; i >= 0; i = i - 1 {
        s = "fn(" +
          mb_var(names[i]) +
          ") {" +
          mb_nl(ind + 2 * (i + 1)) +
          s +
          mb_nl(ind + 2 * i) +
          "}"
      }
      mb_app(s, args[:])
    }
    // a local function: inlined (see [mb_inline_let])
    MLletin(_, a1, a2) if mb_inline_let(a1) =>
      mb_texpr(c, env, la, ind, @extraction.ast_subst(a1, a2), args)
    MLletin(id, a1, a2) => {
      let (i, env_) = @extraction.push_vars(
        @list.List([@extraction.id_of_mlid(id)]),
        env,
      )
      let la2 = mb_remove_all(la, i)
      let x = mb_var(i.unsafe_head())
      let p1 = mb_texpr(c, env, la, ind + 2, a1, [])
      let p2 = mb_texpr(c, env_, la2, ind + 2, a2, [])
      mb_app(mb_block(ind, ["let " + x + " = " + p1], p2), args[:])
    }
    MLglob(r) => mb_tglob(c, r, args)
    MLcons(_) => {
      if args.length() > 0 {
        abort("MoonBit.pp_expr: assert (List.is_empty args)")
      }
      if @extraction.is_native_char(t) {
        return "'\\u{" +
          @extraction.get_native_char(t).to_int().to_string(radix=16) +
          "}'"
      }
      if @extraction.is_native_string(t) {
        return mb_string_lit(
          @extraction.get_native_string(t)
          .iter()
          .map(b => b.to_int().unsafe_to_char())
          .collect()
          |> String::from_array,
        )
      }
      mb_ttuple(c, env, la, ind, t, false)
    }
    MLtuple(_) => mb_app(mb_ttuple(c, env, la, ind, t, false), args[:])
    MLcase(typ, e, pv) => mb_app(mb_tcase(c, env, la, ind, typ, e, pv), args[:])
    MLfix(i, ids, defs) => mb_fix(c, false, env, la, ind, i, ids, defs, args)
    MLexn(s) => mb_abort(s)
    MLdummy(_) => "()"
    MLaxiom(s) => mb_abort("AXIOM TO BE REALIZED (" + s + ")")
    MLmagic(a) => mb_texpr(c, env, la, ind, a, args)
    MLuint(i) => i.to_string() + "L"
    MLfloat(f) => mb_float_lit(f)
    MLstring(s) => mb_bytes_lit(s)
    MLparray(t, d) =>
      // OCaml: [ExtrNative.of_array [|t1; ..|] d], right to left
      match mb_impure_comps(t + [d]) {
        Some(impure) => {
          let pa = (t + [d]).map(x => mb_texpr(c, env, la, ind + 2, x, []))
          let binds = mb_bind_rtl(c, false, pa, impure)
          let pd = pa.pop().unwrap()
          mb_block(
            ind,
            binds,
            "rocq_parray_of_array([" + pa.join(", ") + "], " + pd + ")",
          )
        }
        None => {
          let pa = t.map(x => mb_texpr(c, env, la, ind, x, []))
          let pd = mb_texpr(c, env, la, ind, d, [])
          "rocq_parray_of_array([" + pa.join(", ") + "], " + pd + ")"
        }
      }
  }
}

///|
/// A constructor application ([MLcons], not a native character or string)
/// or a tuple ([MLtuple]) in typed code. Its components are evaluated in
/// OCaml's order (see "Evaluation order"), right to left, but with [lr]
/// (the scrutinee of a [match], see [mb_lr_scrutinee]).
fn mb_ttuple(
  c : Ctx,
  env : @extraction.Env,
  la : LocalAr,
  ind : Int32,
  t : @extraction.MlAst,
  lr : Bool,
) -> String raise {
  let l = match t {
    MLcons(_, _, l) | MLtuple(l) => l.to_array()
    _ => abort("mb_ttuple")
  }
  let (pa, binds) = match (lr, mb_impure_comps(l)) {
    (false, Some(impure)) => {
      let pa = l.map(x => mb_texpr(c, env, la, ind + 2, x, []))
      (pa, mb_bind_rtl(c, false, pa, impure))
    }
    _ => (l.map(x => mb_texpr(c, env, la, ind, x, [])), [])
  }
  match t {
    MLcons(_, r, _) => mb_tcons(c, r, pa, binds, ind)
    _ => {
      let v = "(" + pa.join(", ") + ")"
      if binds.is_empty() {
        v
      } else {
        mb_block(ind, binds, v)
      }
    }
  }
}

///|
/// The operator of an inlined custom constant written as an operator in
/// parentheses ([Extract Inlined Constant andb => "(&&)"]): applied to two
/// arguments, it is printed infix, so that [&&] and [||] evaluate their
/// right operand only when needed (as OCaml's [(&&)] in upstream's
/// ExtrOcamlBasic; CompCert relies on it). Only the lazy Boolean
/// operators are recognised.
fn mb_infix_op(s : String) -> String? {
  let mut t = s.trim(chars=" ").to_owned()
  while t.has_prefix("(") && t.has_suffix(")") && t.length() >= 2 {
    t = t
      .unsafe_substring(start=1, end=t.length() - 1)
      .trim(chars=" ")
      .to_owned()
  }
  match t {
    "&&" | "||" => Some(t)
    _ => None
  }
}

///|
/// [a op b] for an operator of [mb_infix_op]; an operand that is a
/// [match], an [if], a block or a function is parenthesized (MoonBit
/// rejects it bare there).
fn mb_infix(op : String, a : String, b : String) -> String {
  fn operand(e : String) -> String {
    if e.has_prefix("match ") ||
      e.has_prefix("if ") ||
      e.has_prefix("{") ||
      e.has_prefix("fn") ||
      e.has_prefix("let ") {
      "(" + e + ")"
    } else {
      e
    }
  }

  "(" + operand(a) + " " + op + " " + operand(b) + ")"
}

///|
/// A reference to a constant in typed code.
fn mb_tglob(
  c : Ctx,
  r : @extraction.Global,
  args : Array[String],
) -> String raise {
  if @extraction.is_inline_custom(r) {
    let s = @extraction.find_custom(r)
    match mb_infix_op(s) {
      Some(op) if args.length() >= 2 =>
        return mb_app(mb_infix(op, args[0], args[1]), args[2:])
      Some(op) =>
        return mb_call(
          c,
          false,
          "(fn(a : Bool, b : Bool) { a " + op + " b })",
          2,
          false,
          args,
        )
      None => ()
    }
    let k = match mb_ginfo.val.get(r) {
      Some(i) => i.arity
      None => 0
    }
    return mb_call(c, false, mb_paren(s), k, false, args)
  }
  let name = mb_global(c, Term, r)
  match mb_ginfo.val.get(r) {
    Some(i) => {
      if i.univ && !i.facade {
        // cannot happen: the referring declaration is universal
        ignore(mb_err("internal: typed reference to the universal " + name))
      }
      mb_call(c, false, name, i.arity, i.thunk, args)
    }
    None => mb_app(name, args[:])
  }
}

///|
/// A constructor application in typed code, after the [let]s [binds] of
/// its arguments (inside the lazy value of a coinductive type, as OCaml's
/// [lazy (C (a, b))]).
fn mb_tcons(
  c : Ctx,
  r : @extraction.Global,
  pa : Array[String],
  binds : Array[String],
  ind : Int32,
) -> String raise {
  let pa = mb_fit_args(c, r, pa)
  let with_binds = v => {
    if binds.is_empty() {
      v
    } else {
      mb_block(ind, binds, v)
    }
  }
  match mb_custom_ctor_of(r) {
    Some(s) => return with_binds(mb_custom_ctor(s, pa))
    None => ()
  }
  let indr = mb_ind_of_ctor(r).unwrap()
  let tn = mb_type_name(c, indr)
  let v = match mb_struct_fields(c, indr) {
    Some(fs) if fs.length() == pa.length() =>
      tn + "::{ " + fs.mapi((i, f) => f + ": " + pa[i]).join(", ") + " }"
    _ => {
      let cn = mb_ctor_name(c, r)
      if pa.is_empty() {
        tn + "::" + cn
      } else {
        let pre = tn + "::" + cn + "("
        if mb_ind_monomorphic(indr) && !mb_is_coind(c, indr) {
          mb_share(pre, pa, ")", tn)
        } else {
          pre + pa.join(", ") + ")"
        }
      }
    }
  }
  let v = with_binds(v)
  if mb_is_coind(c, indr) {
    "RocqLazy::make(fn() { " + v + " })"
  } else {
    v
  }
}

///|
/// A pattern in typed code.
fn mb_tpat(
  c : Ctx,
  ids : Array[String],
  env : @extraction.Env,
  p : @extraction.MlPattern,
) -> String raise {
  match p {
    Pusual(r) => mb_tcons_pat(c, r, ids.map(mb_var))
    Pcons(r, l) =>
      mb_tcons_pat(c, r, l.map(p => mb_tpat(c, ids, env, p)).to_array())
    Ptuple(l) =>
      "(" + l.map(p => mb_tpat(c, ids, env, p)).to_array().join(", ") + ")"
    Pwild => "_"
    Prel(n) => mb_var(@extraction.get_db_name(n, env))
  }
}

///|
fn mb_tcons_pat(
  c : Ctx,
  r : @extraction.Global,
  ps : Array[String],
) -> String raise {
  let ps = mb_fit_args(c, r, ps)
  match mb_custom_ctor_of(r) {
    Some(s) => return mb_custom_ctor_pat(s, ps)
    None => ()
  }
  let indr = mb_ind_of_ctor(r).unwrap()
  match mb_struct_fields(c, indr) {
    Some(fs) if fs.length() == ps.length() =>
      "{ " + fs.mapi((i, f) => f + ": " + ps[i]).join(", ") + " }"
    _ => {
      let tn = mb_type_name(c, indr)
      let cn = mb_ctor_name(c, r)
      if ps.is_empty() {
        tn + "::" + cn
      } else {
        tn + "::" + cn + "(" + ps.join(", ") + ")"
      }
    }
  }
}

///|
/// A match in typed code.
fn mb_tcase(
  c : Ctx,
  env : @extraction.Env,
  la : LocalAr,
  ind : Int32,
  typ : @extraction.MlType,
  e : @extraction.MlAst,
  pv : Array[@extraction.MlBranch],
) -> String raise {
  if @extraction.is_custom_match(pv) {
    if !@extraction.is_regular_match(pv) {
      return @lib.user_err(
        @lib.str("Cannot mix yet user-given match and general patterns."),
      )
    }
    for br in pv {
      if br.1 is Pusual(r) &&
        mb_fit_args(c, r, br.0.to_array().map(_ => "")).length() !=
        br.0.length() {
        return mb_fail(
          "user-given match on a constructor with logical arguments kept by Extraction Conservative Types",
        )
      }
    }
    let brs = pv.map(br => mb_texpr(c, env, la, ind + 2, mb_branch_fun(br), []))
    let pe = mb_texpr(c, env, la, ind + 2, e, [])
    let m = @extraction.find_custom_match(pv)
    return mb_paren(m) +
      "(" +
      mb_nl(ind + 2) +
      (brs + [pe]).join("," + mb_nl(ind + 2)) +
      mb_nl(ind) +
      ")"
  }
  let head = if mb_lr_scrutinee(e, pv) {
    mb_ttuple(c, env, la, ind, e, true)
  } else {
    mb_texpr(c, env, la, ind, e, [])
  }
  // a coinductive scrutinee is forced; a variable pattern binds the lazy
  // value itself
  let coind = mb_is_coind_type(c, typ)
  let lazy_var = if coind && pv.iter().any(br => br.1 is Prel(_)) {
    Some(c.fresh("s"))
  } else {
    None
  }
  let head = match lazy_var {
    Some(sv) => "RocqLazy::force(" + sv + ")"
    None if coind => "RocqLazy::force(" + head + ")"
    None => head
  }
  if mb_is_ifthenelse(pv) {
    let pthe = mb_texpr(c, env, la, ind + 2, pv[0].2, [])
    let pels = mb_texpr(c, env, la, ind + 2, pv[1].2, [])
    return "if " +
      mb_subject(head) +
      " {" +
      mb_nl(ind + 2) +
      pthe +
      mb_nl(ind) +
      "} else {" +
      mb_nl(ind + 2) +
      pels +
      mb_nl(ind) +
      "}"
  }
  let buf = StringBuilder()
  buf.write_string("match " + mb_subject(head) + " {")
  for br in pv {
    let (ids, p, body) = br
    let (ids_, env_) = @extraction.push_vars(
      ids.rev_map(@extraction.id_of_mlid),
      env,
    )
    let la_ = mb_remove_all(la, ids_)
    let pb = mb_texpr(c, env_, la_, ind + 2, body, [])
    match (lazy_var, p) {
      (Some(sv), Prel(n)) => {
        let x = mb_var(@extraction.get_db_name(n, env_))
        buf.write_string(
          mb_nl(ind + 2) + "_ => { let " + x + " = " + sv + "; " + pb + " }",
        )
      }
      _ => {
        let pp = mb_tpat(c, ids_.rev().to_array(), env_, p)
        buf.write_string(mb_nl(ind + 2) + pp + " => " + pb)
      }
    }
  }
  buf.write_string(mb_nl(ind) + "}")
  match lazy_var {
    Some(sv) =>
      "{ let " +
      sv +
      " = " +
      mb_texpr(c, env, la, ind, e, []) +
      "; " +
      buf.to_string() +
      " }"
    None => buf.to_string()
  }
}

///|
/// Local (mutually) recursive functions: a local [fn], or [letrec].
fn mb_fix(
  c : Ctx,
  univ : Bool,
  env : @extraction.Env,
  la : LocalAr,
  ind : Int32,
  i : Int32,
  ids : Array[String],
  defs : Array[@extraction.MlAst],
  args : Array[String],
) -> String raise {
  let (names, env_) = @extraction.push_vars(@list.List(ids).rev(), env)
  let names = names.rev().to_array()
  let mut la_ = la
  let lams = defs.map(d => @extraction.collect_lams(d))
  for j, name in names {
    la_ = la_.insert(name, lams[j].0.length())
  }
  let fns = []
  let cells = []
  for j, name in names {
    let (bl, body) = lams[j]
    let (ps, env2) = @extraction.push_vars(bl.map(@extraction.id_of_mlid), env_)
    let la2 = mb_remove_all(la_, ps)
    let ps = ps
      .rev()
      .to_array()
      .map(p => if univ { mb_var(p) + " : RocqObj" } else { mb_var(p) })
    let pb = if univ {
      mb_uexpr(c, env2, la2, ind + 4, body, [])
    } else {
      mb_texpr(c, env2, la2, ind + 4, body, [])
    }
    let ret = if univ { " -> RocqObj" } else { "" }
    let pb = if bl.is_empty() {
      // a local [cofix] without parameter: one value, as OCaml's [let rec]
      let cell = mb_local(name) + "__cell"
      cells.push(
        "let " +
        cell +
        " : Ref[" +
        (if univ { "RocqObj" } else { "_" }) +
        "?] = { val: None }",
      )
      let nl = mb_nl(ind + 6)
      "match " +
      cell +
      ".val {" +
      nl +
      "Some(v) => v" +
      nl +
      "None => {" +
      nl +
      "  let v = " +
      pb +
      nl +
      "  " +
      cell +
      ".val = Some(v)" +
      nl +
      "  v" +
      nl +
      "}" +
      mb_nl(ind + 4) +
      "}"
    } else {
      pb
    }
    if names.length() == 1 {
      fns.push(
        "fn " +
        mb_local(name) +
        "(" +
        ps.join(", ") +
        ")" +
        ret +
        " {" +
        mb_nl(ind + 4) +
        pb +
        mb_nl(ind + 2) +
        "}",
      )
    } else {
      fns.push(
        (if j == 0 { "letrec " } else { "and " }) +
        mb_local(name) +
        " = fn(" +
        ps.join(", ") +
        ")" +
        ret +
        " {" +
        mb_nl(ind + 4) +
        pb +
        mb_nl(ind + 2) +
        "}",
      )
    }
  }
  let k = lams[i].0.length()
  let call = mb_call(c, univ, mb_local(names[i]), k, k == 0, args)
  mb_block(ind, cells + fns, call)
}

// The universal printer: every value is a [RocqObj].

///|
fn mb_uexpr(
  c : Ctx,
  env : @extraction.Env,
  la : LocalAr,
  ind : Int32,
  t : @extraction.MlAst,
  args : Array[String],
) -> String raise {
  match t {
    MLrel(n) => {
      let id = @extraction.get_db_name(n, env)
      if id == @extraction.dummy_name {
        return mb_uapp("RocqObj::U", args[:])
      }
      match la.get(id) {
        Some(k) => mb_call(c, true, mb_local(id), k, k == 0, args)
        None => mb_uapp(mb_local(id), args[:])
      }
    }
    MLapp(f, a) => {
      let a = a.to_array()
      let impure = a.map(x => !mb_pure(x, MB_PURE_FUEL)) +
        args.map(s => !mb_trivial(s))
      if mb_app_reorder(la, env, f, impure) {
        // OCaml's order (see "Evaluation order")
        let pa = a.map(x => mb_uexpr(c, env, la, ind + 2, x, [])) + args
        let binds = mb_bind_rtl(c, true, pa, impure)
        return mb_block(ind, binds, mb_uexpr(c, env, la, ind + 2, f, pa))
      }
      let stl = a.map(x => mb_uexpr(c, env, la, ind, x, []))
      mb_uexpr(c, env, la, ind, f, stl + args)
    }
    MLlam(_) => {
      let (fl, body) = @extraction.collect_lams(t)
      let (names, env_) = @extraction.push_vars(
        fl.map(@extraction.id_of_mlid),
        env,
      )
      let la = mb_remove_all(la, names)
      let names = names.rev().to_array()
      let n = names.length()
      let b = mb_uexpr(c, env_, la, ind + 2 * mb_ulam_depth(n), body, [])
      mb_uapp(mb_ulam(names.map(mb_var)[:], b, ind~), args[:])
    }
    MLletin(id, a1, a2) => {
      let (i, env_) = @extraction.push_vars(
        @list.List([@extraction.id_of_mlid(id)]),
        env,
      )
      let la2 = mb_remove_all(la, i)
      let x = mb_var(i.unsafe_head())
      let p1 = mb_uexpr(c, env, la, ind + 2, a1, [])
      let p2 = mb_uexpr(c, env_, la2, ind + 2, a2, [])
      mb_uapp(mb_block(ind, ["let " + x + " : RocqObj = " + p1], p2), args[:])
    }
    MLglob(r) => mb_uglob(c, r, args)
    MLcons(_) => {
      if @extraction.is_native_char(t) || @extraction.is_native_string(t) {
        let v = mb_texpr(c, env, la, ind, t, [])
        return if @extraction.is_native_char(t) {
          "RocqObj::C(" + v + ")"
        } else {
          "RocqObj::S(" + v + ")"
        }
      }
      mb_uapp(mb_utuple(c, env, la, ind, t, false), args[:])
    }
    MLtuple(_) => mb_uapp(mb_utuple(c, env, la, ind, t, false), args[:])
    MLcase(typ, e, pv) =>
      mb_uapp(mb_ucase(c, env, la, ind, typ, e, pv), args[:])
    MLfix(i, ids, defs) => mb_fix(c, true, env, la, ind, i, ids, defs, args)
    MLexn(s) => mb_abort(s)
    MLdummy(_) => "RocqObj::U"
    MLaxiom(s) => mb_abort("AXIOM TO BE REALIZED (" + s + ")")
    MLmagic(a) => mb_uexpr(c, env, la, ind, a, args)
    MLuint(i) => "RocqObj::L(" + i.to_string() + "L)"
    MLfloat(f) => "RocqObj::D(" + mb_float_lit(f) + ")"
    MLstring(s) => "RocqObj::By(" + mb_bytes_lit(s) + ")"
    MLparray(t, d) =>
      // OCaml: [ExtrNative.of_array [|t1; ..|] d], right to left
      match mb_impure_comps(t + [d]) {
        Some(impure) => {
          let pa = (t + [d]).map(x => mb_uexpr(c, env, la, ind + 2, x, []))
          let binds = mb_bind_rtl(c, true, pa, impure)
          let pd = pa.pop().unwrap()
          mb_block(
            ind,
            binds,
            "RocqObj::PA(rocq_parray_of_array([" +
            pa.join(", ") +
            "], " +
            pd +
            "))",
          )
        }
        None => {
          let pa = t.map(x => mb_uexpr(c, env, la, ind, x, []))
          let pd = mb_uexpr(c, env, la, ind, d, [])
          "RocqObj::PA(rocq_parray_of_array([" +
          pa.join(", ") +
          "], " +
          pd +
          "))"
        }
      }
  }
}

///|
/// [mb_ttuple] in universal code.
fn mb_utuple(
  c : Ctx,
  env : @extraction.Env,
  la : LocalAr,
  ind : Int32,
  t : @extraction.MlAst,
  lr : Bool,
) -> String raise {
  let l = match t {
    MLcons(_, _, l) | MLtuple(l) => l.to_array()
    _ => abort("mb_utuple")
  }
  let (pa, binds) = match (lr, mb_impure_comps(l)) {
    (false, Some(impure)) => {
      let pa = l.map(x => mb_uexpr(c, env, la, ind + 2, x, []))
      (pa, mb_bind_rtl(c, true, pa, impure))
    }
    _ => (l.map(x => mb_uexpr(c, env, la, ind, x, [])), [])
  }
  match t {
    MLcons(_, r, _) => mb_ucons(c, r, pa, binds, ind)
    _ => {
      let v = mb_tup(pa)
      if binds.is_empty() {
        v
      } else {
        mb_block(ind, binds, v)
      }
    }
  }
}

///|
/// A call from universal code of a typed function [head] of type [t].
fn mb_typed_call_from_u(
  c : Ctx,
  head : String,
  k : Int32,
  thunk : Bool,
  t : @extraction.MlType,
  args : Array[String],
) -> String raise {
  let none = (_ : Int32, _ : Bool) => (None : String?)
  if thunk || k == 0 {
    let h = if thunk { head + "()" } else { head }
    return mb_uapp(mb_box(c, none, t, h), args[:])
  }
  let n = args.length()
  if n >= k {
    let (ts, rt) = mb_decomp(t, k)
    if ts.length() < k {
      return mb_fail("internal: arity of " + head)
    }
    let pa = ts.mapi((i, ti) => mb_unbox(c, none, ti, args[i]))
    let call = match mb_infix_op(head) {
      Some(op) if k == 2 => mb_infix(op, pa[0], pa[1])
      _ => mb_paren(head) + "(" + pa.join(", ") + ")"
    }
    mb_uapp(mb_box(c, none, rt, call), args[k:])
  } else {
    let (binds, args) = mb_bind_args(c, args)
    let xs = Array::makei(k - n, _ => c.fresh("x"))
    let s = mb_ulam(
      xs[:],
      mb_typed_call_from_u(c, head, k, false, t, args + xs),
    )
    mb_with_binds(binds, s)
  }
}

///|
/// A reference to a constant in universal code.
fn mb_uglob(
  c : Ctx,
  r : @extraction.Global,
  args : Array[String],
) -> String raise {
  let info = mb_ginfo.val.get(r)
  if @extraction.is_inline_custom(r) {
    let s = @extraction.find_custom(r)
    return match info {
      Some(i) =>
        mb_typed_call_from_u(c, mb_paren(s), i.arity, false, i.typ, args)
      None => mb_fail("unknown type of the custom constant \"" + s + "\"")
    }
  }
  let name = mb_global(c, Term, r)
  match info {
    Some(i) =>
      if i.univ {
        mb_call(c, true, name + "__u", i.arity, i.thunk, args)
      } else {
        mb_typed_call_from_u(c, name, i.arity, i.thunk, i.typ, args)
      }
    None => mb_fail("unknown constant " + name)
  }
}

///|
/// The type of the values of an inductive, with its parameters as
/// [RocqObj] (the type variables).
fn mb_ind_type(indr : @extraction.Global) -> @extraction.MlType {
  let n = match mb_inds.val.get(indr) {
    Some(ii) => ii.ind.ind_packets[ii.packet].ip_vars.length()
    None => 0
  }
  Tglob(indr, @list.List(Array::makei(n, i => @extraction.MlType::Tvar(i + 1))))
}

///|
/// The argument types of a constructor (over the parameters).
fn mb_ctor_types(r : @extraction.Global) -> Array[@extraction.MlType] raise {
  match mb_ctors.val.get(r) {
    Some((ind, i, j)) => ind.ind_packets[i].ip_types[j].to_array()
    None => mb_fail("unknown constructor")
  }
}

///|
/// The tag of a constructor (its 0-based index).
fn mb_ctor_tag(r : @extraction.Global) -> Int32 {
  match r.glob {
    ConstructRef(c) => c.idx - 1
    _ => 0
  }
}

///|
/// A constructor application in universal code, after the [let]s [binds]
/// of its arguments (see [mb_tcons]).
fn mb_ucons(
  c : Ctx,
  r : @extraction.Global,
  pa : Array[String],
  binds : Array[String],
  ind : Int32,
) -> String raise {
  let pa = mb_fit_args(c, r, pa)
  let indr = mb_ind_of_ctor(r).unwrap()
  let none = (_ : Int32, _ : Bool) => (None : String?)
  let with_binds = v => {
    if binds.is_empty() {
      v
    } else {
      mb_block(ind, binds, v)
    }
  }
  match mb_direct_custom(indr) {
    Some(d) => return with_binds(mb_direct_value(d, r, pa))
    None => ()
  }
  match mb_custom_ctor_of(r) {
    Some(s) => {
      let ts = mb_ctor_types(r)
      let ta = pa.mapi((i, a) => mb_unbox(c, none, ts[i], a))
      return with_binds(
        mb_box(c, none, mb_ind_type(indr), mb_custom_ctor(s, ta)),
      )
    }
    None => ()
  }
  let (pre, suf) = mb_con_parts(mb_ctor_tag(r), pa.length())
  if mb_is_coind(c, indr) {
    "RocqObj::Lz(RocqLazy::make(fn() { " +
    with_binds(pre + pa.join(", ") + suf) +
    " }))"
  } else {
    with_binds(mb_share(pre, pa, suf, "RocqObj"))
  }
}

///|
/// Has the inductive [indr] no parameter?
fn mb_ind_monomorphic(indr : @extraction.Global) -> Bool {
  match mb_inds.val.get(indr) {
    Some(ii) => ii.ind.ind_packets[ii.packet].ip_vars.is_empty()
    None => false
  }
}

///|
/// The custom inductives whose values universal code builds and matches
/// directly, without going through the typed representation.
priv enum DirectCustom {
  /// [RocqObj::Opt]
  DOption
  /// [RocqObj::Tup]
  DTuple
}

///|
/// Is the inductive [indr] extracted as [Option] or as a tuple, with
/// constructors whose arguments are its parameters (boxed as they are)?
fn mb_direct_custom(indr : @extraction.Global) -> DirectCustom? {
  guard mb_custom_of_type(indr) is Some(s) else { None }
  guard mb_inds.val.get(indr) is Some(ii) else { None }
  let p = ii.ind.ind_packets[ii.packet]
  if !p.ip_types.iter().all(l => l.iter().all(t => t is Tvar(_))) {
    return None
  }
  let ctors = p.ip_consnames_ref.map(mb_custom_ctor_of)
  match ctors {
    [Some("")] if mb_is_tuple_custom(s, p.ip_types[0].length()) &&
      p.ip_types[0].length() == p.ip_vars.length() &&
      p.ip_types[0]
      .to_array()
      .mapi((i, t) => t is Tvar(j) && j == i + 1)
      .all(b => b) => Some(DTuple)
    [Some("Some"), Some("None")] | [Some("None"), Some("Some")] if s.replace_all(
        old=" ",
        new="",
      )
      is ("Option" | "Option[$0]") &&
      p.ip_vars.length() == 1 &&
      p.ip_types
      .mapi((j, l) => {
        l.length() == (if ctors[j] == Some("Some") { 1 } else { 0 })
      })
      .all(b => b) => Some(DOption)
    _ => None
  }
}

///|
/// [mb_direct_custom] of the type of the constructor [r].
fn mb_direct_custom_ctor(r : @extraction.Global) -> DirectCustom? {
  match mb_ind_of_ctor(r) {
    Some(i) => mb_direct_custom(i)
    None => None
  }
}

///|
/// The constructor [r] of a [DirectCustom] applied to [pa], in universal
/// code.
fn mb_direct_value(
  d : DirectCustom,
  r : @extraction.Global,
  pa : Array[String],
) -> String {
  match d {
    DTuple => {
      let (pre, suf) = mb_tup_parts(pa.length())
      mb_share(pre, pa, suf, "RocqObj")
    }
    DOption =>
      if mb_custom_ctor_of(r) == Some("Some") {
        mb_share("RocqObj::Opt(Some(", pa, "))", "RocqObj")
      } else {
        mb_share("RocqObj::Opt(None", [], ")", "RocqObj")
      }
  }
}

///|
/// The pattern of the constructor [r] of a [DirectCustom], in universal
/// code.
fn mb_direct_pat(
  d : DirectCustom,
  r : @extraction.Global,
  ps : Array[String],
) -> String {
  match d {
    DTuple => mb_tup(ps)
    DOption =>
      if mb_custom_ctor_of(r) == Some("Some") {
        "RocqObj::Opt(Some(" + ps.join(", ") + "))"
      } else {
        "RocqObj::Opt(None)"
      }
  }
}

///|
/// The constructor of the patterns of a match, if any.
fn mb_case_ctor(pv : Array[@extraction.MlBranch]) -> @extraction.Global? {
  for br in pv {
    match br.1 {
      Pusual(r) | Pcons(r, _) => return Some(r)
      _ => ()
    }
  }
  None
}

///|
/// A pattern in universal code (the value is a [RocqObj]).
fn mb_upat(
  c : Ctx,
  ids : Array[String],
  env : @extraction.Env,
  p : @extraction.MlPattern,
) -> String raise {
  match p {
    Pusual(r) => {
      if mb_direct_custom_ctor(r) is Some(d) {
        return mb_direct_pat(d, r, mb_fit_args(c, r, ids.map(mb_var)))
      }
      if mb_custom_ctor_of(r) is Some(_) {
        return mb_fail("deep pattern on a custom constructor in universal code")
      }
      mb_con(mb_ctor_tag(r), mb_fit_args(c, r, ids.map(mb_var)))
    }
    Pcons(r, l) => {
      if mb_direct_custom_ctor(r) is Some(d) {
        let ps = l.map(p => mb_upat(c, ids, env, p)).to_array()
        return mb_direct_pat(d, r, mb_fit_args(c, r, ps))
      }
      if mb_custom_ctor_of(r) is Some(_) {
        return mb_fail("deep pattern on a custom constructor in universal code")
      }
      mb_con(mb_ctor_tag(r), l.map(p => mb_upat(c, ids, env, p)).to_array())
    }
    Ptuple(l) => mb_tup(l.map(p => mb_upat(c, ids, env, p)).to_array())
    Pwild => "_"
    Prel(n) => mb_var(@extraction.get_db_name(n, env))
  }
}

///|
/// A match in universal code.
fn mb_ucase(
  c : Ctx,
  env : @extraction.Env,
  la : LocalAr,
  ind : Int32,
  typ : @extraction.MlType,
  e : @extraction.MlAst,
  pv : Array[@extraction.MlBranch],
) -> String raise {
  let none = (_ : Int32, _ : Bool) => (None : String?)
  let pe = if mb_lr_scrutinee(e, pv) && !@extraction.is_custom_match(pv) {
    mb_utuple(c, env, la, ind + 2, e, true)
  } else {
    mb_uexpr(c, env, la, ind + 2, e, [])
  }
  let r0 = mb_case_ctor(pv)
  let custom = match r0 {
    Some(r) =>
      mb_custom_ctor_of(r) is Some(_) && mb_direct_custom_ctor(r) is None
    None => false
  }
  if @extraction.is_custom_match(pv) || custom {
    if @extraction.is_custom_match(pv) && !@extraction.is_regular_match(pv) {
      return @lib.user_err(
        @lib.str("Cannot mix yet user-given match and general patterns."),
      )
    }
    let indr = mb_ind_of_ctor(r0.unwrap()).unwrap()
    let scrut = mb_unbox(c, none, mb_ind_type(indr), pe)
    // a branch: the typed arguments of the constructor are rebound boxed
    let branch = (br : @extraction.MlBranch, as_fun : Bool) => {
      let (ids, p, body) = br
      let (ids_, env_) = @extraction.push_vars(
        ids.rev_map(@extraction.id_of_mlid),
        env,
      )
      let la_ = mb_remove_all(la, ids_)
      let names = ids_.rev().to_array()
      let names = match p {
        Pusual(r) => mb_fit_args(c, r, names)
        _ => names
      }
      let rebind = []
      let pat = match p {
        Pusual(r) => {
          let ts = mb_ctor_types(r)
          for i, n in names {
            if n != @extraction.dummy_name {
              rebind.push(
                "let " +
                mb_var(n) +
                " : RocqObj = " +
                mb_box(c, none, ts[i], mb_var(n)),
              )
            }
          }
          if as_fun {
            ""
          } else {
            mb_custom_ctor_pat(mb_custom_ctor_of(r).unwrap(), names.map(mb_var))
          }
        }
        Pcons(r, l) =>
          if !l.iter().all(x => x is Pwild) {
            mb_fail("deep pattern on a custom constructor in universal code")
          } else {
            mb_custom_ctor_pat(
              mb_custom_ctor_of(r).unwrap(),
              l.map(_ => "_").to_array(),
            )
          }
        Pwild => "_"
        Prel(n) => {
          let x = mb_var(@extraction.get_db_name(n, env_))
          rebind.push(
            "let " + x + " : RocqObj = " + mb_box(c, none, mb_ind_type(indr), x),
          )
          x
        }
        Ptuple(_) =>
          mb_fail("tuple pattern on a custom constructor in universal code")
      }
      let pb = mb_uexpr(c, env_, la_, ind + 4, body, [])
      (
        pat,
        names,
        if rebind.is_empty() {
          pb
        } else {
          mb_block(ind + 2, rebind, pb)
        },
      )
    }
    if @extraction.is_custom_match(pv) {
      let brs = pv.map(br => {
        let (_, names, pb) = branch(br, true)
        if names.is_empty() {
          "fn(_) { " + pb + " }"
        } else {
          let mut s = pb
          for i = names.length() - 1; i >= 0; i = i - 1 {
            s = "fn(" + mb_var(names[i]) + ") { " + s + " }"
          }
          s
        }
      })
      let m = @extraction.find_custom_match(pv)
      return mb_paren(m) +
        "(" +
        mb_nl(ind + 2) +
        (brs + [scrut]).join("," + mb_nl(ind + 2)) +
        mb_nl(ind) +
        ")"
    }
    if mb_is_ifthenelse(pv) {
      let pthe = mb_uexpr(c, env, la, ind + 2, pv[0].2, [])
      let pels = mb_uexpr(c, env, la, ind + 2, pv[1].2, [])
      return "if " +
        mb_subject(scrut) +
        " {" +
        mb_nl(ind + 2) +
        pthe +
        mb_nl(ind) +
        "} else {" +
        mb_nl(ind + 2) +
        pels +
        mb_nl(ind) +
        "}"
    }
    let buf = StringBuilder()
    buf.write_string("match " + mb_subject(scrut) + " {")
    for br in pv {
      let (pat, _, pb) = branch(br, false)
      buf.write_string(mb_nl(ind + 2) + pat + " => " + pb)
    }
    buf.write_string(mb_nl(ind) + "}")
    return buf.to_string()
  }
  let coind = mb_is_coind_type(c, typ) ||
    (match r0 {
      Some(r) => mb_is_coind(c, mb_ind_of_ctor(r).unwrap())
      None => false
    })
  // a variable pattern binds the lazy value itself, as in typed code
  let lazy_var = if coind && pv.iter().any(br => br.1 is Prel(_)) {
    Some(c.fresh("s"))
  } else {
    None
  }
  let head = match lazy_var {
    Some(sv) => "rocq_force(" + sv + ")"
    None if coind => "rocq_force(" + pe + ")"
    None => pe
  }
  let buf = StringBuilder()
  buf.write_string("match " + mb_subject(head) + " {")
  let mut total = false
  for br in pv {
    let (ids, p, body) = br
    let (ids_, env_) = @extraction.push_vars(
      ids.rev_map(@extraction.id_of_mlid),
      env,
    )
    let la_ = mb_remove_all(la, ids_)
    let pp = mb_upat(c, ids_.rev().to_array(), env_, p)
    if p is (Pwild | Prel(_)) {
      total = true
    }
    let pb = mb_uexpr(c, env_, la_, ind + 2, body, [])
    let (pp, pb) = match lazy_var {
      Some(sv) if p is Prel(_) =>
        ("_", mb_block(ind + 2, ["let " + pp + " : RocqObj = " + sv], pb))
      _ => (pp, pb)
    }
    buf.write_string(mb_nl(ind + 2) + pp + " => " + pb)
  }
  if !total {
    buf.write_string(mb_nl(ind + 2) + "_ => " + mb_abort("rocq: match failure"))
  }
  buf.write_string(mb_nl(ind) + "}")
  match lazy_var {
    Some(sv) =>
      mb_block(ind, ["let " + sv + " : RocqObj = " + pe], buf.to_string())
    None => buf.to_string()
  }
}

///|
/// The arguments (patterns or expressions) of the constructor [r]: with
/// [Extraction Conservative Types], patterns and applications also have
/// the logical arguments that the constructor type drops; they are removed
/// according to [extracted_constructor_mask].
fn mb_fit_args(
  c : Ctx,
  r : @extraction.Global,
  ps : Array[String],
) -> Array[String] raise {
  let n = match mb_ctors.val.get(r) {
    Some((ind, i, j)) => ind.ind_packets[i].ip_types[j].length()
    None => return ps
  }
  if ps.length() <= n {
    return ps
  }
  let mask = @extraction.extracted_constructor_mask(
    c.table,
    @library.Global::env(),
    r,
  )
  if mask.length() != ps.length() {
    return mb_fail("constructor applied to an unexpected number of arguments")
  }
  let res = []
  for k, p in ps {
    if mask[k] {
      res.push(p)
    }
  }
  res
}

///|
/// The arguments of a partial application are evaluated once, before the
/// closure is built (call by value, and sharing): the arguments that are
/// not variables or literals are bound to fresh names.
fn mb_bind_args(
  c : Ctx,
  args : Array[String],
) -> (Array[String], Array[String]) {
  let binds = []
  let res = []
  for a in args {
    if mb_trivial(a) {
      res.push(a)
    } else {
      let x = c.fresh("a")
      binds.push("let " + x + " = " + a)
      res.push(x)
    }
  }
  (binds, res)
}

///|
fn mb_with_binds(binds : Array[String], s : String) -> String {
  if binds.is_empty() {
    s
  } else {
    "{ " + binds.join("; ") + "; " + s + " }"
  }
}

///|
/// A number or unit literal.
fn mb_is_literal(a : String) -> Bool {
  a == "()" ||
  (
    a.length() > 0 &&
    a
    .iter()
    .all(ch => (ch >= '0' && ch <= '9') || ch == 'N' || ch == 'L' || ch == '-')
  )
}
