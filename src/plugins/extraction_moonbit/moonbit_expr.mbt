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
/// Application in the universal representation.
fn mb_uapp(h : String, args : ArrayView[String]) -> String {
  let mut acc = h
  for a in args {
    acc = "rocq_app(" + acc + ", " + a + ")"
  }
  acc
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
    for i = xs.length() - 1; i >= 0; i = i - 1 {
      s = if univ {
        "RocqObj::Fun(fn(" + xs[i] + ") { " + s + " })"
      } else {
        "fn(" + xs[i] + ") { " + s + " }"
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
    mb_id(id)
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

// The typed printer.

///|
/// Is [a], bound by a local [let], inlined? Local functions are: MoonBit
/// does not generalize local definitions, and a function that is
/// polymorphic in Rocq ([let len := fun A (l : list A) => .. in ..]) may
/// be used at several types. Its type arguments may have been removed by
/// the optimizations, and the backend has no types to tell: every local
/// function is inlined (a function is a value: the meaning is unchanged).
fn mb_inline_let(a : @extraction.MlAst) -> Bool {
  a is MLlam(_)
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
        Some(k) => mb_call(c, false, mb_id(id), k, k == 0, args)
        None => mb_app(mb_id(id), args[:])
      }
    }
    MLapp(f, a) => {
      let stl = a.map(x => mb_texpr(c, env, la, ind, x, [])).to_array()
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
    MLcons(_, r, a) => {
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
      let pa = a.map(x => mb_texpr(c, env, la, ind, x, [])).to_array()
      mb_tcons(c, r, pa)
    }
    MLtuple(l) => {
      let pa = l.map(x => mb_texpr(c, env, la, ind, x, [])).to_array()
      mb_app("(" + pa.join(", ") + ")", args[:])
    }
    MLcase(typ, e, pv) => mb_app(mb_tcase(c, env, la, ind, typ, e, pv), args[:])
    MLfix(i, ids, defs) => mb_fix(c, false, env, la, ind, i, ids, defs, args)
    MLexn(s) => mb_abort(s)
    MLdummy(_) => "()"
    MLaxiom(s) => mb_abort("AXIOM TO BE REALIZED (" + s + ")")
    MLmagic(a) => mb_texpr(c, env, la, ind, a, args)
    MLuint(i) => i.to_string() + "L"
    MLfloat(f) => mb_float_lit(f)
    MLstring(s) => mb_bytes_lit(s)
    MLparray(t, d) => {
      let pa = t.map(x => mb_texpr(c, env, la, ind, x, []))
      let pd = mb_texpr(c, env, la, ind, d, [])
      "rocq_parray_of_array([" + pa.join(", ") + "], " + pd + ")"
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
/// A constructor application in typed code.
fn mb_tcons(
  c : Ctx,
  r : @extraction.Global,
  pa : Array[String],
) -> String raise {
  let pa = mb_fit_args(c, r, pa)
  match mb_custom_ctor_of(r) {
    Some(s) => return mb_custom_ctor(s, pa)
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
        tn + "::" + cn + "(" + pa.join(", ") + ")"
      }
    }
  }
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
  let head = mb_texpr(c, env, la, ind, e, [])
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
    if names.length() == 1 {
      fns.push(
        "fn " +
        mb_id(name) +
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
        mb_id(name) +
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
  let call = mb_call(c, univ, mb_id(names[i]), k, k == 0, args)
  mb_block(ind, fns, call)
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
        Some(k) => mb_call(c, true, mb_id(id), k, k == 0, args)
        None => mb_uapp(mb_id(id), args[:])
      }
    }
    MLapp(f, a) => {
      let stl = a.map(x => mb_uexpr(c, env, la, ind, x, [])).to_array()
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
      let b = mb_uexpr(c, env_, la, ind + 2 * n, body, [])
      let mut s = b
      for i = n - 1; i >= 0; i = i - 1 {
        s = "RocqObj::Fun(fn(" +
          mb_var(names[i]) +
          ") {" +
          mb_nl(ind + 2 * (i + 1)) +
          s +
          mb_nl(ind + 2 * i) +
          "})"
      }
      mb_uapp(s, args[:])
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
    MLcons(_, r, a) => {
      if @extraction.is_native_char(t) || @extraction.is_native_string(t) {
        let v = mb_texpr(c, env, la, ind, t, [])
        return if @extraction.is_native_char(t) {
          "RocqObj::C(" + v + ")"
        } else {
          "RocqObj::S(" + v + ")"
        }
      }
      let pa = a.map(x => mb_uexpr(c, env, la, ind, x, [])).to_array()
      mb_uapp(mb_ucons(c, r, pa), args[:])
    }
    MLtuple(l) => {
      let pa = l.map(x => mb_uexpr(c, env, la, ind, x, [])).to_array()
      mb_uapp("RocqObj::Tup([" + pa.join(", ") + "])", args[:])
    }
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
    MLparray(t, d) => {
      let pa = t.map(x => mb_uexpr(c, env, la, ind, x, []))
      let pd = mb_uexpr(c, env, la, ind, d, [])
      "RocqObj::PA(rocq_parray_of_array([" + pa.join(", ") + "], " + pd + "))"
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
    let mut s = mb_typed_call_from_u(c, head, k, false, t, args + xs)
    for i = xs.length() - 1; i >= 0; i = i - 1 {
      s = "RocqObj::Fun(fn(" + xs[i] + ") { " + s + " })"
    }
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
/// A constructor application in universal code.
fn mb_ucons(
  c : Ctx,
  r : @extraction.Global,
  pa : Array[String],
) -> String raise {
  let pa = mb_fit_args(c, r, pa)
  let indr = mb_ind_of_ctor(r).unwrap()
  let none = (_ : Int32, _ : Bool) => (None : String?)
  match mb_custom_ctor_of(r) {
    Some(s) => {
      let ts = mb_ctor_types(r)
      let ta = pa.mapi((i, a) => mb_unbox(c, none, ts[i], a))
      return mb_box(c, none, mb_ind_type(indr), mb_custom_ctor(s, ta))
    }
    None => ()
  }
  let v = "RocqObj::Con(" +
    mb_ctor_tag(r).to_string() +
    ", [" +
    pa.join(", ") +
    "])"
  if mb_is_coind(c, indr) {
    "RocqObj::Lz(RocqLazy::make(fn() { " + v + " }))"
  } else {
    v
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
      if mb_custom_ctor_of(r) is Some(_) {
        return mb_fail("deep pattern on a custom constructor in universal code")
      }
      "RocqObj::Con(" +
      mb_ctor_tag(r).to_string() +
      ", [" +
      mb_fit_args(c, r, ids.map(mb_var)).join(", ") +
      "])"
    }
    Pcons(r, l) => {
      if mb_custom_ctor_of(r) is Some(_) {
        return mb_fail("deep pattern on a custom constructor in universal code")
      }
      "RocqObj::Con(" +
      mb_ctor_tag(r).to_string() +
      ", [" +
      l.map(p => mb_upat(c, ids, env, p)).to_array().join(", ") +
      "])"
    }
    Ptuple(l) =>
      "RocqObj::Tup([" +
      l.map(p => mb_upat(c, ids, env, p)).to_array().join(", ") +
      "])"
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
  let pe = mb_uexpr(c, env, la, ind + 2, e, [])
  let r0 = mb_case_ctor(pv)
  let custom = match r0 {
    Some(r) => mb_custom_ctor_of(r) is Some(_)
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
  let head = if coind { "rocq_force(" + pe + ")" } else { pe }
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
    buf.write_string(mb_nl(ind + 2) + pp + " => " + pb)
  }
  if !total {
    buf.write_string(mb_nl(ind + 2) + "_ => " + mb_abort("rocq: match failure"))
  }
  buf.write_string(mb_nl(ind) + "}")
  buf.to_string()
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
    if mb_is_path(a) || mb_is_literal(a) {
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
