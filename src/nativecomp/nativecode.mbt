// Port of kernel/nativecode.ml: the mllambda code generation phase of the
// native compiler. mllambda represents a fragment of ML; upstream prints it
// as OCaml code, here nativewasm.mbt compiles it to a WebAssembly module.
//
// Deviations from upstream:
// - Link information. Upstream keeps a [link_info ref] in each entry of the
//   environment. The port's environment has no such field, so the link
//   state is a side table ([link_table]) keyed by the user name of the
//   constant or inductive and holding the body it was compiled from: an
//   entry is only used for a body that is physically the same, so a
//   redefinition (Undo, Reset, a new environment) is recompiled.
// - The checked primitives' test ([compile_cond]): upstream tests "all
//   arguments are immediate integers" with a land of the OCaml values; here
//   the test is a conjunction of [Is_int] (Int63 values are boxed).
// - Globals are not hash-consed (upstream shares alpha-equivalent globals of
//   a compilation unit); this only changes the size of the code.
// - [rec_pos] of fixpoints is a symbol ([SymbRecPos]) instead of an OCaml
//   array literal.

///|
/// Nativecode.lname: local names (the name is for debugging only).
pub(all) struct LName {
  lname : @kernel.Name
  luid : Int32
}

///|
/// Nativecode.gname
pub(all) enum GName {
  Gind(String, @kernel.Inductive)
  Gconstant(String, @kernel.Constant)
  Gproj(String, @kernel.Inductive, Int32)
  Gcase(String?, Int32)
  Gpred(String?, Int32)
  Gfixtype(String?, Int32)
  Gnorm(String?, Int32)
  Gnormtbl(String?, Int32)
  Ginternal(String)
  Grel(Int32)
  Gnamed(String)
}

///|
/// Nativevalues.annot_sw
pub(all) struct AnnotSw {
  asw_ind : @kernel.Inductive
  asw_reloc : Array[(Int32, Int32)]
  asw_prefix : String
}

///|
/// Nativevalues.symbol (with [SymbRecPos], see the header).
pub(all) enum Symbol {
  SymbValue(NValue)
  SymbSort(@kernel.Sort)
  SymbName(@kernel.Name)
  SymbConst(@kernel.Constant)
  SymbMatch(AnnotSw)
  SymbInd(@kernel.Inductive)
  SymbEvar(Int32)
  SymbInstance(@kernel.Instance)
  SymbProj(@kernel.Inductive, Int32)
  SymbRecPos(Array[Int32])
}

///|
/// Nativecode.primitive
pub(all) enum Primitive {
  Mk_prod
  Mk_sort
  Mk_ind
  Mk_const
  Mk_sw
  Mk_fix(Array[Int32], Int32)
  Mk_cofix(Int32)
  Mk_rel(Int32)
  Mk_var(String)
  Mk_proj
  Is_int
  Is_float
  Is_string
  Is_parray
  Cast_accu
  Array_get
  Force_cofix
  Mk_uint
  Mk_float
  Mk_string
  Mk_int
  Val_to_int
  Mk_evar
  MLand
  MLnot
  MLland
  MLmagic
  MLsubst_instance_instance
  MLsubst_instance_sort
  MLparray_of_array
  Get_value
  Get_sort
  Get_name
  Get_const
  Get_match
  Get_ind
  Get_evar
  Get_instance
  Get_proj
  Get_rec_pos
  Get_symbols
  Lazy
  Coq_primitive(@kernel.CPrimitive, Bool) // check for accu
  Mk_empty_instance
}

///|
/// Nativecode.mllambda
pub(all) enum ML {
  MLlocal(LName)
  MLglobal(GName)
  MLprimitive(Primitive, Array[ML])
  MLlam(Array[LName], ML)
  MLletrec(Array[(LName, Array[LName], ML)], ML)
  MLlet(LName, ML, ML)
  MLapp(ML, Array[ML])
  MLif(ML, ML, ML)
  /// argument, accu branch, branches
  MLmatch(AnnotSw, ML, ML, Array[(Array[MLPattern], ML)])
  /// prefix, inductive name, tag, arguments
  MLconstruct(String, @kernel.Inductive, Int32, Array[ML])
  MLint(Int32)
  MLuint(Int64)
  MLfloat(Double)
  MLstring(Bytes)
  MLsetref(String, ML)
  MLsequence(ML, ML)
  MLarray(Array[ML])
  MLisaccu(String, @kernel.Inductive, ML)
}

///|
/// Nativecode.mllam_pattern
pub(all) enum MLPattern {
  ConstPattern(Int32)
  NonConstPattern(Int32, Array[LName?])
}

///|
/// Nativecode.global
pub(all) enum Global {
  Gtblnorm(GName, Array[LName], Array[ML])
  Gtblcofix(GName, Array[LName], Array[ML])
  Gtblfixtype(GName, Array[LName], Array[ML])
  Glet(GName, ML)
  Gletcase(GName, Array[LName], AnnotSw, ML, ML, Array[(Array[MLPattern], ML)])
  Gopen(String)
  Gtype(@kernel.Inductive, Array[(Int32, Int32)])
  Gcomment(String)
}

// ---------------------------------------------------------------------------
// Names

///|
fn escape_underscore(s : String) -> String {
  if !s.contains("_") {
    return s
  }
  let sb = StringBuilder()
  for c in s {
    if c == '_' {
      sb.write_string("__")
    } else {
      sb.write_char(c)
    }
  }
  sb.to_string()
}

///|
fn list_of_mp(mp : @kernel.ModPath, acc : Array[String]) -> Array[String] {
  match mp {
    MPdot(mp, l) => list_of_mp(mp, ["_d", escape_underscore(l)] + acc)
    MPfile(dp) => ["_f"] + dp.ids.map(escape_underscore) + acc
    MPbound(mbid) =>
      ["_b", escape_underscore(mbid.id), "_u" + mbid.uid.to_string()] + acc
  }
}

///|
/// Nativecode.string_of_kn: this function **must** be injective for
/// soundness. (Bound modules also carry their unique number.)
pub fn string_of_kn(kn : @kernel.KerName) -> String {
  let mp = list_of_mp(kn.modpath, [])
  mp.join("_l") + "_l" + escape_underscore(kn.label)
}

///|
fn string_of_con(c : @kernel.Constant) -> String {
  string_of_kn(c.user)
}

///|
fn string_of_mind(m : @kernel.MutInd) -> String {
  string_of_kn(m.user)
}

///|
fn string_of_label_def(l : String?) -> String {
  match l {
    None => ""
    Some(l) => l
  }
}

///|
/// Nativecode.string_of_gname
pub fn string_of_gname(g : GName) -> String {
  match g {
    Gind(prefix, ind) =>
      "\{prefix}indaccu_\{string_of_mind(ind.mind)}_\{ind.idx}"
    Gconstant(prefix, c) => "\{prefix}const_\{string_of_con(c)}"
    Gproj(prefix, ind, i) =>
      "\{prefix}proj_\{string_of_mind(ind.mind)}_\{ind.idx}_\{i}"
    Gcase(l, i) => "case_\{string_of_label_def(l)}_\{i}"
    Gpred(l, i) => "pred_\{string_of_label_def(l)}_\{i}"
    Gfixtype(l, i) => "fixtype_\{string_of_label_def(l)}_\{i}"
    Gnorm(l, i) => "norm_\{string_of_label_def(l)}_\{i}"
    Ginternal(s) => s
    Gnormtbl(l, i) => "normtbl_\{string_of_label_def(l)}_\{i}"
    Grel(i) => "rel_\{i}"
    Gnamed(id) => "named_\{id}"
  }
}

///|
/// The name of a global without its prefix (the name it is exported with).
pub fn export_name_of_gname(g : GName) -> String {
  match g {
    Gind(_, ind) => string_of_gname(Gind("", ind))
    Gconstant(_, c) => string_of_gname(Gconstant("", c))
    Gproj(_, ind, i) => string_of_gname(Gproj("", ind, i))
    _ => string_of_gname(g)
  }
}

///|
/// The prefix of a global: "" for the current module, the name of the
/// module that exports it otherwise.
pub fn prefix_of_gname(g : GName) -> String {
  match g {
    Gind(p, _) | Gconstant(p, _) | Gproj(p, _, _) => p
    _ => ""
  }
}

// ---------------------------------------------------------------------------
// Alpha-equivalence and free variables

///|
fn eq_gname(g1 : GName, g2 : GName) -> Bool {
  string_of_gname(g1) == string_of_gname(g2)
}

///|
fn eq_annot_sw(a1 : AnnotSw, a2 : AnnotSw) -> Bool {
  a1.asw_ind.user_equal(a2.asw_ind) && a1.asw_prefix == a2.asw_prefix
}

///|
fn eq_primitive(p1 : Primitive, p2 : Primitive) -> Bool {
  match (p1, p2) {
    (Mk_fix(r1, i1), Mk_fix(r2, i2)) => r1 == r2 && i1 == i2
    (Mk_cofix(i1), Mk_cofix(i2)) => i1 == i2
    (Mk_rel(i1), Mk_rel(i2)) => i1 == i2
    (Mk_var(id1), Mk_var(id2)) => id1 == id2
    (Coq_primitive(o1, b1), Coq_primitive(o2, b2)) => o1 == o2 && b1 == b2
    (Mk_fix(_), _)
    | (Mk_cofix(_), _)
    | (Mk_rel(_), _)
    | (Mk_var(_), _)
    | (Coq_primitive(_), _) => false
    _ => primitive_index(p1) == primitive_index(p2)
  }
}

///|
fn primitive_index(p : Primitive) -> Int32 {
  match p {
    Mk_prod => 0
    Mk_sort => 1
    Mk_ind => 2
    Mk_const => 3
    Mk_sw => 4
    Mk_fix(_) => 5
    Mk_cofix(_) => 6
    Mk_rel(_) => 7
    Mk_var(_) => 8
    Mk_proj => 9
    Is_int => 10
    Is_float => 11
    Is_string => 12
    Is_parray => 13
    Cast_accu => 14
    Array_get => 15
    Force_cofix => 16
    Mk_uint => 17
    Mk_float => 18
    Mk_string => 19
    Mk_int => 20
    Val_to_int => 21
    Mk_evar => 22
    MLand => 23
    MLnot => 24
    MLland => 25
    MLmagic => 26
    MLsubst_instance_instance => 27
    MLsubst_instance_sort => 28
    MLparray_of_array => 29
    Get_value => 30
    Get_sort => 31
    Get_name => 32
    Get_const => 33
    Get_match => 34
    Get_ind => 35
    Get_evar => 36
    Get_instance => 37
    Get_proj => 38
    Get_rec_pos => 39
    Get_symbols => 40
    Lazy => 41
    Coq_primitive(_) => 42
    Mk_empty_instance => 43
  }
}

///|
fn push_lnames(
  n : Int32,
  env : @sorted_map.SortedMap[Int32, Int32],
  lns : Array[LName],
) -> @sorted_map.SortedMap[Int32, Int32] {
  let mut env = env
  for i, x in lns {
    env = env.insert(x.luid, n + i)
  }
  env
}

///|
fn opush_lnames(
  n : Int32,
  env : @sorted_map.SortedMap[Int32, Int32],
  lns : Array[LName?],
) -> @sorted_map.SortedMap[Int32, Int32] {
  let mut env = env
  for i, x in lns {
    if x is Some(ln) {
      env = env.insert(ln.luid, n + i)
    }
  }
  env
}

///|
fn[A] array_equal(a : Array[A], b : Array[A], f : (A, A) -> Bool) -> Bool {
  if a.length() != b.length() {
    return false
  }
  for i in 0..<a.length() {
    if !f(a[i], b[i]) {
      return false
    }
  }
  true
}

///|
/// Nativecode.eq_mllambda: [t1 = t2] up to alpha-equivalence, modulo
/// [gn1 = gn2].
fn eq_ml_aux(
  gn1 : GName,
  gn2 : GName,
  n : Int32,
  env1 : @sorted_map.SortedMap[Int32, Int32],
  env2 : @sorted_map.SortedMap[Int32, Int32],
  t1 : ML,
  t2 : ML,
) -> Bool {
  let eq = (a, b) => eq_ml_aux(gn1, gn2, n, env1, env2, a, b)
  match (t1, t2) {
    (MLlocal(ln1), MLlocal(ln2)) =>
      match (env1.get(ln1.luid), env2.get(ln2.luid)) {
        (Some(i1), Some(i2)) => i1 == i2
        (None, None) => ln1.luid == ln2.luid
        _ => false
      }
    (MLglobal(g1), MLglobal(g2)) =>
      eq_gname(g1, g2) ||
      (eq_gname(gn1, g1) && eq_gname(gn2, g2)) ||
      (eq_gname(gn1, g2) && eq_gname(gn2, g1))
    (MLprimitive(p1, a1), MLprimitive(p2, a2)) =>
      eq_primitive(p1, p2) && array_equal(a1, a2, eq)
    (MLlam(l1, b1), MLlam(l2, b2)) =>
      l1.length() == l2.length() &&
      eq_ml_aux(
        gn1,
        gn2,
        n + l1.length(),
        push_lnames(n, env1, l1),
        push_lnames(n, env2, l2),
        b1,
        b2,
      )
    (MLletrec(d1, b1), MLletrec(d2, b2)) => {
      if d1.length() != d2.length() {
        return false
      }
      let env1 = push_lnames(n, env1, d1.map(d => d.0))
      let env2 = push_lnames(n, env2, d2.map(d => d.0))
      let n = n + d1.length()
      array_equal(d1, d2, (x, y) => {
        let (_, a1, m1) = x
        let (_, a2, m2) = y
        a1.length() == a2.length() &&
        eq_ml_aux(
          gn1,
          gn2,
          n + a1.length(),
          push_lnames(n, env1, a1),
          push_lnames(n, env2, a2),
          m1,
          m2,
        )
      }) &&
      eq_ml_aux(gn1, gn2, n, env1, env2, b1, b2)
    }
    (MLlet(l1, d1, b1), MLlet(l2, d2, b2)) =>
      eq(d1, d2) &&
      eq_ml_aux(
        gn1,
        gn2,
        n + 1,
        env1.insert(l1.luid, n),
        env2.insert(l2.luid, n),
        b1,
        b2,
      )
    (MLapp(f1, a1), MLapp(f2, a2)) => eq(f1, f2) && array_equal(a1, a2, eq)
    (MLif(c1, x1, y1), MLif(c2, x2, y2)) =>
      eq(c1, c2) && eq(x1, x2) && eq(y1, y2)
    (MLmatch(an1, c1, ac1, br1), MLmatch(an2, c2, ac2, br2)) =>
      eq_annot_sw(an1, an2) &&
      eq(c1, c2) &&
      eq(ac1, ac2) &&
      eq_branches(gn1, gn2, n, env1, env2, br1, br2)
    (MLconstruct(p1, i1, t1, a1), MLconstruct(p2, i2, t2, a2)) =>
      p1 == p2 && i1.user_equal(i2) && t1 == t2 && array_equal(a1, a2, eq)
    (MLint(i1), MLint(i2)) => i1 == i2
    (MLuint(i1), MLuint(i2)) => i1 == i2
    (MLfloat(f1), MLfloat(f2)) => @kernel.float64_equal(f1, f2)
    (MLstring(s1), MLstring(s2)) => s1 == s2
    (MLsetref(r1, m1), MLsetref(r2, m2)) => r1 == r2 && eq(m1, m2)
    (MLsequence(a1, b1), MLsequence(a2, b2)) => eq(a1, a2) && eq(b1, b2)
    (MLarray(a1), MLarray(a2)) => array_equal(a1, a2, eq)
    (MLisaccu(s1, i1, m1), MLisaccu(s2, i2, m2)) =>
      s1 == s2 && i1.user_equal(i2) && eq(m1, m2)
    _ => false
  }
}

///|
fn eq_branches(
  gn1 : GName,
  gn2 : GName,
  n : Int32,
  env1 : @sorted_map.SortedMap[Int32, Int32],
  env2 : @sorted_map.SortedMap[Int32, Int32],
  br1 : Array[(Array[MLPattern], ML)],
  br2 : Array[(Array[MLPattern], ML)],
) -> Bool {
  let eq_pattern = (p1 : MLPattern, p2 : MLPattern, b1 : ML, b2 : ML) => {
    match (p1, p2) {
      (ConstPattern(t1), ConstPattern(t2)) =>
        t1 == t2 && eq_ml_aux(gn1, gn2, n, env1, env2, b1, b2)
      (NonConstPattern(t1, a1), NonConstPattern(t2, a2)) =>
        t1 == t2 &&
        a1.length() == a2.length() &&
        eq_ml_aux(
          gn1,
          gn2,
          n + a1.length(),
          opush_lnames(n, env1, a1),
          opush_lnames(n, env2, a2),
          b1,
          b2,
        )
      _ => false
    }
  }
  array_equal(br1, br2, (x, y) => {
    let (pl1, b1) = x
    let (pl2, b2) = y
    array_equal(pl1, pl2, (p1, p2) => eq_pattern(p1, p2, b1, b2))
  })
}

///|
let dummy_gname : GName = Grel(0)

///|
/// Nativecode.eq_mllambda (closed version)
pub fn eq_mllambda(t1 : ML, t2 : ML) -> Bool {
  eq_ml_aux(
    dummy_gname,
    dummy_gname,
    0,
    @sorted_map.SortedMap::empty(),
    @sorted_map.SortedMap::empty(),
    t1,
    t2,
  )
}

///|
/// Nativecode.fv_lam: the free local names of [l] (by uid).
pub fn fv_lam(l : ML) -> @sorted_set.SortedSet[Int32] {
  fn aux(
    l : ML,
    bind : @sorted_set.SortedSet[Int32],
    fv : @sorted_set.SortedSet[Int32],
  ) -> @sorted_set.SortedSet[Int32] {
    match l {
      MLlocal(l) => if bind.contains(l.luid) { fv } else { fv.insert(l.luid) }
      MLglobal(_) | MLint(_) | MLuint(_) | MLfloat(_) | MLstring(_) => fv
      MLprimitive(_, args) | MLarray(args) | MLconstruct(_, _, _, args) =>
        args.rev_fold(init=fv, (fv, a) => aux(a, bind, fv))
      MLlam(ln, body) => {
        let bind = ln.fold(init=bind, (b, x) => b.insert(x.luid))
        aux(body, bind, fv)
      }
      MLletrec(bodies, def) => {
        let bind = bodies.fold(init=bind, (b, d) => b.insert(d.0.luid))
        let fv = aux(def, bind, fv)
        bodies.rev_fold(init=fv, (fv, d) => {
          let (_, ln, body) = d
          let bind = ln.fold(init=bind, (b, x) => b.insert(x.luid))
          aux(body, bind, fv)
        })
      }
      MLlet(l, def, body) => aux(body, bind.insert(l.luid), aux(def, bind, fv))
      MLapp(f, args) =>
        args.rev_fold(init=aux(f, bind, fv), (fv, a) => aux(a, bind, fv))
      MLif(t, b1, b2) => aux(t, bind, aux(b1, bind, aux(b2, bind, fv)))
      MLmatch(_, a, p, bs) => {
        let fv = aux(a, bind, aux(p, bind, fv))
        bs.rev_fold(init=fv, (fv, br) => {
          let (cargs, body) = br
          let bind = cargs.fold(init=bind, (bind, pat) => {
            match pat {
              ConstPattern(_) => bind
              NonConstPattern(_, args) =>
                args.fold(init=bind, (bind, o) => {
                  match o {
                    Some(l) => bind.insert(l.luid)
                    None => bind
                  }
                })
            }
          })
          aux(body, bind, fv)
        })
      }
      MLsetref(_, l) | MLisaccu(_, _, l) => aux(l, bind, fv)
      MLsequence(l1, l2) => aux(l1, bind, aux(l2, bind, fv))
    }
  }

  aux(l, @sorted_set.SortedSet::empty(), @sorted_set.SortedSet::empty())
}

///|
pub fn mk_ml_lam(params : Array[LName], body : ML) -> ML {
  if params.is_empty() {
    body
  } else {
    match body {
      MLlam(params2, body) => MLlam(params + params2, body)
      _ => MLlam(params, body)
    }
  }
}

///|
pub fn mk_ml_app(f : ML, args : Array[ML]) -> ML {
  if args.is_empty() {
    f
  } else {
    match f {
      MLapp(f, args2) => MLapp(f, args2 + args)
      _ => MLapp(f, args)
    }
  }
}

///|
fn decompose_ml_lam(c : ML) -> (Array[LName], ML) {
  match c {
    MLlam(ids, c) => (ids, c)
    _ => ([], c)
  }
}

// ---------------------------------------------------------------------------
// Compilation environment

///|
/// Nativecode.cenv
pub(all) struct Cenv {
  mut lname_ctr : Int32
  mut case_ctr : Int32
  mut pred_ctr : Int32
  mut fixtype_ctr : Int32
  mut norm_ctr : Int32
  mut normtbl_ctr : Int32
  mut global_stack : @list.List[Global]
  symb_tbl : Array[Symbol]
  symb_keys : Map[String, Int32]
}

///|
pub fn make_cenv() -> Cenv {
  {
    lname_ctr: -1,
    case_ctr: -1,
    pred_ctr: -1,
    fixtype_ctr: -1,
    norm_ctr: -1,
    normtbl_ctr: -1,
    global_stack: @list.List([]),
    symb_tbl: [],
    symb_keys: {},
  }
}

///|
fn fresh_lname(cenv : Cenv, n : @kernel.Name) -> LName {
  cenv.lname_ctr += 1
  { lname: n, luid: cenv.lname_ctr, }
}

///|
fn fresh_gcase(cenv : Cenv, l : String?) -> GName {
  cenv.case_ctr += 1
  Gcase(l, cenv.case_ctr)
}

///|
fn fresh_gpred(cenv : Cenv, l : String?) -> GName {
  cenv.pred_ctr += 1
  Gpred(l, cenv.pred_ctr)
}

///|
fn fresh_gfixtype(cenv : Cenv, l : String?) -> GName {
  cenv.fixtype_ctr += 1
  Gfixtype(l, cenv.fixtype_ctr)
}

///|
fn fresh_gnorm(cenv : Cenv, l : String?) -> GName {
  cenv.norm_ctr += 1
  Gnorm(l, cenv.norm_ctr)
}

///|
fn fresh_gnormtbl(cenv : Cenv, l : String?) -> GName {
  cenv.normtbl_ctr += 1
  Gnormtbl(l, cenv.normtbl_ctr)
}

///|
fn mk_force_cofix(
  cenv : Cenv,
  prefix : String,
  ind : @kernel.Inductive,
  arg : ML,
) -> ML {
  let name = fresh_lname(cenv, Anonymous)
  MLlet(
    name,
    arg,
    MLif(
      MLisaccu(prefix, ind, MLlocal(name)),
      MLprimitive(Force_cofix, [MLlocal(name)]),
      MLlocal(name),
    ),
  )
}

///|
fn push_global(cenv : Cenv, gn : GName, t : Global) -> GName {
  cenv.global_stack = cenv.global_stack.prepend(t)
  gn
}

///|
fn push_global_let(cenv : Cenv, gn : GName, body : ML) -> GName {
  push_global(cenv, gn, Glet(gn, body))
}

///|
/// A key identifying a symbol up to [eq_symbol] (None: not shared).
fn symbol_key(s : Symbol) -> String? {
  match s {
    SymbValue(_) => None
    SymbSort(s) => Some("S" + s.to_string())
    SymbName(Anonymous) => Some("N_")
    SymbName(Name(id)) => Some("N" + id)
    SymbConst(c) => Some("C" + string_of_con(c))
    SymbMatch(sw) =>
      Some(
        "M" +
        string_of_mind(sw.asw_ind.mind) +
        "_" +
        sw.asw_ind.idx.to_string() +
        "/" +
        sw.asw_prefix,
      )
    SymbInd(ind) =>
      Some("I" + string_of_mind(ind.mind) + "_" + ind.idx.to_string())
    SymbEvar(e) => Some("E" + e.to_string())
    SymbInstance(u) => Some("U" + u.to_string())
    SymbProj(ind, k) =>
      Some(
        "P" +
        string_of_mind(ind.mind) +
        "_" +
        ind.idx.to_string() +
        "_" +
        k.to_string(),
      )
    SymbRecPos(rp) => Some("R" + rp.map(x => x.to_string()).join(","))
  }
}

///|
fn push_symbol(cenv : Cenv, x : Symbol) -> Int32 {
  match symbol_key(x) {
    Some(k) =>
      match cenv.symb_keys.get(k) {
        Some(i) => i
        None => {
          let i = cenv.symb_tbl.length()
          cenv.symb_tbl.push(x)
          cenv.symb_keys[k] = i
          i
        }
      }
    None => {
      let i = cenv.symb_tbl.length()
      cenv.symb_tbl.push(x)
      i
    }
  }
}

///|
/// Nativecode.uinstance
priv enum UInstance {
  UGlobal // treat all levels as globally bound
  ULocal(LName?) // name of the toplevel universe instance when poly
}

///|
/// Nativecode.env
priv struct MEnv {
  env_rel : @list.List[ML]
  env_bound : Int32
  env_urel : Ref[@list.List[(Int32, ML)]]
  env_named : Ref[@list.List[(String, ML)]]
  env_univ : UInstance
  env_const_prefix : (@kernel.Constant) -> String
  env_const_lazy : (@kernel.Constant) -> Bool
  env_mind_prefix : (@kernel.MutInd) -> String
  env_cenv : Cenv
}

///|
fn empty_menv(
  cenv : Cenv,
  univ : UInstance,
  get_const : (@kernel.Constant) -> String,
  const_lazy : (@kernel.Constant) -> Bool,
  get_mind : (@kernel.MutInd) -> String,
) -> MEnv {
  {
    env_rel: @list.List([]),
    env_bound: 0,
    env_urel: Ref(@list.List([])),
    env_named: Ref(@list.List([])),
    env_univ: univ,
    env_const_prefix: get_const,
    env_const_lazy: const_lazy,
    env_mind_prefix: get_mind,
    env_cenv: cenv,
  }
}

///|
fn restart_env(env : MEnv) -> MEnv {
  empty_menv(
    env.env_cenv,
    env.env_univ,
    env.env_const_prefix,
    env.env_const_lazy,
    env.env_mind_prefix,
  )
}

///|
fn push_rel(env : MEnv, id : @kernel.BinderAnnot) -> (LName, MEnv) {
  let loc = fresh_lname(env.env_cenv, id.name)
  (
    loc,
    {
      ..env,
      env_rel: env.env_rel.prepend(MLlocal(loc)),
      env_bound: env.env_bound + 1,
    },
  )
}

///|
fn push_rels(
  env : MEnv,
  ids : Array[@kernel.BinderAnnot],
) -> (Array[LName], MEnv) {
  let lnames = []
  let mut env_rel = env.env_rel
  for id in ids {
    let loc = fresh_lname(env.env_cenv, id.name)
    lnames.push(loc)
    env_rel = env_rel.prepend(MLlocal(loc))
  }
  (lnames, { ..env, env_rel, env_bound: env.env_bound + ids.length(), })
}

///|
fn get_rel(env : MEnv, id : @kernel.Name, i : Int32) -> ML {
  if i <= env.env_bound {
    env.env_rel.nth(i - 1).unwrap()
  } else {
    let i = i - env.env_bound
    for p in env.env_urel.val {
      if p.0 == i {
        return p.1
      }
    }
    let loc = MLlocal(fresh_lname(env.env_cenv, id))
    env.env_urel.val = env.env_urel.val.prepend((i, loc))
    loc
  }
}

///|
fn get_var(env : MEnv, id : String) -> ML {
  for p in env.env_named.val {
    if p.0 == id {
      return p.1
    }
  }
  let loc = MLlocal(fresh_lname(env.env_cenv, Name(id)))
  env.env_named.val = env.env_named.val.prepend((id, loc))
  loc
}

///|
fn fresh_univ(cenv : Cenv) -> LName {
  fresh_lname(cenv, Name("univ"))
}

///|
fn get_prod_name(codom : ML) -> @kernel.Name {
  match codom {
    MLlam(ids, _) => ids[0].lname
    _ => abort("Nativecode.get_prod_name")
  }
}

///|
fn lname_of(l : ML) -> LName {
  match l {
    MLlocal(id) => id
    _ => abort("Nativecode.get_lname")
  }
}

///|
/// Nativecode.fv_params: the free variables of [env], as local names.
fn fv_params(env : MEnv) -> Array[LName] {
  let params = []
  match env.env_univ {
    ULocal(Some(u)) => params.push(u)
    UGlobal | ULocal(None) => ()
  }
  for p in env.env_named.val {
    params.push(lname_of(p.1))
  }
  for p in env.env_urel.val {
    params.push(lname_of(p.1))
  }
  params
}

///|
fn generalize_fv(env : MEnv, body : ML) -> ML {
  mk_ml_lam(fv_params(env), body)
}

///|
fn fv_args(
  env : MEnv,
  fvn : @list.List[(String, ML)],
  fvr : @list.List[(Int32, ML)],
) -> Array[ML] {
  let args = []
  match env.env_univ {
    ULocal(Some(u)) => args.push(MLlocal(u))
    UGlobal | ULocal(None) => ()
  }
  for p in fvn {
    args.push(get_var(env, p.0))
  }
  for p in fvr {
    let n = lname_of(p.1)
    args.push(get_rel(env, n.lname, p.0))
  }
  args
}

///|
fn get_value_code(i : Int32) -> ML {
  MLprimitive(Get_value, [MLint(i)])
}

///|
fn get_sort_code(i : Int32) -> ML {
  MLprimitive(Get_sort, [MLint(i)])
}

///|
fn get_name_code(i : Int32) -> ML {
  MLprimitive(Get_name, [MLint(i)])
}

///|
fn get_const_code(i : Int32) -> ML {
  MLprimitive(Get_const, [MLint(i)])
}

///|
fn get_match_code(i : Int32) -> ML {
  MLprimitive(Get_match, [MLint(i)])
}

///|
fn get_ind_code(i : Int32) -> ML {
  MLprimitive(Get_ind, [MLint(i)])
}

///|
fn get_evar_code(i : Int32) -> ML {
  MLprimitive(Get_evar, [MLint(i)])
}

///|
fn get_instance_code(i : Int32) -> ML {
  MLprimitive(Get_instance, [MLint(i)])
}

///|
fn get_proj_code(i : Int32) -> ML {
  MLprimitive(Get_proj, [MLint(i)])
}

///|
/// Nativecode.merge_branches: shares the bodies that are alpha-equivalent.
fn merge_branches(t : Array[(MLPattern, ML)]) -> Array[(Array[MLPattern], ML)] {
  let out : Array[(Array[MLPattern], @sorted_set.SortedSet[Int32], ML)] = []
  let rm_params = (fv : @sorted_set.SortedSet[Int32], params : Array[LName?]) => {
    params.map(l => {
      match l {
        Some(l) => if fv.contains(l.luid) { Some(l) } else { None }
        None => None
      }
    })
  }
  for pb in t {
    let (pat, body) = pb
    let mut found = false
    for k in 0..<out.length() {
      let (pats, fv, body2) = out[k]
      if eq_mllambda(body, body2) {
        let p = match pat {
          ConstPattern(_) => pat
          NonConstPattern(tag, args) =>
            NonConstPattern(tag, rm_params(fv, args))
        }
        out[k] = ([p] + pats, fv, body2)
        found = true
        break
      }
    }
    if !found {
      let fv = fv_lam(body)
      let p = match pat {
        ConstPattern(_) => pat
        NonConstPattern(tag, args) => NonConstPattern(tag, rm_params(fv, args))
      }
      out.push(([p], fv, body))
    }
  }
  out.map(x => (x.0, x.2))
}

///|
fn app_prim(p : Primitive, args : Array[ML]) -> ML {
  MLprimitive(p, args)
}

///|
let ml_empty_instance : ML = MLprimitive(Mk_empty_instance, [])

///|
priv enum PrimAux {
  PAprim(
    String,
    @kernel.Constant,
    @kernel.Instance,
    @kernel.CPrimitive,
    Array[PrimAux],
  )
  PAml(ML)
}

///|
/// The checks of compile_cond: the kind of each argument to test.
fn add_check(
  cond : Array[(@kernel.PrimType, ML)],
  targs : Array[@kernel.IndOrType],
  args : Array[PrimAux],
) -> Unit {
  for i in 0..<targs.length() {
    match (targs[i], args[i]) {
      (PITT_type(PT_int63, _), PAml(MLprimitive(Mk_uint, _))) => ()
      (PITT_type(PT_array, _), PAml(MLprimitive(MLparray_of_array, _))) => ()
      (PITT_type(PT_array, _), PAml(MLprimitive(Get_value, _))) => ()
      (PITT_type(prim_ty, _), PAml(ml)) =>
        if !cond.iter().any(c => c.0 == prim_ty && eq_mllambda(c.1, ml)) {
          cond.push((prim_ty, ml))
        }
      _ => ()
    }
  }
}

///|
fn ml_of_instance(env : MEnv, u : @kernel.Instance) -> Array[ML] {
  if u.is_empty() {
    []
  } else {
    let i = push_symbol(env.env_cenv, SymbInstance(u))
    let u_code = get_instance_code(i)
    let u_code = match env.env_univ {
      UGlobal => u_code
      ULocal(instance) => {
        let has_variable = u.quals
          .iter()
          .any(q => {
            match q {
              QVar(v) => v.var_index() is Some(_)
              _ => false
            }
          }) ||
          u.univs.iter().any(l => l.var_index() is Some(_))
        if has_variable {
          // if there are variables then [instance] is guaranteed non-None
          let univ = MLprimitive(MLmagic, [MLlocal(instance.unwrap())])
          MLprimitive(MLsubst_instance_instance, [univ, u_code])
        } else {
          u_code
        }
      }
    }
    [MLprimitive(MLmagic, [u_code])]
  }
}

///|
fn ml_of_sort(env : MEnv, s : @kernel.Sort) -> ML {
  let i = push_symbol(env.env_cenv, SymbSort(s))
  let s_code = get_sort_code(i)
  let s_code = match env.env_univ {
    UGlobal | ULocal(None) => s_code
    ULocal(Some(u)) => {
      let u = MLprimitive(MLmagic, [MLlocal(u)])
      MLprimitive(MLsubst_instance_sort, [u, s_code])
    }
  }
  MLprimitive(Mk_sort, [s_code])
}

///|
fn compile_prim(
  env : MEnv,
  decl : Array[(LName, ML)],
  cond : Array[(@kernel.PrimType, ML)],
  paux : PrimAux,
) -> ML {
  fn opt_prim_aux(paux : PrimAux) -> ML {
    match paux {
      PAprim(_, _, _, op, args) => {
        let n = op.nparams()
        let args = args[n:].to_owned().map(opt_prim_aux)
        app_prim(Coq_primitive(op, false), args)
      }
      PAml(ml) => ml
    }
  }

  fn naive_prim_aux(env : MEnv, paux : PrimAux) -> ML {
    match paux {
      PAprim(prefix, kn, u, op, args) => {
        let uarg = ml_of_instance(env, u)
        let prim_const = mk_ml_app(MLglobal(Gconstant(prefix, kn)), uarg)
        let prim = MLprimitive(Coq_primitive(op, true), [prim_const])
        mk_ml_app(prim, args.map(a => naive_prim_aux(env, a)))
      }
      PAml(ml) => ml
    }
  }

  let check_of = (ty : @kernel.PrimType) => {
    match ty {
      PT_int63 => Is_int
      PT_float64 => Is_float
      PT_array => Is_parray
      PT_string => Is_string
    }
  }
  let body = if cond.is_empty() {
    opt_prim_aux(paux)
  } else {
    // conjunction of the checks (see the header)
    let mut c = app_prim(check_of(cond[0].0), [cond[0].1])
    for k in 1..<cond.length() {
      c = app_prim(MLand, [c, app_prim(check_of(cond[k].0), [cond[k].1])])
    }
    MLif(c, opt_prim_aux(paux), naive_prim_aux(env, paux))
  }
  decl.fold(init=body, (body, d) => MLlet(d.0, d.1, body))
}

///|
fn ml_of_lam(env : MEnv, l : String?, t : NLambda) -> ML raise {
  match t.node {
    Lrel(id, i) => get_rel(env, id, i)
    Lvar(id) => get_var(env, id)
    Levar(evk, args) => {
      let i = push_symbol(env.env_cenv, SymbEvar(evk))
      // arguments are *not* reversed in evar instances in native compilation
      let args = MLarray(args.map(a => ml_of_lam(env, l, a)))
      MLprimitive(Mk_evar, [get_evar_code(i), args])
    }
    Lprod(dom, codom) => {
      let dom = ml_of_lam(env, l, dom)
      let codom = ml_of_lam(env, l, codom)
      let n = get_prod_name(codom)
      let i = push_symbol(env.env_cenv, SymbName(n))
      MLprimitive(Mk_prod, [get_name_code(i), dom, codom])
    }
    Llam(ids, body) => {
      let (lnames, env) = push_rels(env, ids)
      MLlam(lnames, ml_of_lam(env, l, body))
    }
    Llet(id, def, body) => {
      let def = ml_of_lam(env, l, def)
      let (lname, env) = push_rel(env, id)
      let body = ml_of_lam(env, l, body)
      MLlet(lname, def, body)
    }
    Lapp(f, args) =>
      MLapp(ml_of_lam(env, l, f), args.map(a => ml_of_lam(env, l, a)))
    Lconst(c, u) => {
      let prefix = (env.env_const_prefix)(c)
      let args = ml_of_instance(env, u)
      let ans = mk_ml_app(MLglobal(Gconstant(prefix, c)), args)
      if (env.env_const_lazy)(c) {
        MLapp(MLglobal(Ginternal("Lazy.force")), [ans])
      } else {
        ans
      }
    }
    Lproj(p, c) => {
      let ind = p.ind
      let i = p.arg
      let prefix = (env.env_mind_prefix)(ind.mind)
      MLapp(MLglobal(Gproj(prefix, ind, i)), [ml_of_lam(env, l, c)])
    }
    Lprim(_) => {
      let (decl, cond, paux) = extract_prim(env, l, t)
      compile_prim(env, decl, cond, paux)
    }
    Lcase(annot, p, a, bs) => {
      let finite = annot.finite
      let annot : AnnotSw = {
        asw_ind: annot.ci.ind,
        asw_reloc: annot.rtbl,
        asw_prefix: (env.env_mind_prefix)(annot.ci.ind.mind),
      }
      // compilation of the predicate
      let env_p = restart_env(env)
      let pn = fresh_gpred(env.env_cenv, l)
      let mlp = ml_of_lam(env_p, l, p)
      let mlp = generalize_fv(env_p, mlp)
      let pfvn = env_p.env_named.val
      let pfvr = env_p.env_urel.val
      let pn = push_global_let(env.env_cenv, pn, mlp)
      // compilation of the case
      let env_c = restart_env(env)
      let a_uid = fresh_lname(env.env_cenv, Anonymous)
      let la_uid = MLlocal(a_uid)
      // compilation of branches
      let nbconst = bs.constant_branches.length()
      let nbtotal = nbconst + bs.nonconstant_branches.length()
      let br = Array::makei(nbtotal, i => {
        if i < nbconst {
          (ConstPattern(i), ml_of_lam(env_c, l, bs.constant_branches[i]))
        } else {
          let (params, body) = bs.nonconstant_branches[i - nbconst]
          let (lnames, env_c) = push_rels(env_c, params)
          (
            NonConstPattern(i - nbconst + 1, lnames.map(x => Some(x))),
            ml_of_lam(env_c, l, body),
          )
        }
      })
      let cn = fresh_gcase(env.env_cenv, l)
      // compilation of the accu branch
      let pred = MLapp(MLglobal(pn), fv_args(env_c, pfvn, pfvr))
      let fvn = env_c.env_named.val
      let fvr = env_c.env_urel.val
      let cn_fv = mk_ml_app(MLglobal(cn), fv_args(env_c, fvn, fvr))
      // remark: the call to fv_args does not add free variables in env_c
      let i = push_symbol(env.env_cenv, SymbMatch(annot))
      let accu = MLprimitive(Mk_sw, [
        get_match_code(i),
        MLprimitive(Cast_accu, [la_uid]),
        pred,
        cn_fv,
      ])
      let cn = push_global(
        env.env_cenv,
        cn,
        Gletcase(
          cn,
          fv_params(env_c) + [a_uid],
          annot,
          la_uid,
          accu,
          merge_branches(br),
        ),
      )
      // final result
      let arg = ml_of_lam(env, l, a)
      let force = if finite != CoFinite {
        arg
      } else {
        mk_force_cofix(env.env_cenv, annot.asw_prefix, annot.asw_ind, arg)
      }
      mk_ml_app(MLapp(MLglobal(cn), fv_args(env, fvn, fvr)), [force])
    }
    Lfix(rec_pos, inds, start, decl) => {
      let ids = decl.names
      let tt = decl.types
      let tb = decl.bodies
      // compilation of the type
      let env_t = restart_env(env)
      let ml_t = tt.map(t => ml_of_lam(env_t, l, t))
      let params_t = fv_params(env_t)
      let args_t = fv_args(env, env_t.env_named.val, env_t.env_urel.val)
      let gft = fresh_gfixtype(env.env_cenv, l)
      let gft = push_global(env.env_cenv, gft, Gtblfixtype(gft, params_t, ml_t))
      let mk_type = MLapp(MLglobal(gft), args_t)
      // compilation of norm_i
      let ndef = ids.length()
      let (lf, env_n) = push_rels(restart_env(env), ids)
      let t_norm_f = Array::make(ndef, Gnorm(l, -1))
      let tnorm = tb.mapi((i, body) => {
        t_norm_f[i] = fresh_gnorm(env.env_cenv, l)
        ml_of_lam(env_n, l, body)
      })
      let fvn = env_n.env_named.val
      let fvr = env_n.env_urel.val
      let fv_params = fv_params(env_n)
      let fv_args1 = fv_params.map(id => MLlocal(id))
      let norm_params = fv_params + lf
      let t_norm_f = tnorm.mapi((i, body) => {
        push_global_let(env.env_cenv, t_norm_f[i], mk_ml_lam(norm_params, body))
      })
      let norm = fresh_gnormtbl(env.env_cenv, l)
      let norm = push_global(
        env.env_cenv,
        norm,
        Gtblnorm(
          norm,
          fv_params,
          t_norm_f.map(g => mk_ml_app(MLglobal(g), fv_args1)),
        ),
      )
      // compilation of fix
      let fv_args = fv_args(env, fvn, fvr)
      let (lf, _) = push_rels(env, ids)
      let lf_args = lf.map(id => MLlocal(id))
      let mk_norm = MLapp(MLglobal(norm), fv_args)
      let rp_sym = push_symbol(env.env_cenv, SymbRecPos(rec_pos))
      let defs = lf.mapi((i, lname) => {
        let (paramsi, _) = decompose_ml_lam(tnorm[i])
        guard rec_pos[i] < paramsi.length() else {
          abort("Nativecode: recursive argument")
        }
        let reci = MLlocal(paramsi[rec_pos[i]])
        let pargsi = paramsi.map(id => MLlocal(id))
        let ind = inds[i]
        let prefix = (env.env_mind_prefix)(ind.mind)
        let body = MLif(
          MLisaccu(prefix, ind, reci),
          mk_ml_app(
            MLprimitive(Mk_fix(rec_pos, i), [
              MLprimitive(Get_rec_pos, [MLint(rp_sym)]),
              mk_type,
              mk_norm,
            ]),
            pargsi,
          ),
          MLapp(MLglobal(t_norm_f[i]), fv_args + lf_args + pargsi),
        )
        (lname, paramsi, body)
      })
      MLletrec(defs, lf_args[start])
    }
    Lcofix(start, decl) => {
      let ids = decl.names
      let tt = decl.types
      let tb = decl.bodies
      // compilation of the type
      let env_t = restart_env(env)
      let ml_t = tt.map(t => ml_of_lam(env_t, l, t))
      let params_t = fv_params(env_t)
      let args_t = params_t.map(id => MLlocal(id))
      let gft = fresh_gfixtype(env.env_cenv, l)
      let gft = push_global(env.env_cenv, gft, Gtblfixtype(gft, params_t, ml_t))
      let mk_type = MLapp(MLglobal(gft), args_t)
      // compilation of norm_i
      let ndef = ids.length()
      let (lf, env_n) = push_rels(env_t, ids)
      let t_params : Array[Array[LName]] = Array::make(ndef, [])
      let t_norm_f = Array::makei(ndef, _ => fresh_gnorm(env.env_cenv, l))
      let tnorm = tb.mapi((i, body) => {
        let (idsi, bodyi) = @kernel.decompose_llam(body)
        let (paramsi, envi) = push_rels(env_n, idsi)
        let bodyi = ml_of_lam(envi, l, bodyi)
        t_params[i] = paramsi
        mk_ml_lam(paramsi, bodyi)
      })
      let fvn = env_n.env_named.val
      let fvr = env_n.env_urel.val
      let fv_params = fv_params(env_n)
      let fv_args1 = fv_params.map(id => MLlocal(id))
      let norm_params = fv_params + lf
      let t_norm_f = tnorm.mapi((i, body) => {
        push_global_let(env.env_cenv, t_norm_f[i], mk_ml_lam(norm_params, body))
      })
      let norm = fresh_gnormtbl(env.env_cenv, l)
      let norm = push_global(
        env.env_cenv,
        norm,
        Gtblnorm(
          norm,
          fv_params,
          t_norm_f.map(g => mk_ml_app(MLglobal(g), fv_args1)),
        ),
      )
      // compilation of cofix
      let fv_args = fv_args(env, fvn, fvr)
      let mk_norm = MLapp(MLglobal(norm), fv_args1)
      let knot = fresh_gnormtbl(env.env_cenv, l)
      let map = (i : Int32, g : GName) => {
        // fun args -> cofix (fun () -> tb_i fv tbl args)
        let unit = fresh_lname(env.env_cenv, Anonymous)
        let args = t_params[i].map(id => MLlocal(id))
        let self_ = lf.map(id => MLlocal(id))
        let mut body = mk_ml_app(MLglobal(g), fv_args1 + self_ + args)
        for j = lf.length() - 1; j >= 0; j = j - 1 {
          body = MLlet(
            lf[j],
            MLprimitive(Array_get, [MLglobal(knot), MLint(j)]),
            body,
          )
        }
        let body = MLprimitive(MLmagic, [MLlam([unit], body)])
        mk_ml_lam(
          t_params[i],
          MLprimitive(Mk_cofix(i), [mk_type, mk_norm, body, MLarray(args)]),
        )
      }
      // tie the knot
      let knot = push_global(
        env.env_cenv,
        knot,
        Gtblcofix(knot, fv_params, t_norm_f.mapi(map)),
      )
      MLprimitive(Array_get, [MLapp(MLglobal(knot), fv_args), MLint(start)])
    }
    Lint(tag) => MLprimitive(Mk_int, [MLint(tag)])
    Lmakeblock(cn, tag, args) => {
      let prefix = (env.env_mind_prefix)(cn.mind)
      let args = args.map(a => ml_of_lam(env, l, a))
      MLconstruct(prefix, cn, tag, args)
    }
    Luint(i) => MLprimitive(Mk_uint, [MLuint(i)])
    Lfloat(f) => MLprimitive(Mk_float, [MLfloat(f)])
    Lstring(s) => MLprimitive(Mk_string, [MLstring(s)])
    Lparray(t, def) => {
      let def = ml_of_lam(env, l, def)
      MLprimitive(MLparray_of_array, [
        MLarray(t.map(a => ml_of_lam(env, l, a))),
        def,
      ])
    }
    Lval(v) => {
      let i = push_symbol(env.env_cenv, SymbValue(v))
      get_value_code(i)
    }
    Lsort(s) => ml_of_sort(env, s)
    Lind(ind, u) => {
      let prefix = (env.env_mind_prefix)(ind.mind)
      let uargs = ml_of_instance(env, u)
      mk_ml_app(MLglobal(Gind(prefix, ind)), uargs)
    }
  }
}

///|
/// Nativecode.extract_prim
fn extract_prim(
  env : MEnv,
  l : String?,
  t : NLambda,
) -> (Array[(LName, ML)], Array[(@kernel.PrimType, ML)], PrimAux) raise {
  let decl : Array[(LName, ML)] = []
  let cond : Array[(@kernel.PrimType, ML)] = []
  fn aux(top : Bool, t : NLambda) -> PrimAux raise {
    match t.node {
      // Deviation (upstream bug): a nested primitive whose result is not of
      // a primitive type (the element of an array: [get], [default]) may be
      // an accumulator; it is bound to a variable, which is then checked
      // (upstream would apply the unboxed operation to it; here it traps)
      Lprim(_, _, p, _) if !top && p.types().2 is PITT_param(_) => {
        let x = fresh_lname(env.env_cenv, Anonymous)
        decl.insert(0, (x, ml_of_lam(env, l, t)))
        PAml(MLlocal(x))
      }
      Lprim(kn, u, p, args) => {
        let prefix = (env.env_const_prefix)(kn)
        let (params, targs, _) = p.types()
        let nparams = params.length()
        let args = args.map(a => aux(false, a))
        add_check(cond, targs, args[nparams:].to_owned())
        PAprim(prefix, kn, u, p, args)
      }
      Lrel(_) | Lvar(_) | Luint(_) | Lval(_) | Lconst(_) =>
        PAml(ml_of_lam(env, l, t))
      _ => {
        let x = fresh_lname(env.env_cenv, Anonymous)
        decl.insert(0, (x, ml_of_lam(env, l, t)))
        PAml(MLlocal(x))
      }
    }
  }

  let res = aux(true, t)
  (decl, cond, res)
}

///|
/// Nativecode.mllambda_of_lambda
fn mllambda_of_lambda(
  cenv : Cenv,
  univ : UInstance,
  constpref : (@kernel.Constant) -> String,
  constlazy : (@kernel.Constant) -> Bool,
  mindpref : (@kernel.MutInd) -> String,
  auxdefs : @list.List[Global],
  l : String?,
  t : NLambda,
) -> (@list.List[Global], @list.List[(String, ML)], @list.List[(Int32, ML)], ML) raise {
  let env = empty_menv(cenv, univ, constpref, constlazy, mindpref)
  cenv.global_stack = auxdefs
  let ml = ml_of_lam(env, l, t)
  let fv_rel = env.env_urel.val
  let fv_named = env.env_named.val
  // build the free variables
  let params = fv_rel.map(p => lname_of(p.1)).to_array() +
    fv_named.map(p => lname_of(p.1)).to_array()
  if params.is_empty() {
    (cenv.global_stack, @list.List([]), @list.List([]), ml)
  } else {
    (cenv.global_stack, fv_named, fv_rel, mk_ml_lam(params, ml))
  }
}

// ---------------------------------------------------------------------------
// Code optimization

///|
fn can_subst(l : ML) -> Bool {
  l is (MLlocal(_) | MLint(_) | MLuint(_) | MLglobal(_))
}

///|
fn subst(s : @sorted_map.SortedMap[Int32, ML], l : ML) -> ML {
  if s.is_empty() {
    return l
  }
  fn aux(l : ML) -> ML {
    match l {
      MLlocal(id) =>
        match s.get(id.luid) {
          Some(v) => v
          None => l
        }
      MLglobal(_) | MLint(_) | MLuint(_) | MLfloat(_) | MLstring(_) => l
      MLprimitive(p, args) => MLprimitive(p, args.map(aux))
      MLlam(params, body) => MLlam(params, aux(body))
      MLletrec(defs, body) =>
        MLletrec(defs.map(d => (d.0, d.1, aux(d.2))), aux(body))
      MLlet(id, def, body) => MLlet(id, aux(def), aux(body))
      MLapp(f, args) => MLapp(aux(f), args.map(aux))
      MLif(t, b1, b2) => MLif(aux(t), aux(b1), aux(b2))
      MLmatch(annot, a, accu, bs) =>
        MLmatch(annot, a, aux(accu), bs.map(b => (b.0, aux(b.1))))
      MLconstruct(prefix, c, tag, args) =>
        MLconstruct(prefix, c, tag, args.map(aux))
      MLsetref(s, l1) => MLsetref(s, aux(l1))
      MLsequence(l1, l2) => MLsequence(aux(l1), aux(l2))
      MLarray(arr) => MLarray(arr.map(aux))
      MLisaccu(s, ind, l) => MLisaccu(s, ind, aux(l))
    }
  }

  aux(l)
}

///|
fn add_subst(
  id : LName,
  v : ML,
  s : @sorted_map.SortedMap[Int32, ML],
) -> @sorted_map.SortedMap[Int32, ML] {
  match v {
    MLlocal(id2) if id.luid == id2.luid => s
    _ => s.insert(id.luid, v)
  }
}

///|
fn subst_norm(
  params : Array[LName],
  args : Array[ML],
  s : @sorted_map.SortedMap[Int32, ML],
) -> @sorted_map.SortedMap[Int32, ML]? {
  if params.length() != args.length() || !args.iter().all(can_subst) {
    return None
  }
  let mut s = s
  for i in 0..<params.length() {
    s = add_subst(params[i], args[i], s)
  }
  Some(s)
}

///|
fn subst_case(
  params : Array[LName],
  args : Array[ML],
  s : @sorted_map.SortedMap[Int32, ML],
) -> (@sorted_map.SortedMap[Int32, ML], LName, ML)? {
  let len = params.length()
  if len == 0 || args.length() != len {
    return None
  }
  for i in 0..<(len - 1) {
    if !can_subst(args[i]) {
      return None
    }
  }
  let mut s = s
  for i in 0..<(len - 1) {
    s = add_subst(params[i], args[i], s)
  }
  Some((s, params[len - 1], args[len - 1]))
}

///|
priv struct GDef {
  gnorm : Map[Int32, (Array[LName], ML)]
  gcase : Map[Int32, (Array[LName], ML)]
}

///|
fn all_lam(n : Int32, bs : Array[(Array[MLPattern], ML)]) -> Bool {
  bs
  .iter()
  .all(b => {
    match b.1 {
      MLlam(params, _) => params.length() == n
      _ => false
    }
  })
}

///|
fn commutative_cut(
  annot : AnnotSw,
  a : ML,
  accu : ML,
  bs : Array[(Array[MLPattern], ML)],
  args : Array[ML],
) -> ML {
  let mkb = (b : (Array[MLPattern], ML)) => {
    match b.1 {
      MLlam(params, body) => {
        let mut body = body
        for i in 0..<params.length() {
          body = MLlet(params[i], args[i], body)
        }
        (b.0, body)
      }
      _ => abort("Nativecode.commutative_cut")
    }
  }
  MLmatch(annot, a, mk_ml_app(accu, args), bs.map(mkb))
}

///|
/// Nativecode.optimize. (The OCaml recursion is replaced by an explicit
/// recursion on the MoonBit stack, which is large enough: the depth is the
/// depth of the term.)
fn optimize(gdef : GDef, l : ML) -> ML {
  fn opt(s : @sorted_map.SortedMap[Int32, ML], l : ML) -> ML {
    match l {
      MLlocal(id) =>
        match s.get(id.luid) {
          Some(v) => v
          None => l
        }
      MLglobal(_) | MLint(_) | MLuint(_) | MLfloat(_) | MLstring(_) => l
      MLprimitive(p, args) => MLprimitive(p, args.map(a => opt(s, a)))
      MLlam(params, body) => MLlam(params, opt(s, body))
      MLletrec(decls, body) =>
        MLletrec(decls.map(d => (d.0, d.1, opt(s, d.2))), opt(s, body))
      MLlet(id, def, body) => {
        let def = opt(s, def)
        if can_subst(def) {
          opt(add_subst(id, def, s), body)
        } else {
          MLlet(id, def, opt(s, body))
        }
      }
      MLapp(f, args) => {
        let args = args.map(a => opt(s, a))
        match f {
          MLglobal(Gnorm(_, i)) =>
            match gdef.gnorm.get(i) {
              Some((params, body)) =>
                match subst_norm(params, args, s) {
                  Some(s) => opt(s, body)
                  None => MLapp(opt(s, f), args)
                }
              None => MLapp(opt(s, f), args)
            }
          MLglobal(Gcase(_, i)) =>
            match gdef.gcase.get(i) {
              Some((params, body)) =>
                match subst_case(params, args, s) {
                  Some((s, id, arg)) =>
                    if can_subst(arg) {
                      opt(add_subst(id, arg, s), body)
                    } else {
                      MLlet(id, arg, opt(s, body))
                    }
                  None => MLapp(opt(s, f), args)
                }
              None => MLapp(opt(s, f), args)
            }
          _ => {
            let f = opt(s, f)
            match f {
              MLmatch(annot, a, accu, bs) =>
                if all_lam(args.length(), bs) {
                  commutative_cut(annot, a, accu, bs, args)
                } else {
                  MLapp(f, args)
                }
              _ => MLapp(f, args)
            }
          }
        }
      }
      MLif(t, b1, b2) => {
        // This optimization is critical: it applies to all fixpoints that
        // start by matching on their recursive argument
        let t = opt(s, t)
        let b1 = opt(s, b1)
        let b2 = opt(s, b2)
        match (t, b2) {
          (MLisaccu(_, _, l1), MLmatch(annot, l2, _, bs)) if eq_mllambda(l1, l2) =>
            MLmatch(annot, l1, b1, bs)
          _ => MLif(t, b1, b2)
        }
      }
      MLmatch(annot, a, accu, bs) =>
        MLmatch(
          annot,
          opt(s, a),
          subst(s, accu),
          bs.map(b => (b.0, opt(s, b.1))),
        )
      MLconstruct(prefix, c, tag, args) =>
        MLconstruct(prefix, c, tag, args.map(a => opt(s, a)))
      MLsetref(r, l) => MLsetref(r, opt(s, l))
      MLsequence(l1, l2) => MLsequence(opt(s, l1), opt(s, l2))
      MLarray(arr) => MLarray(arr.map(a => opt(s, a)))
      MLisaccu(pf, ind, l) => MLisaccu(pf, ind, opt(s, l))
    }
  }

  opt(@sorted_map.SortedMap::empty(), l)
}

///|
/// Nativecode.optimize_stk
fn optimize_stk(stk : @list.List[Global]) -> @list.List[Global] {
  let gdef : GDef = { gnorm: {}, gcase: {}, }
  for g in stk {
    match g {
      Glet(Gnorm(_, i), body) => gdef.gnorm[i] = decompose_ml_lam(body)
      Gletcase(Gcase(_, i), params, annot, a, accu, bs) =>
        gdef.gcase[i] = (params, MLmatch(annot, a, accu, bs))
      Gletcase(_) => abort("Nativecode.optimize_stk")
      _ => ()
    }
  }
  stk.map(g => {
    match g {
      Glet(Gconstant(prefix, c), body) =>
        Glet(Gconstant(prefix, c), optimize(gdef, body))
      _ => g
    }
  })
}

// ---------------------------------------------------------------------------
// Link information (see the header)

///|
/// The link information of the session: the module (prefix) holding the
/// code of each constant and inductive, with the body it was compiled from.
priv struct LinkTable {
  consts : Map[String, (@kernel.ConstantBody, String)]
  minds : Map[String, (@kernel.MutualInductiveBody, String)]
  loaded : Map[String, Bool]
}

///|
let link_table : LinkTable = { consts: {}, minds: {}, loaded: {}, }

///|
/// Nativecode.register_native_file
pub fn register_native_file(prefix : String) -> Unit {
  link_table.loaded[prefix] = true
}

///|
pub fn is_loaded_native_file(prefix : String) -> Bool {
  link_table.loaded.contains(prefix)
}

///|
/// Forgets all the code loaded in the session.
pub fn reset_link_table() -> Unit {
  link_table.consts.clear()
  link_table.minds.clear()
  link_table.loaded.clear()
}

///|
fn const_link(env : @kernel.Env, c : @kernel.Constant) -> String? {
  match link_table.consts.get(string_of_con(c)) {
    Some((cb, prefix)) =>
      match env.lookup_constant_opt(c) {
        Some(cb2) if physical_equal(cb, cb2) &&
          cb2.const_hyps.is_empty() &&
          is_loaded_native_file(prefix) => Some(prefix)
        _ => None
      }
    None => None
  }
}

///|
fn mind_link(env : @kernel.Env, m : @kernel.MutInd) -> String? {
  match link_table.minds.get(string_of_mind(m)) {
    Some((mb, prefix)) =>
      match env.lookup_mind_opt(m) {
        Some(mb2) if physical_equal(mb, mb2) && is_loaded_native_file(prefix) =>
          Some(prefix)
        _ => None
      }
    None => None
  }
}

///|
/// Nativecode.get_const_prefix
fn get_const_prefix(env : @kernel.Env, c : @kernel.Constant) -> String {
  match const_link(env, c) {
    Some(p) => p
    None => ""
  }
}

///|
/// Nativecode.get_mind_prefix
fn get_mind_prefix(env : @kernel.Env, m : @kernel.MutInd) -> String {
  match mind_link(env, m) {
    Some(p) => p
    None => ""
  }
}

// ---------------------------------------------------------------------------
// Compilation of elements in environment

///|
fn is_lazy(env : @kernel.Env, t : @kernel.Constr) -> Bool {
  match t {
    App(_) | LetIn(_) | Case(_) | Proj(_) => true
    Array(_, t, d, _) => t.iter().any(t => is_lazy(env, t)) || is_lazy(env, d)
    Cast(c, _, _) | Prod(_, c, _) => is_lazy(env, c)
    Const(c, _) => get_const_lazy(env, c)
    Rel(_)
    | Meta(_)
    | Var(_)
    | Sort(_)
    | Ind(_)
    | Construct(_)
    | Int(_)
    | Float(_)
    | String(_)
    | Lambda(_)
    | Evar(_)
    | Fix(_)
    | CoFix(_) => false
  }
}

///|
fn is_lazy_constant(env : @kernel.Env, cb : @kernel.ConstantBody) -> Bool {
  // bound universes are turned into lambda-abstractions
  @kernel.constant_polymorphic_context(cb).is_constant() &&
  // so are context variables
  cb.const_hyps.is_empty() &&
  (match cb.const_body {
    Def(body) => is_lazy(env, body)
    Undef(_) | OpaqueDef(_) | Primitive(_) | Symbol(_) => false
  })
}

///|
fn get_const_lazy(env : @kernel.Env, c : @kernel.Constant) -> Bool {
  is_lazy_constant(env, env.lookup_constant(c))
}

///|
fn compile_with_fv(
  wrap~ : (ML) -> ML = t => t,
  cenv : Cenv,
  env : @kernel.Env,
  sigma : @kernel.GenlambdaEvars,
  univ : UInstance,
  auxdefs : @list.List[Global],
  l : String?,
  t : NLambda,
) -> (@list.List[Global], ML) raise {
  let const_prefix = c => get_const_prefix(env, c)
  let const_lazy = c => get_const_lazy(env, c)
  let mind_prefix = m => get_mind_prefix(env, m)
  let (auxdefs, fv_named, fv_rel, ml) = mllambda_of_lambda(
    cenv, univ, const_prefix, const_lazy, mind_prefix, auxdefs, l, t,
  )
  let ml = wrap(ml)
  if fv_named.is_empty() && fv_rel.is_empty() {
    (auxdefs, ml)
  } else {
    apply_fv(cenv, env, sigma, univ, fv_named, fv_rel, auxdefs, ml)
  }
}

///|
fn apply_fv(
  cenv : Cenv,
  env : @kernel.Env,
  sigma : @kernel.GenlambdaEvars,
  univ : UInstance,
  fv_named : @list.List[(String, ML)],
  fv_rel : @list.List[(Int32, ML)],
  auxdefs : @list.List[Global],
  ml : ML,
) -> (@list.List[Global], ML) raise {
  let mut auxdefs = auxdefs
  for p in fv_rel.rev() {
    auxdefs = compile_rel(cenv, env, sigma, univ, auxdefs, p.0)
  }
  for p in fv_named.rev() {
    auxdefs = compile_named(cenv, env, sigma, univ, auxdefs, p.0)
  }
  let lvl = env.nb_rel()
  let fv_rel = fv_rel.map(p => MLglobal(Grel(lvl - p.0))).to_array()
  let fv_named = fv_named.map(p => MLglobal(Gnamed(p.0))).to_array()
  let aux_name = fresh_lname(cenv, Anonymous)
  (
    auxdefs,
    MLlet(aux_name, ml, mk_ml_app(MLlocal(aux_name), fv_rel + fv_named)),
  )
}

///|
fn compile_rel(
  cenv : Cenv,
  env : @kernel.Env,
  sigma : @kernel.GenlambdaEvars,
  univ : UInstance,
  auxdefs : @list.List[Global],
  n : Int32,
) -> @list.List[Global] raise {
  let decl = env.lookup_rel(n)
  let env1 = env.env_of_rel(n)
  let k = env.nb_rel() - n
  match decl {
    LocalDef(_, t, _) => {
      let code = lambda_of_constr(env1, sigma, t)
      // Deviation (upstream bug): the definition is a toplevel global,
      // outside the abstraction over the universe instance of a polymorphic
      // constant ([univ]); its body has no bound universe
      ignore(univ)
      let (auxdefs, code) = compile_with_fv(
        cenv,
        env1,
        sigma,
        UGlobal,
        auxdefs,
        None,
        code,
      )
      auxdefs.prepend(Glet(Grel(k), code))
    }
    LocalAssum(_) => auxdefs.prepend(Glet(Grel(k), MLprimitive(Mk_rel(k), [])))
  }
}

///|
fn compile_named(
  cenv : Cenv,
  env : @kernel.Env,
  sigma : @kernel.GenlambdaEvars,
  univ : UInstance,
  auxdefs : @list.List[Global],
  id : String,
) -> @list.List[Global] raise {
  match env.lookup_named(id) {
    Some(NLocalDef(_, _, t, _)) => {
      let code = lambda_of_constr(env, sigma, t)
      // as in [compile_rel]
      ignore(univ)
      let (auxdefs, code) = compile_with_fv(
        cenv,
        env,
        sigma,
        UGlobal,
        auxdefs,
        None,
        code,
      )
      auxdefs.prepend(Glet(Gnamed(id), code))
    }
    _ => auxdefs.prepend(Glet(Gnamed(id), MLprimitive(Mk_var(id), [])))
  }
}

///|
/// Nativecode.compile_constant
pub fn compile_constant(
  cenv : Cenv,
  env : @kernel.Env,
  sigma : @kernel.GenlambdaEvars,
  con : @kernel.Constant,
  cb : @kernel.ConstantBody,
) -> @list.List[Global] raise {
  let no_univs = @kernel.constant_polymorphic_context(cb).is_constant()
  match cb.const_body {
    Def(t) => {
      let code = lambda_of_constr(env, sigma, t)
      let is_lazy = is_lazy_constant(env, cb)
      let wrap = t => if is_lazy { MLprimitive(Lazy, [t]) } else { t }
      let l = Some(con.label)
      let (auxdefs, code) = if no_univs {
        compile_with_fv(
          wrap~,
          cenv,
          env,
          sigma,
          ULocal(None),
          @list.List([]),
          l,
          code,
        )
      } else {
        let univ = fresh_univ(cenv)
        let (auxdefs, code) = compile_with_fv(
          wrap~,
          cenv,
          env,
          sigma,
          ULocal(Some(univ)),
          @list.List([]),
          l,
          code,
        )
        (auxdefs, mk_ml_lam([univ], code))
      }
      optimize_stk(auxdefs.prepend(Glet(Gconstant("", con), code)))
    }
    _ => {
      let i = push_symbol(cenv, SymbConst(con))
      let args = if no_univs {
        [get_const_code(i), ml_empty_instance]
      } else {
        [get_const_code(i)]
      }
      @list.singleton(Glet(Gconstant("", con), MLprimitive(Mk_const, args)))
    }
  }
}

///|
/// Nativecode.compile_mind
pub fn compile_mind(
  cenv : Cenv,
  mb : @kernel.MutualInductiveBody,
  mind : @kernel.MutInd,
  stack : @list.List[Global],
) -> @list.List[Global] {
  let u = @kernel.inductive_polymorphic_context(mb)
  let mut stack = stack
  for i, ob in mb.mind_packets {
    let ind : @kernel.Inductive = { mind, idx: i, }
    let tbl = @kernel.mind_reloc_tbl(ob)
    let gtype = Gtype(ind, tbl)
    let j = push_symbol(cenv, SymbInd(ind))
    let name = Gind("", ind)
    let accu = {
      let args = if u.is_constant() {
        [get_ind_code(j), ml_empty_instance]
      } else {
        [get_ind_code(j)]
      }
      Glet(name, MLprimitive(Mk_ind, args))
    }
    let projs = match ob.mind_record {
      NotRecord | FakeRecord => @list.List([])
      PrimRecord(tys~, ..) => {
        let mut acc = @list.List([])
        for proj_arg in 0..<tys.length() {
          let asw : AnnotSw = { asw_ind: ind, asw_prefix: "", asw_reloc: tbl, }
          let c_uid = fresh_lname(cenv, Anonymous)
          let cf_uid = fresh_lname(cenv, Anonymous)
          let (tag, arity) = tbl[0]
          let ci_uid = fresh_lname(cenv, Anonymous)
          let cargs = Array::makei(arity, i => {
            if i == proj_arg {
              Some(ci_uid)
            } else {
              None
            }
          })
          let i = push_symbol(cenv, SymbProj(ind, proj_arg))
          let accu = MLprimitive(Cast_accu, [MLlocal(cf_uid)])
          let accu_br = MLprimitive(Mk_proj, [get_proj_code(i), accu])
          let code = MLmatch(asw, MLlocal(cf_uid), accu_br, [
            ([NonConstPattern(tag, cargs)], MLlocal(ci_uid)),
          ])
          let force_c = if mb.mind_finite != CoFinite {
            MLlocal(c_uid)
          } else {
            mk_force_cofix(cenv, "", ind, MLlocal(c_uid))
          }
          let code = MLlet(cf_uid, force_c, code)
          let gn = Gproj("", ind, proj_arg)
          acc = acc.prepend(Glet(gn, mk_ml_lam([c_uid], code)))
        }
        acc
      }
    }
    stack = projs.concat(stack.prepend(accu).prepend(gtype))
  }
  stack
}

///|
/// Nativecode.code_location_updates: what [compile_deps] compiled, to be
/// marked as linked once the module is loaded.
pub(all) struct LinkUpdates {
  mind_updates : Map[String, (@kernel.MutualInductiveBody, String)]
  const_updates : Map[String, (@kernel.ConstantBody, String)]
}

///|
pub fn empty_updates() -> LinkUpdates {
  { mind_updates: {}, const_updates: {}, }
}

///|
fn compile_mind_deps(
  cenv : Cenv,
  env : @kernel.Env,
  prefix : String,
  stack : @list.List[Global],
  upds : LinkUpdates,
  mind : @kernel.MutInd,
) -> @list.List[Global] {
  let key = string_of_mind(mind)
  if mind_link(env, mind) is Some(_) || upds.mind_updates.contains(key) {
    stack
  } else {
    let mib = env.lookup_mind(mind)
    let stack = compile_mind(cenv, mib, mind, stack)
    upds.mind_updates[key] = (mib, prefix)
    stack
  }
}

///|
/// Nativecode.compile_deps: compiles all the necessary dependencies of [t],
/// generating code in reverse order, and records the linking updates.
pub fn compile_deps(
  cenv : Cenv,
  env : @kernel.Env,
  sigma : @kernel.GenlambdaEvars,
  prefix : String,
  stack : @list.List[Global],
  upds : LinkUpdates,
  t : @kernel.Constr,
) -> @list.List[Global] raise {
  fn aux(
    env : @kernel.Env,
    lvl : Int32,
    stack : @list.List[Global],
    t : @kernel.Constr,
  ) -> @list.List[Global] raise {
    match t {
      Ind(ind, _) => compile_mind_deps(cenv, env, prefix, stack, upds, ind.mind)
      Const(c0, _) => {
        fn compile_const_dep(
          lvl : Int32,
          stack : @list.List[Global],
          c : @kernel.Constant,
        ) -> @list.List[Global] raise {
          let cb = env.lookup_constant(c)
          let key = string_of_con(c)
          if const_link(env, c) is Some(_) || upds.const_updates.contains(key) {
            stack
          } else {
            let stack = match cb.const_body {
              Def(t) => aux(env, lvl, stack, t)
              _ => stack
            }
            let code = compile_constant(cenv, env, sigma, c, cb)
            upds.const_updates[key] = (cb, prefix)
            code.concat(stack)
          }
        }
        let (c, _) = @kernel.get_alias(env, sigma, c0)
        let stack = compile_const_dep(lvl, stack, c)
        // Deviation (upstream bug): Genlambda applies a primitive through
        // the constant as written ([lambda_of_prim] gets [kn0]), whose code
        // is also needed when it is an alias (e.g. of a module alias) of
        // the primitive
        if !physical_equal(c, c0) &&
          string_of_con(c) != string_of_con(c0) &&
          env.lookup_constant(c).const_body is Primitive(_) {
          compile_const_dep(lvl, stack, c0)
        } else {
          stack
        }
      }
      Construct(c, _) =>
        compile_mind_deps(cenv, env, prefix, stack, upds, c.ind.mind)
      Proj(p, _, c) => {
        let stack = compile_mind_deps(
          cenv,
          env,
          prefix,
          stack,
          upds,
          p.repr.ind.mind,
        )
        aux(env, lvl, stack, c)
      }
      // Deviation (upstream omission): the expanded match, as compiled by
      // Genlambda (the let-ins of the contexts of the branches and of the
      // return clause come from the declaration of the inductive type)
      Case(ci, u, pms, p, iv, c, br) => {
        let stack = compile_mind_deps(
          cenv,
          env,
          prefix,
          stack,
          upds,
          ci.ind.mind,
        )
        let ec = @kernel.expand_case(env, ci, u, pms, p, iv, c, br)
        let mut stack = aux(env, lvl, stack, ec.ret)
        stack = aux(env, lvl, stack, ec.scrutinee)
        for b in ec.branches {
          stack = aux(env, lvl, stack, b)
        }
        if iv is CaseInvert(idx) {
          for i in idx {
            stack = aux(env, lvl, stack, i)
          }
        }
        stack
      }
      // Deviation (upstream omission): an evar is compiled as its
      // instance, or its arguments, as Genlambda does
      Evar(evk, args) =>
        match (sigma.evars_val.evar_expand)(evk, args) {
          EvarDefined(t) => aux(env, lvl, stack, t)
          EvarUndefined(_, args) => {
            let mut stack = stack
            for a in args {
              stack = aux(env, lvl, stack, a)
            }
            stack
          }
        }
      Var(id) =>
        match env.lookup_named(id) {
          Some(NLocalDef(_, _, t, _)) => aux(env, lvl, stack, t)
          _ => stack
        }
      // Deviation (upstream bug): under [lvl] binders (not pushed in
      // [env]), [Rel n] is the [n - lvl]-th variable of [env]
      Rel(n) if n > lvl =>
        match env.lookup_rel_opt(n - lvl) {
          Some(LocalDef(_, t, _)) => aux(env.env_of_rel(n - lvl), 0, stack, t)
          _ => stack
        }
      // (not in upstream: deep applications by a loop)
      App(_) =>
        @kernel.fold_app_spine(
          c => c,
          fn(
            s : @list.List[Global],
            c : @kernel.Constr,
          ) -> @list.List[Global] raise {
            aux(env, lvl, s, c)
          },
          stack,
          t,
        )
      _ =>
        @kernel.fold_with_binders(
          fn(l : Int32) -> Int32 raise { l + 1 },
          fn(
            l : Int32,
            s : @list.List[Global],
            c : @kernel.Constr,
          ) -> @list.List[Global] raise {
            aux(env, l, s, c)
          },
          lvl,
          stack,
          t,
        )
    }
  }

  aux(env, 0, stack, t)
}

///|
/// Nativecode.update_locations: marks the code compiled by [compile_deps]
/// as linked (to be called once the module is loaded).
pub fn update_locations(upds : LinkUpdates) -> Unit {
  for k, v in upds.mind_updates {
    link_table.minds[k] = v
  }
  for k, v in upds.const_updates {
    // Deviation: the code of a constant of an open section depends on the
    // section variables of the environment of the query (a let-in may have
    // lost its body, e.g. after clearbody): it is not reused by later
    // queries (upstream shares this weakness through the link information
    // of the declaration)
    if v.0.const_hyps.is_empty() {
      link_table.consts[k] = v
    }
  }
}

///|
fn mk_internal_let(s : String, code : ML) -> Global {
  Glet(Ginternal(s), code)
}

///|
/// Nativecode.mk_conv_code: the globals of the module, its symbols and the
/// link updates.
pub fn mk_conv_code(
  env : @kernel.Env,
  sigma : @kernel.GenlambdaEvars,
  prefix : String,
  t1 : @kernel.Constr,
  t2 : @kernel.Constr,
) -> (Array[Global], Array[Symbol], LinkUpdates) raise {
  let cenv = make_cenv()
  let upds = empty_updates()
  let gl = compile_deps(cenv, env, sigma, prefix, @list.List([]), upds, t1)
  let gl = compile_deps(cenv, env, sigma, prefix, gl, upds, t2)
  let code1 = lambda_of_constr(env, sigma, t1)
  let code2 = lambda_of_constr(env, sigma, t2)
  let (gl, code1) = compile_with_fv(cenv, env, sigma, UGlobal, gl, None, code1)
  let (gl, code2) = compile_with_fv(cenv, env, sigma, UGlobal, gl, None, code2)
  let gl = gl
    .prepend(mk_internal_let("t1", code1))
    .prepend(mk_internal_let("t2", code2))
    .prepend(Glet(Ginternal("_"), MLsetref("rt1", MLglobal(Ginternal("t1")))))
    .prepend(Glet(Ginternal("_"), MLsetref("rt2", MLglobal(Ginternal("t2")))))
  (gl.rev().to_array(), cenv.symb_tbl, upds)
}

///|
/// Nativecode.mk_norm_code
pub fn mk_norm_code(
  env : @kernel.Env,
  sigma : @kernel.GenlambdaEvars,
  prefix : String,
  t : @kernel.Constr,
) -> (Array[Global], Array[Symbol], LinkUpdates) raise {
  let cenv = make_cenv()
  let upds = empty_updates()
  let gl = compile_deps(cenv, env, sigma, prefix, @list.List([]), upds, t)
  let code = lambda_of_constr(env, sigma, t)
  let (gl, code) = compile_with_fv(cenv, env, sigma, UGlobal, gl, None, code)
  let gl = gl
    .prepend(mk_internal_let("t1", code))
    .prepend(Glet(Ginternal("_"), MLsetref("rt1", MLglobal(Ginternal("t1")))))
  (gl.rev().to_array(), cenv.symb_tbl, upds)
}

///|
/// Nativecode.compile_constant_field (Nativelibrary)
pub fn compile_constant_field(
  cenv : Cenv,
  env : @kernel.Env,
  con : @kernel.Constant,
  acc : @list.List[Global],
  cb : @kernel.ConstantBody,
) -> @list.List[Global] raise {
  let gl = compile_constant(cenv, env, @kernel.empty_evars(env), con, cb)
  gl.concat(acc)
}

///|
/// Nativecode.compile_mind_field (Nativelibrary)
pub fn compile_mind_field(
  cenv : Cenv,
  mp : @kernel.ModPath,
  l : String,
  acc : @list.List[Global],
  mb : @kernel.MutualInductiveBody,
) -> @list.List[Global] {
  let mind = @kernel.KerPair::make2(mp, l)
  compile_mind(cenv, mb, mind, acc)
}
