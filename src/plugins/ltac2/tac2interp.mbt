// Port of plugins/ltac2/tac2interp.ml: the Ltac2 evaluator.
//
// Deviations:
// * [exception LtacError = Tac2ffi.LtacError] is tac2ffi.mbt's [LtacError];
//   [type environment = Tac2env.environment] is Tac2env's [Environment].
// * The private [closure] record (whose [clos_env] is mutable, to make
//   recursive closures imperatively) is [T2interpClosure].
// * [exception NoMatch] is the private suberror [T2interpNoMatch]; the
//   [assert false] of [match_ctor_against] / [check_atom_against], the
//   anomalies ("Unbound variable", "Ill-formed recursive function",
//   "ltac2 match not exhaustive", "Unbound reference", "Term is not a
//   syntactical value") and [Id.Map.get] on a missing key abort.
// * [Proofview.Monad.List.map] / [fold_left] on functions that may raise
//   (OCaml exceptions escaping [interp] while building the tactic) are the
//   private [t2interp_list_map] / [t2interp_list_fold_left].
// * [interp], [interp_value], [eval_global] and [eval_glb_ext] raise: the
//   [Not_found] of [Tac2env.interp_primitive] ([@library.NotFound]) and the
//   errors raised by the closures of [Tac2val.apply_val] and of the ML
//   objects escape them, as upstream.
// * [CArray.fold_left2] / [List.fold_left2] on lists of different lengths
//   raise [@clib.InvalidArgument] (impossible on well-typed code).
// * The cross-boundary tag [val_env : environment Val.typ] is the
//   registering top-level [t2interp_val_env]; [env_ref] is the string
//   "@@ltac2_env@@" ([Id.of_string_soft]).

///|
/// [empty_environment]
pub let empty_environment : Environment = {
  env_ist: @sorted_map.SortedMap::empty(),
}

///|
/// [closure]
priv struct T2interpClosure {
  /// Mutable so that we can implement recursive functions imperatively
  mut clos_env : @sorted_map.SortedMap[String, Valexpr]
  /// Bound variables
  clos_var : @list.List[@kernel.Name]
  /// Body
  clos_exp : GlbTacexpr
  /// Global constant from which the closure originates
  clos_ref : @kernel.KerName?
}

///|
/// [push_id ist id v]
pub fn push_id(ist : Environment, id : String, v : Valexpr) -> Environment {
  { env_ist: ist.env_ist.insert(id, v), }
}

///|
/// [push_name ist id v]
fn t2interp_push_name(
  ist : Environment,
  id : @kernel.Name,
  v : Valexpr,
) -> Environment {
  match id {
    Anonymous => ist
    Name(id) => push_id(ist, id, v)
  }
}

///|
/// [get_var ist id]
fn t2interp_get_var(ist : Environment, id : String) -> Valexpr {
  match ist.env_ist.get(id) {
    Some(v) => v
    None => abort("Anomaly: Unbound variable " + id)
  }
}

///|
/// [exception NoMatch]
priv suberror T2interpNoMatch

///|
/// [Proofview.Monad.List.map]
fn[A, B] t2interp_list_map(
  f : (A) -> @engine.Tactic[B] raise,
  l : @list.List[A],
) -> @engine.Tactic[@list.List[B]] raise {
  match l {
    Empty => @engine.tcl_unit(@list.List([]))
    More(a, tail=l) =>
      @engine.tcl_bind(f(a), a2 => {
        @engine.tcl_bind(t2interp_list_map(f, l), l2 => {
          @engine.tcl_unit(l2.prepend(a2))
        })
      })
  }
}

///|
/// [Proofview.Monad.List.fold_left]
fn[A, B] t2interp_list_fold_left(
  f : (B, A) -> @engine.Tactic[B] raise,
  x : B,
  l : @list.List[A],
) -> @engine.Tactic[B] raise {
  match l {
    Empty => @engine.tcl_unit(x)
    More(a, tail=l) =>
      @engine.tcl_bind(f(x, a), x2 => t2interp_list_fold_left(f, x2, l))
  }
}

///|
/// [match_ctor_against ctor v]
fn t2interp_match_ctor_against(
  ctor : CtorDataForPatterns,
  v : Valexpr,
) -> Array[Valexpr] raise T2interpNoMatch {
  match (ctor, v) {
    ({ cindx: Open(ctor), .. }, ValOpn(ctor_, vs)) =>
      if ctor == ctor_ {
        vs
      } else {
        raise T2interpNoMatch
      }
    ({ cindx: Open(_), .. }, _) =>
      abort("Tac2interp.match_ctor_against: assertion failed")
    ({ cnargs: 0, cindx: Closed(i), .. }, ValInt(i_)) =>
      if i == i_ {
        []
      } else {
        raise T2interpNoMatch
      }
    ({ cnargs: 0, cindx: Closed(_), .. }, ValBlk(_)) => raise T2interpNoMatch
    (_, ValInt(_)) => raise T2interpNoMatch
    ({ cindx: Closed(i), .. }, ValBlk(i_, vs)) =>
      if i == i_ {
        vs
      } else {
        raise T2interpNoMatch
      }
    ({ cindx: Closed(_), .. }, ValOpn(_)) =>
      abort("Tac2interp.match_ctor_against: assertion failed")
    (_, ValStr(_) | ValCls(_) | ValExt(_)) =>
      abort("Tac2interp.match_ctor_against: assertion failed")
  }
}

///|
/// [String.equal s (Bytes.unsafe_to_string s')]
fn t2interp_string_equal_bytes(s : String, b : FixedArray[Byte]) -> Bool {
  let sb = bytes_of_string(s)
  if sb.length() != b.length() {
    return false
  }
  for i in 0..<sb.length() {
    if sb[i] != b[i] {
      return false
    }
  }
  true
}

///|
/// [check_atom_against atm v]
fn t2interp_check_atom_against(
  atm : Atom,
  v : Valexpr,
) -> Unit raise T2interpNoMatch {
  match (atm, v) {
    (AtmInt(n), ValInt(n_)) => if n != n_ { raise T2interpNoMatch }
    (AtmStr(s), ValStr(s_)) =>
      if !t2interp_string_equal_bytes(s, s_) {
        raise T2interpNoMatch
      }
    (AtmInt(_) | AtmStr(_), _) =>
      abort("Tac2interp.check_atom_against: assertion failed")
  }
}

///|
/// [match_pattern_against ist pat v]
fn t2interp_match_pattern_against(
  ist : Environment,
  pat : GlbPat,
  v : Valexpr,
) -> Environment raise T2interpNoMatch {
  match pat {
    GPatVar(x) => t2interp_push_name(ist, x, v)
    GPatAtm(atm) => {
      t2interp_check_atom_against(atm, v)
      ist
    }
    GPatAs(p, x) =>
      t2interp_match_pattern_against(t2interp_push_name(ist, Name(x), v), p, v)
    GPatRef(ctor, pats) => {
      let vs = t2interp_match_ctor_against(ctor, v)
      let mut ist = ist
      let mut i = 0
      for pat in pats {
        ist = t2interp_match_pattern_against(ist, pat, vs[i])
        i = i + 1
      }
      ist
    }
    GPatOr(pats) => t2interp_match_pattern_against_or(ist, pats, v)
  }
}

///|
/// [match_pattern_against_or ist pats v]
fn t2interp_match_pattern_against_or(
  ist : Environment,
  pats : @list.List[GlbPat],
  v : Valexpr,
) -> Environment raise T2interpNoMatch {
  match pats {
    Empty => raise T2interpNoMatch
    More(pat, tail=pats) =>
      t2interp_match_pattern_against(ist, pat, v) catch {
        T2interpNoMatch => t2interp_match_pattern_against_or(ist, pats, v)
      }
  }
}

///|
/// [eval_glb_ext ist (Glb (tag, e))]
pub fn eval_glb_ext(
  ist : Environment,
  e : GlbExt,
) -> @engine.Tactic[Valexpr] raise {
  let tpe = interp_ml_object_id(e.tag_id(), e.tag_repr())
  with_frame(FrExtn(e), (tpe.ml_interp)(ist, e))
}

///|
/// [interp ist e]
pub fn interp(
  ist : Environment,
  e : GlbTacexpr,
) -> @engine.Tactic[Valexpr] raise {
  match e {
    GTacAtm(AtmInt(n)) => @engine.tcl_unit(of_int(n))
    GTacAtm(AtmStr(s)) => @engine.tcl_unit(of_string(s))
    GTacVar(id) => @engine.tcl_unit(t2interp_get_var(ist, id))
    GTacRef(kn) => @engine.tcl_unit(eval_global(kn))
    GTacFun(ids, e) => {
      let cls : T2interpClosure = {
        clos_ref: None,
        clos_env: ist.env_ist,
        clos_var: ids,
        clos_exp: e,
      }
      let f = t2interp_interp_closure(cls)
      @engine.tcl_unit(f)
    }
    GTacApp(f, args) =>
      @engine.tcl_bind(interp(ist, f), f => {
        @engine.tcl_bind(t2interp_list_map(e => interp(ist, e), args), args => {
          apply_val(f, args)
        })
      })
    GTacLet(false, el, e) => {
      let fold = (accu : Environment, p : (@kernel.Name, GlbTacexpr)) => {
        let (na, e) = p
        @engine.tcl_bind(interp(ist, e), e => {
          @engine.tcl_unit(t2interp_push_name(accu, na, e))
        })
      }
      @engine.tcl_bind(t2interp_list_fold_left(fold, ist, el), ist => {
        interp(ist, e)
      })
    }
    GTacLet(true, el, e) => {
      let ist = t2interp_push_let_rec(ist.env_ist, el)
      interp({ env_ist: ist, }, e)
    }
    GTacCst(_, n, Empty) => @engine.tcl_unit(Valexpr::make_int(n))
    GTacCst(_, n, el) =>
      @engine.tcl_bind(t2interp_list_map(e => interp(ist, e), el), el => {
        @engine.tcl_unit(Valexpr::make_block(n, el.to_array()))
      })
    GTacCse(e, _, cse0, cse1) =>
      @engine.tcl_bind(interp(ist, e), e => {
        t2interp_interp_case(ist, e, cse0, cse1)
      })
    GTacWth({ opn_match: e, opn_branch: cse, opn_default: def, }) =>
      @engine.tcl_bind(interp(ist, e), e => {
        t2interp_interp_with(ist, e, cse, def)
      })
    GTacFullMatch(e, brs) =>
      @engine.tcl_bind(interp(ist, e), e => {
        t2interp_interp_full_match(ist, e, brs)
      })
    GTacPrj(_, e, p) =>
      @engine.tcl_bind(interp(ist, e), e => t2interp_interp_proj(ist, e, p))
    GTacSet(_, e, p, r) =>
      @engine.tcl_bind(interp(ist, e), e => {
        @engine.tcl_bind(interp(ist, r), r => t2interp_interp_set(ist, e, p, r))
      })
    GTacOpn(kn, el) =>
      @engine.tcl_bind(t2interp_list_map(e => interp(ist, e), el), el => {
        @engine.tcl_unit(of_open((kn, el.to_array())))
      })
    GTacPrm(ml) => @engine.tcl_unit(interp_primitive(ml))
    GTacExt(e) => eval_glb_ext(ist, e)
  }
}

///|
/// [push_let_rec ist el]
fn t2interp_push_let_rec(
  ist : @sorted_map.SortedMap[String, Valexpr],
  el : @list.List[(@kernel.Name, GlbTacexpr)],
) -> @sorted_map.SortedMap[String, Valexpr] {
  let map = (p : (@kernel.Name, GlbTacexpr)) => {
    let (na, e) = p
    match e {
      GTacFun(ids, e) => {
        let cls : T2interpClosure = {
          clos_ref: None,
          clos_env: ist,
          clos_var: ids,
          clos_exp: e,
        }
        let f = t2interp_interp_closure(cls)
        (na, cls, f)
      }
      _ => abort("Anomaly: Ill-formed recursive function")
    }
  }
  let fixs = el.map(map)
  let fold = (
    accu : @sorted_map.SortedMap[String, Valexpr],
    fix : (@kernel.Name, T2interpClosure, Valexpr),
  ) => {
    let (na, _, cls) = fix
    match na {
      Anonymous => accu
      Name(id) => accu.insert(id, cls)
    }
  }
  let ist = fixs.fold(init=ist, fold)
  // Hack to make a cycle imperatively in the environment
  fixs.each(fix => fix.1.clos_env = ist)
  ist
}

///|
/// [interp_closure f]
fn t2interp_interp_closure(f : T2interpClosure) -> Valexpr {
  let ans = (args : @list.List[Valexpr]) => {
    let { clos_env: ist, clos_var: ids, clos_exp: e, clos_ref: kn, } = f
    let frame = match kn {
      None => FrAnon(e)
      Some(kn) => FrLtac(kn)
    }
    let mut ist : Environment = { env_ist: ist, }
    guard ids.length() == args.length() else {
      raise @clib.InvalidArgument("List.fold_left2")
    }
    for p in ids.zip(args) {
      ist = t2interp_push_name(ist, p.0, p.1)
    }
    with_frame(frame, interp(ist, e))
  }
  of_closure(abstract_(f.clos_var.length(), ans))
}

///|
/// [CArray.fold_left2 push_name ist ids args]
fn t2interp_push_names_array(
  ist : Environment,
  ids : Array[@kernel.Name],
  args : Array[Valexpr],
) -> Environment raise {
  guard ids.length() == args.length() else {
    raise @clib.InvalidArgument("Array.fold_left2")
  }
  let mut ist = ist
  for i in 0..<ids.length() {
    ist = t2interp_push_name(ist, ids[i], args[i])
  }
  ist
}

///|
/// [interp_case ist e cse0 cse1]
fn t2interp_interp_case(
  ist : Environment,
  e : Valexpr,
  cse0 : Array[GlbTacexpr],
  cse1 : Array[(Array[@kernel.Name], GlbTacexpr)],
) -> @engine.Tactic[Valexpr] raise {
  if e.is_int() {
    interp(ist, cse0[to_int(e)])
  } else {
    let (n, args) = to_block(e)
    let (ids, e) = cse1[n]
    let ist = t2interp_push_names_array(ist, ids, args)
    interp(ist, e)
  }
}

///|
/// [interp_with ist e cse def]
fn t2interp_interp_with(
  ist : Environment,
  e : Valexpr,
  cse : @sorted_map.SortedMap[
    @kernel.KerName,
    (@kernel.Name, Array[@kernel.Name], GlbTacexpr),
  ],
  def : (@kernel.Name, GlbTacexpr),
) -> @engine.Tactic[Valexpr] raise {
  let (kn, args) = to_open(e)
  let br = cse.get(kn)
  match br {
    None => {
      let (self, def) = def
      let ist = t2interp_push_name(ist, self, e)
      interp(ist, def)
    }
    Some((self, ids, p)) => {
      let ist = t2interp_push_name(ist, self, e)
      let ist = t2interp_push_names_array(ist, ids, args)
      interp(ist, p)
    }
  }
}

///|
/// [interp_full_match ist e brs]
fn t2interp_interp_full_match(
  ist : Environment,
  e : Valexpr,
  brs : @list.List[(GlbPat, GlbTacexpr)],
) -> @engine.Tactic[Valexpr] raise {
  match brs {
    Empty => abort("Anomaly: ltac2 match not exhaustive")
    More((pat, br), tail=rest) => {
      let ist = t2interp_match_pattern_against(ist, pat, e) catch {
        T2interpNoMatch => return t2interp_interp_full_match(ist, e, rest)
      }
      interp(ist, br)
    }
  }
}

///|
/// [interp_proj ist e p]
fn t2interp_interp_proj(
  _ist : Environment,
  e : Valexpr,
  p : Int32,
) -> @engine.Tactic[Valexpr] {
  @engine.tcl_unit(e.field(p))
}

///|
/// [interp_set ist e p r]
fn t2interp_interp_set(
  _ist : Environment,
  e : Valexpr,
  p : Int32,
  r : Valexpr,
) -> @engine.Tactic[Valexpr] {
  e.set_field(p, r)
  @engine.tcl_unit(Valexpr::make_int(0))
}

///|
/// [eval_global kn]
pub fn eval_global(kn : @kernel.KerName) -> Valexpr raise {
  match get_compiled_global(kn) {
    Some((_info, v)) => v
    None => {
      let data = interp_global(kn) catch {
        _ => abort("Anomaly: Unbound reference" + kn.to_string())
      }
      t2interp_eval_pure(
        @sorted_map.SortedMap::empty(),
        Some(kn),
        data.gdata_expr,
      )
    }
  }
}

///|
/// [eval_pure bnd kn e]
fn t2interp_eval_pure(
  bnd : @sorted_map.SortedMap[String, Valexpr],
  kn : @kernel.KerName?,
  e : GlbTacexpr,
) -> Valexpr raise {
  match e {
    GTacVar(id) =>
      match bnd.get(id) {
        Some(v) => v
        None => abort("Tac2interp.eval_pure: Id.Map.get: unbound " + id)
      }
    GTacAtm(AtmInt(n)) => Valexpr::make_int(n)
    GTacRef(kn) => eval_global(kn)
    GTacFun(na, e) => {
      let cls : T2interpClosure = {
        clos_ref: kn,
        clos_env: bnd,
        clos_var: na,
        clos_exp: e,
      }
      t2interp_interp_closure(cls)
    }
    GTacCst(_, n, Empty) => Valexpr::make_int(n)
    GTacCst(_, n, el) =>
      Valexpr::make_block(n, t2interp_eval_pure_args(bnd, el))
    GTacOpn(kn, el) => of_open((kn, t2interp_eval_pure_args(bnd, el)))
    GTacLet(false, vals, body) => {
      let mut accu = bnd
      for p in vals {
        let (na, e) = p
        match na {
          Anonymous => () // No need to evaluate, we know this is a value
          Name(id) => {
            let v = t2interp_eval_pure(bnd, None, e)
            accu = accu.insert(id, v)
          }
        }
      }
      t2interp_eval_pure(accu, kn, body)
    }
    GTacLet(true, el, body) => {
      let bnd = t2interp_push_let_rec(bnd, el)
      t2interp_eval_pure(bnd, kn, body)
    }
    GTacPrj(_, e, i) => {
      let v = t2interp_eval_pure(bnd, kn, e)
      v.field(i)
    }
    GTacPrm(ml) => interp_primitive(ml)
    GTacAtm(AtmStr(_))
    | GTacSet(_)
    | GTacApp(_)
    | GTacCse(_)
    | GTacExt(_)
    | GTacWth(_)
    | GTacFullMatch(_) => abort("Anomaly: Term is not a syntactical value")
  }
}

///|
/// [eval_pure_args bnd args]
fn t2interp_eval_pure_args(
  bnd : @sorted_map.SortedMap[String, Valexpr],
  args : @list.List[GlbTacexpr],
) -> Array[Valexpr] raise {
  let res = []
  for e in args {
    res.push(t2interp_eval_pure(bnd, None, e))
  }
  res
}

///|
/// [interp_value ist tac]: same as [interp] but assumes that the argument
/// is a syntactic value.
pub fn interp_value(ist : Environment, tac : GlbTacexpr) -> Valexpr raise {
  t2interp_eval_pure(ist.env_ist, None, tac)
}

// Cross-boundary hacks. -----------------------------------------------------

///|
/// [val_env : environment Val.typ = Val.create "ltac2:env"]
let t2interp_val_env : @pretyping.ValTyp[Environment] = @pretyping.Geninterp::val_create(
  "ltac2:env",
)

///|
/// [env_ref = Id.of_string_soft "@@ltac2_env@@"]
let t2interp_env_ref : String = "@@ltac2_env@@"

///|
/// [extract_env (Val.Dyn (tag, v))]
fn t2interp_extract_env(v : @pretyping.Val) -> Environment {
  match v.prj(t2interp_val_env) {
    Some(env) => env
    None => abort("Tac2interp.extract_env: assertion failed")
  }
}

///|
/// [get_env ist]
pub fn get_env(ist : @pretyping.UnboundLtacVarMap) -> Environment {
  match ist.get(t2interp_env_ref) {
    Some(v) => t2interp_extract_env(v)
    None => empty_environment
  }
}

///|
/// [set_env env ist]
pub fn set_env(
  env : Environment,
  ist : @pretyping.UnboundLtacVarMap,
) -> @pretyping.UnboundLtacVarMap {
  ist.insert(t2interp_env_ref, @pretyping.Val::make(t2interp_val_env, env))
}
