// Port of interp/notation.ml (part 2): scope classes and argument scopes,
// notation keys and symbols, printing, notations as global references,
// enabling/disabling notations, summary.
//
// Deviations: see notation.mbt.

// ---------------------------------------------------------------------------
// Mapping classes to scopes

///|
/// [scope_class]
pub type ScopeClass = @pretyping.ClTyp

///|
/// [scope_class_compare]
pub fn scope_class_compare(a : ScopeClass, b : ScopeClass) -> Int32 {
  @pretyping.cl_typ_ord(a, b)
}

///|
/// [compute_scope_class env sigma t]; [None] for OCaml's [Not_found].
fn ntn_compute_scope_class(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> ScopeClass? raise {
  match @pretyping.find_class_type(env, sigma, t) {
    Some((cl, _, _)) => Some(cl)
    None => None
  }
}

///|
/// [scope_class_map]: pairs of Top and Bottom additions (Boolean is for
/// locality)
type NtnScopeClassMap = @sorted_map.SortedMap[
  ScopeClass,
  (@list.List[(String, Bool)], @list.List[(String, Bool)]),
]

///|
let ntn_initial_scope_class_map : NtnScopeClassMap = @sorted_map.SortedMap::empty()

///|
let ntn_scope_class_map : Ref[NtnScopeClassMap] = Ref(
  ntn_initial_scope_class_map,
)

///|
/// [add_scope_where]: add new scope at top or bottom of existing stack
/// (default is reset)
#derive(Eq, Debug)
pub(all) enum AddScopeWhere {
  AddScopeTop
  AddScopeBottom
}

///|
/// [declare_scope_class local sc ?where cl]
pub fn declare_scope_class(
  local_ : Bool,
  sc : String,
  where_? : AddScopeWhere,
  cl : ScopeClass,
) -> Unit {
  let map = match where_ {
    None =>
      ntn_scope_class_map.val.insert(
        cl,
        (@list.List([(sc, local_)]), @list.List([])),
      )
    Some(where_) => {
      let (scl1, scl2) = ntn_scope_class_map.val
        .get(cl)
        .unwrap_or((@list.List([]), @list.List([])))
      let scl = match where_ {
        AddScopeTop => (scl1.prepend((sc, local_)), scl2)
        AddScopeBottom => (scl1, scl2.concat(@list.List([(sc, local_)])))
      }
      ntn_scope_class_map.val.insert(cl, scl)
    }
  }
  ntn_scope_class_map.val = map
}

///|
fn ntn_find_scope_class_blocks_opt(
  map : NtnScopeClassMap,
  cl : ScopeClass?,
) -> (@list.List[String], @list.List[String]) {
  match cl {
    None => (@list.List([]), @list.List([]))
    Some(cl) =>
      match map.get(cl) {
        Some((ltop, lbot)) => (ltop.map(p => p.0), lbot.map(p => p.0))
        None => (@list.List([]), @list.List([]))
      }
  }
}

///|
fn ntn_find_scope_class_opt(
  map : NtnScopeClassMap,
  cl : ScopeClass?,
) -> @list.List[String] {
  let (ltop, lbot) = ntn_find_scope_class_blocks_opt(map, cl)
  ltop.concat(lbot)
}

// Special scopes associated to arguments of a global reference

///|
/// [CClosure.usubs_lift] (private in src/kernel).
fn ntn_usubs_lift(e : @kernel.USubs) -> @kernel.USubs {
  { subs: @kernel.subs_lift(e.subs), univs: e.univs, }
}

///|
fn ntn_compute_telescope(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  typ : @kernel.Constr,
) -> @list.List[(@kernel.BinderAnnot, @kernel.Constr)] raise {
  let infos = @engine.create_clos_infos(env, sigma, @kernel.red_betaiotazeta)
  let tab = @kernel.create_tab()
  let mut typ = @kernel.inject(typ)
  let mut accu = @list.List([])
  while true {
    let (t, _stk) = @kernel.whd_stack(infos, tab, typ, @list.List([]))
    match t.fterm_of() {
      FProd(na, c1, c2, e) => {
        let c1 = @kernel.term_of_fconstr(c1)
        typ = @kernel.mk_clos(ntn_usubs_lift(e), c2)
        accu = accu.prepend((na, c1))
      }
      _ => break
    }
  }
  accu.rev()
}

///|
fn ntn_compute_arguments_classes(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @list.List[ScopeClass?] raise {
  let telescope = ntn_compute_telescope(env, sigma, t)
  let mut env = env
  let res = []
  for decl in telescope {
    let (na, t) = decl
    let cl = ntn_compute_scope_class(env, sigma, t)
    env = env.push_rel(LocalAssum(na, t))
    res.push(cl)
  }
  @list.List(res)
}

///|
fn ntn_compute_arguments_scope_full(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  map : NtnScopeClassMap,
  t : @kernel.Constr,
) -> (@list.List[Subscopes], @list.List[ScopeClass?]) raise {
  let cls = ntn_compute_arguments_classes(env, sigma, t)
  let scs = cls.map(cl => ntn_find_scope_class_opt(map, cl))
  let scs = scs.map(subscopes_mk_tmp)
  (scs, cls)
}

///|
/// [compute_arguments_scope env sigma t]
pub fn compute_arguments_scope(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @list.List[Subscopes] raise {
  ntn_compute_arguments_scope_full(env, sigma, ntn_scope_class_map.val, t).0
}

///|
/// [compute_type_scope env sigma t]
pub fn compute_type_scope(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  t : @kernel.Constr,
) -> @list.List[String] raise {
  ntn_find_scope_class_opt(
    ntn_scope_class_map.val,
    ntn_compute_scope_class(env, sigma, t),
  )
}

///|
/// [current_type_scope_names]: the current scopes bound to Sortclass
pub fn current_type_scope_names() -> @list.List[String] {
  ntn_find_scope_class_opt(ntn_scope_class_map.val, Some(CL_SORT))
}

///|
/// [compute_glob_type_scope t]
pub fn compute_glob_type_scope(t : @pretyping.GlobConstr) -> @list.List[String] {
  ntn_find_scope_class_opt(
    ntn_scope_class_map.val,
    @pretyping.find_class_glob_type(t),
  )
}

///|
/// [scope_class_of_class]
pub fn scope_class_of_class(x : @pretyping.ClTyp) -> ScopeClass {
  x
}

///|
/// Updating a scope list, thanks to a list of argument classes and the
/// current Bind Scope base. When some current scope have been manually
/// given, the corresponding argument class is emptied below, so this manual
/// scope will be preserved.
fn ntn_update_scope(sco : Subscopes, cl : ScopeClass?) -> Subscopes {
  let (sctop, scbot) = ntn_find_scope_class_blocks_opt(
    ntn_scope_class_map.val,
    cl,
  )
  let sco = sco.filter(p => {
    let sc = p.1
    !(sctop.any(s => s == sc) || scbot.any(s => s == sc))
  })
  subscopes_mk_tmp(sctop).concat(sco).concat(subscopes_mk_tmp(scbot))
}

///|
fn ntn_update_scopes(
  cls : @list.List[ScopeClass?],
  scl : @list.List[Subscopes],
) -> @list.List[Subscopes] {
  match (cls, scl) {
    (Empty, _) => scl
    (_, Empty) => cls.map(cl => ntn_update_scope(@list.List([]), cl))
    (More(cl, tail=cls), More(sco, tail=scl)) =>
      ntn_update_scopes(cls, scl).prepend(ntn_update_scope(sco, cl))
  }
}

///|
let ntn_arguments_scope : Ref[
  @sorted_map.SortedMap[
    @kernel.GlobRef,
    (@list.List[Subscopes], @list.List[ScopeClass?], NtnScopeClassMap),
  ],
] = Ref(@sorted_map.SortedMap::empty())

///|
/// [arguments_scope_discharge_request]
#derive(Eq)
priv enum NtnArgsScopeDischargeRequest {
  ArgsScopeAuto
  ArgsScopeManual
  ArgsScopeNoDischarge
}

///|
/// [arguments_scope_obj]
priv struct NtnArgumentsScopeObj {
  asc_discharge_request : NtnArgsScopeDischargeRequest
  asc_gref : @kernel.GlobRef
  asc_scopes : @list.List[Subscopes]
  asc_classes : @list.List[ScopeClass?]
  asc_available_scopes : NtnScopeClassMap
}

///|
/// The scope class maps of the arguments scope objects: every object
/// carries the map current when it was declared, which OCaml's [Marshal]
/// writes once for all the objects sharing it; the generic encoders would
/// copy it into each object, so it is written once per segment instead.
let ntn_scope_class_map_table : @clib.VoSharedTable[NtnScopeClassMap] = @clib.VoSharedTable(
  "interp.scope_class_map",
)

///|
impl @clib.VoCodec for NtnArgumentsScopeObj with fn vo_encode(self, w) {
  @clib.vo_encode(self.asc_discharge_request, w)
  @clib.vo_encode(self.asc_gref, w)
  @clib.vo_encode(self.asc_scopes, w)
  @clib.vo_encode(self.asc_classes, w)
  ntn_scope_class_map_table.encode(self.asc_available_scopes, w)
}

///|
impl @clib.VoCodec for NtnArgumentsScopeObj with fn vo_decode(r) {
  let asc_discharge_request = @clib.vo_decode(r)
  let asc_gref = @clib.vo_decode(r)
  let asc_scopes = @clib.vo_decode(r)
  let asc_classes = @clib.vo_decode(r)
  let asc_available_scopes = ntn_scope_class_map_table.decode(r)
  {
    asc_discharge_request,
    asc_gref,
    asc_scopes,
    asc_classes,
    asc_available_scopes,
  }
}

///|
fn ntn_load_arguments_scope(
  _i : Int32,
  asc : NtnArgumentsScopeObj,
) -> Unit raise {
  asc.asc_scopes.each(l => l.each(p => ntn_check_scope(false, p.1)))
  // force recomputation to take into account the possible extra "Bind
  // Scope" of the current environment (e.g. so that after inlining of a
  // parameter in a functor, it takes the current environment into account
  let initial_stamp = ntn_initial_scope_class_map
  ntn_arguments_scope.val = ntn_arguments_scope.val.insert(
    asc.asc_gref.canonize(),
    (asc.asc_scopes, asc.asc_classes, initial_stamp),
  )
}

///|
fn ntn_cache_arguments_scope(o : NtnArgumentsScopeObj) -> Unit raise {
  ntn_load_arguments_scope(1, o)
}

///|
/// [Coercionops.subst_cl_typ] returning [None] where OCaml raises
/// [Not_found].
fn ntn_subst_cl_typ(
  env : @kernel.Env,
  subst : @kernel.Substitution,
  ct : ScopeClass,
) -> ScopeClass? raise {
  match ct {
    CL_SORT | CL_FUN | CL_SECVAR(_) => Some(ct)
    CL_PROJ(c) => {
      let c1 = @kernel.subst_proj_repr(subst, c)
      if physical_equal(c1, c) {
        Some(ct)
      } else {
        Some(CL_PROJ(c1))
      }
    }
    CL_CONST(c) => {
      let (c1, t) = @kernel.subst_con(subst, c)
      if physical_equal(c1, c) {
        Some(ct)
      } else {
        match t {
          None => Some(CL_CONST(c1))
          Some(t) =>
            match
              @pretyping.find_class_type(
                env,
                @engine.EvarMap::empty(),
                t.univ_abstracted_value,
              ) {
              Some((cl, _, _)) => Some(cl)
              None => None
            }
        }
      }
    }
    CL_IND(i) => {
      let i1 = @kernel.subst_ind(subst, i)
      if physical_equal(i1, i) {
        Some(ct)
      } else {
        Some(CL_IND(i1))
      }
    }
  }
}

///|
/// [subst_scope_class env subst cs]
pub fn subst_scope_class(
  env : @kernel.Env,
  subst : @kernel.Substitution,
  cs : ScopeClass,
) -> ScopeClass? raise {
  ntn_subst_cl_typ(env, subst, cs)
}

///|
fn ntn_subst_arguments_scope(
  subst : @kernel.Substitution,
  asc : NtnArgumentsScopeObj,
) -> NtnArgumentsScopeObj {
  let asc_gref = @library.subst_global(subst, asc.asc_gref).0
  let subst_cl = (ocl : ScopeClass?) => {
    match ocl {
      None => ocl
      Some(cl) => {
        let env = @library.Global::env()
        let r = subst_scope_class(env, subst, cl) catch {
          e =>
            abort(
              "Anomaly: subst_arguments_scope: " +
              @lib.string_of_ppcmds(@lib.CErrors::print(e)),
            )
        }
        match r {
          Some(cl1) as ocl1 if !physical_equal(cl1, cl) => ocl1
          _ => ocl
        }
      }
    }
  }
  // List.Smart.map
  let mut changed = false
  let classes = asc.asc_classes.map(c => {
    let c1 = subst_cl(c)
    if !physical_equal(c1, c) {
      changed = true
    }
    c1
  })
  let asc_classes = if changed { classes } else { asc.asc_classes }
  { ..asc, asc_discharge_request: ArgsScopeNoDischarge, asc_gref, asc_classes, }
}

///|
fn ntn_discharge_available_scopes(map : NtnScopeClassMap) -> NtnScopeClassMap {
  // Remove local scopes
  map.fold(init=@sorted_map.SortedMap::empty(), (acc, cl, p) => {
    let (ltop, lbot) = p
    let ltop = ltop.filter(x => !x.1)
    let lbot = lbot.filter(x => !x.1)
    if ltop.is_empty() && lbot.is_empty() {
      acc
    } else {
      acc.insert(cl, (ltop, lbot))
    }
  })
}

///|
fn ntn_discharge_arguments_scope(
  asc : NtnArgumentsScopeObj,
) -> NtnArgumentsScopeObj? {
  if asc.asc_discharge_request == ArgsScopeNoDischarge ||
    (asc.asc_gref is VarRef(_) && @library.Global::is_in_section(asc.asc_gref)) {
    None
  } else {
    let n = @library.Global::section_instance(asc.asc_gref).length() catch {
      // Not a ref defined in this section
      @library.NotFound => 0
      // discharge only runs while closing a section, so "No open section."
      // cannot happen here.
      e => abort("discharge_arguments_scope: \{e}")
    }
    let asc_available_scopes = ntn_discharge_available_scopes(
      asc.asc_available_scopes,
    )
    // Hack: use list asc_classes to encode an integer to pass to rebuild
    // for Manual case since asc_classes is anyway recomputed in rebuild
    let asc_classes = @list.List::repeat(n, None)
    Some({ ..asc, asc_classes, asc_available_scopes, })
  }
}

///|
fn ntn_classify_arguments_scope(
  asc : NtnArgumentsScopeObj,
) -> @library.Substitutivity {
  if asc.asc_discharge_request == ArgsScopeNoDischarge {
    Dispose
  } else {
    Substitute
  }
}

///|
fn[A] ntn_list_firstn(n : Int32, l : @list.List[A]) -> @list.List[A] {
  if n > l.length() {
    abort("Failure: List.firstn")
  }
  l.take(n)
}

///|
fn ntn_rebuild_arguments_scope(
  asc : NtnArgumentsScopeObj,
) -> NtnArgumentsScopeObj raise {
  match asc.asc_discharge_request {
    ArgsScopeNoDischarge => abort("assert false: rebuild_arguments_scope")
    ArgsScopeAuto => {
      let env = @library.Global::env()
      let sigma = @engine.EvarMap::from_env(env)
      let typ = @kernel.type_of_global_in_context(env, asc.asc_gref).0
      let (asc_scopes, asc_classes) = ntn_compute_arguments_scope_full(
        env,
        sigma,
        asc.asc_available_scopes,
        typ,
      )
      // Note: asc_classes is fixed, but asc_scopes can be recomputed in
      // find_arguments_scope
      { ..asc, asc_scopes, asc_classes, }
    }
    ArgsScopeManual => {
      // Add to the manually given scopes the one found automatically for
      // the extra parameters of the section. Discard the classes of the
      // manually given scopes to avoid further re-computations.
      let env = @library.Global::env()
      let sigma = @engine.EvarMap::from_env(env)
      let n = asc.asc_classes.length()
      let typ = @kernel.type_of_global_in_context(env, asc.asc_gref).0
      let (scs, cls) = ntn_compute_arguments_scope_full(
        env,
        sigma,
        asc.asc_available_scopes,
        typ,
      )
      let asc_scopes = ntn_list_firstn(n, scs).concat(asc.asc_scopes)
      let asc_classes = ntn_list_firstn(n, cls)
      // Note: the extra asc_classes is fixed, but its associated
      // asc_scopes can be recomputed on the undefined part of asc_classes,
      // asc_scopes is however fixed
      { ..asc, asc_scopes, asc_classes, }
    }
  }
}

///|
let ntn_in_arguments_scope : (NtnArgumentsScopeObj) -> @clib.Dyn = @library.declare_object({
    ..@library.default_object("ARGUMENTS-SCOPE"),
    cache_function: ntn_cache_arguments_scope,
    load_function: ntn_load_arguments_scope,
    subst_function: ntn_subst_arguments_scope,
    classify_function: ntn_classify_arguments_scope,
    discharge_function: asc => ntn_discharge_arguments_scope(asc),
    rebuild_function: ntn_rebuild_arguments_scope,
  },
)

///|
fn ntn_is_local(local_ : Bool, ref_ : @kernel.GlobRef) -> Bool {
  local_ || (ref_ is VarRef(_) && @library.Global::is_in_section(ref_))
}

///|
fn ntn_declare_arguments_scope_gen(
  req : NtnArgsScopeDischargeRequest,
  r : @kernel.GlobRef,
  o : (@list.List[Subscopes], @list.List[ScopeClass?]),
) -> Unit raise {
  let (scl, cls) = o
  @library.Lib::add_leaf(
    ntn_in_arguments_scope({
      asc_discharge_request: req,
      asc_gref: r,
      asc_scopes: scl,
      asc_classes: cls,
      asc_available_scopes: ntn_scope_class_map.val,
    }),
  )
}

///|
/// [declare_arguments_scope local r scl] (true = local)
pub fn declare_arguments_scope(
  local_ : Bool,
  r : @kernel.GlobRef,
  scl : @list.List[Subscopes],
) -> Unit raise {
  let req = if ntn_is_local(local_, r) {
    ArgsScopeNoDischarge
  } else {
    ArgsScopeManual
  }
  // We empty the list of argument classes to disable further scope
  // re-computations and keep these manually given scopes.
  ntn_declare_arguments_scope_gen(req, r, (scl, @list.List([])))
}

///|
/// [find_arguments_scope env r]
pub fn find_arguments_scope(
  env : @kernel.Env,
  r : @kernel.GlobRef,
) -> @list.List[Subscopes] {
  ignore(env)
  let r = r.canonize()
  match ntn_arguments_scope.val.get(r) {
    None => @list.List([])
    Some((scl, cls, stamp)) => {
      let cur_stamp = ntn_scope_class_map.val
      if physical_equal(stamp, cur_stamp) {
        scl
      } else {
        // Recent changes in the Bind Scope base, we re-compute the scopes
        let scl1 = ntn_update_scopes(cls, scl)
        ntn_arguments_scope.val = ntn_arguments_scope.val.insert(
          r,
          (scl1, cls, cur_stamp),
        )
        scl1
      }
    }
  }
}

///|
/// [declare_ref_arguments_scope ref]
pub fn declare_ref_arguments_scope(ref_ : @kernel.GlobRef) -> Unit raise {
  let env = @library.Global::env() // FIXME?
  let sigma = @engine.EvarMap::from_env(env)
  let typ = @kernel.type_of_global_in_context(env, ref_).0
  // cls is fixed but scs is only an initial value that can be modified in
  // find_arguments_scope
  let o = ntn_compute_arguments_scope_full(
    env,
    sigma,
    ntn_scope_class_map.val,
    typ,
  )
  ntn_declare_arguments_scope_gen(ArgsScopeAuto, ref_, o)
}

// ---------------------------------------------------------------------------
// Encoding notations as string

///|
/// [symbol]
#derive(Eq, Debug)
pub(all) enum Symbol {
  /// an expression including symbols or a simply-quoted ident, e.g. "'U'"
  /// or "!"
  Terminal(String)
  /// an identifier "x"
  NonTerminal(String)
  /// an expression "x sep .. sep y", remembering x (or y) and sep
  SProdList(String, @list.List[Symbol])
  /// a sequence of blanks > 1, e.g. "   "
  Break(Int32)
}

///|
/// [symbol_eq]
pub fn symbol_eq(s1 : Symbol, s2 : Symbol) -> Bool {
  match (s1, s2) {
    (Terminal(s1), Terminal(s2)) => s1 == s2
    (NonTerminal(id1), NonTerminal(id2)) => id1 == id2
    (SProdList(id1, l1), SProdList(id2, l2)) =>
      id1 == id2 &&
      l1.length() == l2.length() &&
      l1.zip(l2).all(p => symbol_eq(p.0, p.1))
    (Break(i1), Break(i2)) => i1 == i2
    _ => false
  }
}

///|
fn ntn_string_of_symbol(s : Symbol) -> @list.List[String] {
  match s {
    NonTerminal(_) => @list.List(["_"])
    Terminal("_") => @list.List(["'_'"])
    // Symbols starting with a double quote without denoting a string are
    // single quoted
    Terminal(s) if s[0] == '"' && (s.length() == 1 || s[s.length() - 1] != '"') =>
      @list.List(["'" + s + "'"])
    Terminal(s) => @list.List([s])
    SProdList(_, l) => {
      let l = l.flat_map(ntn_string_of_symbol)
      l
      .concat(@list.List([".."]).concat(l.concat(@list.List(["_"]))))
      .prepend("_")
    }
    Break(_) => @list.List([])
  }
}

///|
/// [make_notation_key ntn_entry symbols]
pub fn make_notation_key(
  ntn_entry : NotationEntry,
  symbols : @list.List[Symbol],
) -> Notation {
  let toks = symbols.flat_map(ntn_string_of_symbol)
  let b = StringBuilder()
  toks.eachi((i, t) => {
    if i > 0 {
      b.write_string(" ")
    }
    b.write_string(t)
  })
  { ntn_entry, ntn_key: b.to_string(), }
}

///|
/// [String.index_from s i c]
fn ntn_index_from(s : String, i : Int32, c : Char) -> Int32? {
  for j in i..<s.length() {
    if s[j].to_int() == c.to_int() {
      return Some(j)
    }
  }
  None
}

///|
fn ntn_find_string_end(s : String, n : Int32) -> Int32 {
  let len = s.length()
  let next = match ntn_index_from(s, n + 1, '"') {
    Some(i) => i
    None => abort("assert false: decompose_notation_pure_key")
  }
  if next == len - 1 {
    next + 1
  } else if s[next + 1] == '"' {
    // skip doubled double quotes:
    ntn_find_string_end(s, next + 2)
  } else {
    next + 1
  }
}

///|
fn ntn_decompose_notation_pure_key(s : String) -> @list.List[Symbol] {
  let len = s.length()
  let dirs = []
  let mut n = 0
  while n < len {
    let pos = if s[n] == '"' {
      ntn_find_string_end(s, n)
    } else {
      ntn_index_from(s, n, ' ').unwrap_or(len)
    }
    let tok = match s.unsafe_substring(start=n, end=pos) {
      "_" => NonTerminal("_")
      s => Terminal(@clib.CString::drop_simple_quotes(s))
    }
    dirs.push(tok)
    n = pos + 1
  }
  @list.List(dirs)
}

///|
/// [decompose_notation_key ntn]
pub fn decompose_notation_key(
  ntn : Notation,
) -> (NotationEntry, @list.List[Symbol]) {
  (ntn.ntn_entry, ntn_decompose_notation_pure_key(ntn.ntn_key))
}

///|
/// [is_prim_token_constant_in_constr (entry, symbs)]
pub fn is_prim_token_constant_in_constr(
  p : (NotationEntry, @list.List[Symbol]),
) -> Bool {
  let (entry, symbs) = p
  let symbs = symbs.filter(s => !(s is Break(_)))
  match (entry, symbs) {
    // Is this a numeral?
    (InConstrEntry, More(Terminal("-"), tail=More(Terminal(x), tail=Empty)))
    | (InConstrEntry, More(Terminal(x), tail=Empty)) if NumUnsigned::parse_string(
        x,
      )
      is Some(_) => true
    // Is this a string constant?
    (InConstrEntry, More(Terminal(x), tail=Empty)) if x.length() > 1 &&
      x[0] == '"' &&
      x[x.length() - 1] == '"' => true
    _ => false
  }
}

///|
/// [level_of_notation ntn]; raises [@library.NotFound] if not declared.
pub fn level_of_notation(ntn : Notation) -> Level raise @library.NotFound {
  if is_prim_token_constant_in_constr(decompose_notation_key(ntn)) {
    // A primitive notation
    // TODO: string notations
    ({ notation_entry: ntn.ntn_entry, notation_level: 0, }, @list.List([]))
  } else {
    match ntn_notation_level_map.val.get(ntn) {
      Some(l) => l
      None => raise @library.NotFound
    }
  }
}

// ---------------------------------------------------------------------------
// Printing

///|
fn ntn_pr_delimiters_info(d : String?) -> @lib.Pp {
  match d {
    None => @lib.str("No delimiting key")
    Some(key) => @lib.str("Delimiting key is ") + @lib.str(key)
  }
}

///|
fn ntn_classes_of_scope(sc : String) -> @list.List[ScopeClass] {
  let map = ntn_scope_class_map.val
  map.fold(init=@list.List([]), (l, cl, p) => {
    let (scltop, sclbot) = p
    if scltop.any(x => x.0 == sc) || sclbot.any(x => x.0 == sc) {
      l.prepend(cl)
    } else {
      l
    }
  })
}

///|
/// [pr_scope_class]
pub fn pr_scope_class(cl : ScopeClass) -> @lib.Pp raise {
  @pretyping.pr_class(cl)
}

///|
fn ntn_pr_scope_classes(sc : String) -> @lib.Pp raise {
  let l = ntn_classes_of_scope(sc)
  match l {
    Empty => @lib.mt()
    More(_, tail=ll) => {
      let opt_s = if ll.is_empty() { @lib.mt() } else { @lib.str("es") }
      let mut pp = @lib.mt()
      for i, cl in l.to_array() {
        if i > 0 {
          pp = pp + @lib.spc()
        }
        pp = pp + pr_scope_class(cl)
      }
      @lib.hov(0, @lib.str("Bound to class") + opt_s + @lib.spc() + pp)
    }
  }
}

///|
fn ntn_pr_notation_status(on_parsing : Bool?, on_printing : Bool?) -> @lib.Pp {
  let disabled = (b : Bool) => {
    if b {
      @list.List([])
    } else {
      @list.List(["disabled"])
    }
  }
  let l = match (on_parsing, on_printing) {
    (Some(on), None) => disabled(on).prepend("only parsing")
    (None, Some(on)) => disabled(on).prepend("only printing")
    (Some(false), Some(false)) => @list.List(["disabled"])
    (Some(true), Some(false)) => @list.List(["disabled for printing"])
    (Some(false), Some(true)) => @list.List(["disabled for parsing"])
    (Some(true), Some(true)) => @list.List([])
    (None, None) => abort("assert false: pr_notation_status")
  }
  match l {
    Empty => @lib.mt()
    l =>
      @lib.str("(") +
      @lib.prlist_with_sep(@lib.pr_comma, s => @lib.str(s), l) +
      @lib.str(")")
  }
}

///|
fn ntn_pr_non_empty(spc : @lib.Pp, pp : @lib.Pp) -> @lib.Pp {
  if @lib.ismt(pp) {
    @lib.mt()
  } else {
    spc + pp
  }
}

///|
fn ntn_pr_notation_data(
  prglob : (@pretyping.GlobConstr) -> @lib.Pp raise,
  d : (Bool?, Bool?, NtnNotationData),
) -> @lib.Pp raise {
  let (on_parsing, on_printing, data) = d
  let (_, r) = data.not_interp
  let (_, df) = data.not_location
  @lib.hov(
    0,
    pr_notation_info(prglob, df, r) +
    ntn_pr_non_empty(
      @lib.brk(1, 2),
      ntn_pr_notation_status(on_parsing, on_printing),
    ),
  )
}

///|
fn ntn_extract_notation_data(
  data : (NtnParsingNotationData, @list.List[(Bool, NtnNotationData)]),
) -> @list.List[(Bool?, Bool?, NtnNotationData)] {
  let (main, extra) = data
  let main = match main {
    NoParsingData => @list.List([])
    ParsingAndPrintingData(on_parsing, on_printing, d) =>
      @list.List([(Some(on_parsing), Some(on_printing), d)])
    OnlyParsingData(on_parsing, d) => @list.List([(Some(on_parsing), None, d)])
  }
  let extra = extra.map(p => (None, Some(p.0), p.1))
  main.concat(extra)
}

///|
fn ntn_pr_named_scope(
  prglob : (@pretyping.GlobConstr) -> @lib.Pp raise,
  scope : String,
  sc : Scope,
) -> @lib.Pp raise {
  let head = if scope == ntn_default_scope {
    match sc.notations.length() {
      0 => @lib.str("No lonely notation")
      n => @lib.str(@clib.CString::plural(n, "Lonely notation"))
    }
  } else {
    @lib.str("Scope ") +
    @lib.str(scope) +
    @lib.fnl() +
    ntn_pr_delimiters_info(sc.delimiters)
  }
  let datas = sc.notations.fold(init=@list.List([]), (l, _, data) => {
    ntn_extract_notation_data(data).concat(l)
  })
  let mut pp = head + ntn_pr_non_empty(@lib.fnl(), ntn_pr_scope_classes(scope))
  for a in datas {
    pp = pp + @lib.fnl() + ntn_pr_notation_data(prglob, a)
  }
  pp
}

///|
/// [pr_scope prglob scope]
pub fn pr_scope(
  prglob : (@pretyping.GlobConstr) -> @lib.Pp raise,
  scope : String,
) -> @lib.Pp raise {
  ntn_pr_named_scope(prglob, scope, find_scope(scope))
}

///|
/// [pr_scopes prglob]
pub fn pr_scopes(
  prglob : (@pretyping.GlobConstr) -> @lib.Pp raise,
) -> @lib.Pp raise {
  let mut pp = @lib.mt()
  let mut first = true
  // [String.Map.bindings]: in [String.compare] order
  for b in @kernel.id_map_bindings(ntn_scope_map.val) {
    let (scope, sc) = b
    if !first {
      pp = pp + @lib.fnl() + @lib.fnl()
    }
    first = false
    pp = pp + ntn_pr_named_scope(prglob, scope, sc)
  }
  pp
}

///|
fn ntn_find_default(ntn : Notation, scopes : Scopes) -> String? {
  for item in scopes {
    match item {
      OpenScopeItem(scope) =>
        if ntn_has_active_parsing_rule_in_scope(ntn, scope) {
          return Some(scope)
        }
      LonelyNotationItem(ntn1) =>
        if notation_eq(ntn, ntn1) {
          return Some(ntn_default_scope)
        }
    }
  }
  None
}

///|
fn[A] ntn_factorize_entries(
  l : @list.List[(Notation, String, A)],
) -> @list.List[(Notation, @list.List[(String, A)])] {
  match l {
    Empty => @list.List([])
    More((ntn, sc1, c), tail=l) => {
      let (ntn, l_of_ntn, rest) = l.fold(
        init=(ntn, @list.List([(sc1, c)]), @list.List([])),
        (acc, x) => {
          let (a1, l, rest) = acc
          let (a, sc, c) = x
          if notation_eq(a, a1) {
            (a1, l.prepend((sc, c)), rest)
          } else {
            (a, @list.List([(sc, c)]), rest.prepend((a1, l)))
          }
        },
      )
      rest.prepend((ntn, l_of_ntn))
    }
  }
}

///|
/// [symbol_token]
priv enum NtnSymbolToken {
  NtnWhiteSpace(Int32)
  NtnString(String)
}

///|
fn ntn_split_push_token(
  str : String,
  beg : Int32,
  i : Int32,
  l : @list.List[NtnSymbolToken],
) -> @list.List[NtnSymbolToken] {
  if beg == i {
    l
  } else {
    l.prepend(NtnString(str.unsafe_substring(start=beg, end=i)))
  }
}

///|
fn ntn_split_push_whitespace(
  beg : Int32,
  i : Int32,
  l : @list.List[NtnSymbolToken],
) -> @list.List[NtnSymbolToken] {
  if beg == i {
    l
  } else {
    l.prepend(NtnWhiteSpace(i - beg))
  }
}

///|
fn ntn_split_loop(
  str : String,
  beg : Int32,
  i : Int32,
) -> @list.List[NtnSymbolToken] raise @lib.UserError {
  if i < str.length() {
    if str[i] == ' ' {
      ntn_split_push_token(
        str,
        beg,
        i,
        ntn_split_loop_on_whitespace(str, i + 1, i + 1),
      )
    } else if beg == i && str[i] == '"' {
      ntn_split_loop_on_string(str, i, i + 1)
    } else {
      ntn_split_loop(str, beg, i + 1)
    }
  } else {
    ntn_split_push_token(str, beg, i, @list.List([]))
  }
}

///|
fn ntn_split_loop_on_whitespace(
  str : String,
  beg : Int32,
  i : Int32,
) -> @list.List[NtnSymbolToken] raise @lib.UserError {
  if i < str.length() {
    if str[i] != ' ' {
      ntn_split_push_whitespace(beg, i, ntn_split_loop(str, i, i))
    } else {
      ntn_split_loop_on_whitespace(str, beg, i + 1)
    }
  } else {
    ntn_split_push_whitespace(beg, i, @list.List([]))
  }
}

///|
/// we accept any string, possibly with spaces, single quotes, and doubled
/// double quotes inside, but necessarily ended with a unique double quote
/// followed either by a space or the end of the notation string
fn ntn_split_loop_on_string(
  str : String,
  beg : Int32,
  i : Int32,
) -> @list.List[NtnSymbolToken] raise @lib.UserError {
  if i < str.length() {
    if str[i] == '"' {
      if i + 1 < str.length() {
        if str[i + 1] == '"' {
          // double quote in the string:
          ntn_split_loop_on_string(str, beg, i + 2)
        } else if str[i + 1] == ' ' {
          // end of the string:
          ntn_split_push_token(
            str,
            beg,
            i + 1,
            ntn_split_loop_on_whitespace(str, i + 2, i + 2),
          )
        } else {
          @lib.user_err(
            @lib.str(
              "End of quoted string not followed by a space in notation.",
            ),
          )
        }
      } else {
        ntn_split_push_token(str, beg, i + 1, @list.List([]))
      }
    } else {
      ntn_split_loop_on_string(str, beg, i + 1)
    }
  } else {
    @lib.user_err(@lib.str("Unterminated string in notation."))
  }
}

///|
fn ntn_split_notation_string(
  str : String,
) -> @list.List[NtnSymbolToken] raise @lib.UserError {
  ntn_split_loop(str, 0, 0)
}

///|
/// [Id.is_valid]
fn ntn_id_is_valid(s : String) -> Bool {
  @clib.Unicode::ident_refutation(s) is None
}

///|
fn ntn_raw_analyze_notation_tokens(
  l : @list.List[NtnSymbolToken],
) -> @list.List[Symbol] raise @lib.UserError {
  match l {
    Empty => @list.List([])
    More(NtnString(".."), tail=sl) =>
      ntn_raw_analyze_notation_tokens(sl).prepend(NonTerminal(ldots_var))
    More(NtnString("_"), tail=_) => @lib.user_err(@lib.str("_ must be quoted."))
    More(NtnString(x), tail=sl) if ntn_id_is_valid(x) =>
      ntn_raw_analyze_notation_tokens(sl).prepend(NonTerminal(x))
    More(NtnString(s), tail=sl) =>
      ntn_raw_analyze_notation_tokens(sl).prepend(
        Terminal(@clib.CString::drop_simple_quotes(s)),
      )
    More(NtnWhiteSpace(n), tail=sl) =>
      ntn_raw_analyze_notation_tokens(sl).prepend(Break(n))
  }
}

///|
fn ntn_raw_analyze_anonymous_notation_tokens(
  l : @list.List[NtnSymbolToken],
) -> @list.List[Symbol] {
  match l {
    Empty => @list.List([])
    More(NtnString(".."), tail=sl) =>
      ntn_raw_analyze_anonymous_notation_tokens(sl).prepend(
        NonTerminal(ldots_var),
      )
    More(NtnString("_"), tail=sl) =>
      ntn_raw_analyze_anonymous_notation_tokens(sl).prepend(
        NonTerminal("dummy"),
      )
    More(NtnString(s), tail=sl) =>
      ntn_raw_analyze_anonymous_notation_tokens(sl).prepend(
        Terminal(@clib.CString::drop_simple_quotes(s)),
      )
    More(NtnWhiteSpace(_), tail=sl) =>
      ntn_raw_analyze_anonymous_notation_tokens(sl)
  }
}

// Interpret notations with a recursive component

///|
/// [notation_symbols]: the output of decomposing a notation declaration.
pub(all) struct NotationSymbols {
  /// names of "toplevel" non-terminals
  mainvars : @list.List[String]
  /// types of "toplevel" non-terminals
  maintypes : @list.List[NotationRawType[String]]
  /// the decomposition of the notation into terminals and nonterminals;
  /// there, recursive patterns refer to the left-hand variable
  symbols : @list.List[Symbol]
}

///|
fn ntn_out_nt(s : Symbol) -> String {
  match s {
    NonTerminal(x) => x
    _ => abort("assert false: out_nt")
  }
}

///|
let ntn_msg_expected_form_of_recursive_notation : String = "In the notation, the special symbol \"..\" must occur in\na configuration of the form \"x symbs .. symbs y\"."

///|
fn ntn_find_pattern(
  nt : Symbol,
  xl : @list.List[Symbol],
  l : @list.List[Symbol],
  l1 : @list.List[Symbol],
) -> ((String, String, @list.List[Symbol]), @list.List[Symbol]) raise @lib.UserError {
  match (l, l1) {
    (More(Break(n) as x, tail=l), More(Break(n1), tail=l1)) if n == n1 =>
      ntn_find_pattern(nt, xl.prepend(x), l, l1)
    (More(Terminal(s) as x, tail=l), More(Terminal(s1), tail=l1)) if s == s1 =>
      ntn_find_pattern(nt, xl.prepend(x), l, l1)
    (Empty, More(NonTerminal(x1), tail=l1)) =>
      ((ntn_out_nt(nt), x1, xl.rev()), l1)
    (_, More(Break(_), tail=_)) | (More(Break(_), tail=_), _) =>
      @lib.user_err(
        @lib.str(
          "A break occurs on one side of \"..\" but not on the other side.",
        ),
      )
    (_, More(Terminal(s), tail=_)) | (More(Terminal(s), tail=_), _) =>
      @lib.user_err(
        @lib.str("The token \"") +
        @lib.str(s) +
        @lib.str("\" occurs on one side of \"..\" but not on the other side."),
      )
    (_, Empty) =>
      @lib.user_err(@lib.str(ntn_msg_expected_form_of_recursive_notation))
    (More(SProdList(_) | NonTerminal(_), tail=_), _)
    | (_, More(SProdList(_), tail=_)) =>
      abort(
        "Anomaly: Only Terminal or Break expected on left, non-SProdList on right.",
      )
  }
}

///|
fn ntn_interp_list_parser(
  hdvars : @list.List[(String, NotationRawType[String])],
  hd : @list.List[Symbol],
  l : @list.List[Symbol],
) -> (@list.List[(String, NotationRawType[String])], @list.List[Symbol]) raise @lib.UserError {
  match l {
    Empty => (hdvars.rev(), hd.rev())
    More(NonTerminal(id), tail=tl) if id == ldots_var => {
      if hd.is_empty() {
        @lib.user_err(@lib.str(ntn_msg_expected_form_of_recursive_notation))
      }
      let hd = hd.rev()
      let ((x, y, sl), tl1) = ntn_find_pattern(
        hd.head().unwrap(),
        @list.List([]),
        hd.unsafe_tail(),
        tl,
      )
      let (xyl, tl2) = ntn_interp_list_parser(
        @list.List([]),
        @list.List([]),
        tl1,
      )
      // We remember each pair of variable denoting a recursive part to
      // remove the second copy of it afterwards
      (
        xyl.prepend(
          (
            x,
            NtnRawTypeVarList(
              NtnRawTypeVar(NtnRawPair(NtnRawLeaf(x), NtnRawLeaf(y))),
            ),
          ),
        ),
        tl2.prepend(SProdList(x, sl)),
      )
    }
    More(Terminal(_) | Break(_) as s, tail=tl) =>
      if hd.is_empty() {
        let (yl, tl1) = ntn_interp_list_parser(
          @list.List([]),
          @list.List([]),
          tl,
        )
        (yl, tl1.prepend(s))
      } else {
        ntn_interp_list_parser(hdvars, hd.prepend(s), tl)
      }
    More(NonTerminal(id) as x, tail=tl) => {
      let (xyl, tl1) = ntn_interp_list_parser(
        @list.List([(id, NtnRawTypeVar(NtnRawLeaf(id)))]),
        @list.List([x]),
        tl,
      )
      (hdvars.rev_concat(xyl), hd.rev_concat(tl1))
    }
    More(SProdList(_), tail=_) =>
      abort("Anomaly: Unexpected SProdList in interp_list_parser.")
  }
}

///|
/// [decompose_raw_notation ntn]: decompose a notation of the form "a 'U' b"
/// together with the lists of pairs of recursive variables and the list of
/// all variables binding in the notation.
pub fn decompose_raw_notation(
  ntn : String,
) -> NotationSymbols raise @lib.UserError {
  let l = ntn_split_notation_string(ntn)
  let symbols = ntn_raw_analyze_notation_tokens(l)
  let (mainvartyps, symbols) = ntn_interp_list_parser(
    @list.List([]),
    @list.List([]),
    symbols,
  )
  let (mainvars, maintypes) = mainvartyps.unzip()
  { mainvars, maintypes, symbols, }
}

///|
/// [interpret_notation_string ntn]: take a notation string and turn it into
/// a notation key. eg. ["x +  y"] becomes ["_ + _"].
pub fn interpret_notation_string(ntn : String) -> String raise @lib.UserError {
  // We collect the possible interpretations of a notation string depending
  // on whether it is in "x 'U' y" or "_ U _" format
  let toks = ntn_split_notation_string(ntn)
  let toks = if toks.any(t => t is NtnString("_")) ||
    toks.all(t => t is NtnString(id) && ntn_id_is_valid(id)) {
    // Only "_ U _" format
    ntn_raw_analyze_anonymous_notation_tokens(toks)
  } else {
    // Includes the case of only a subset of tokens or an "x 'U' y"-style
    // format
    ntn_raw_analyze_notation_tokens(toks)
  }
  let (_, toks) = ntn_interp_list_parser(@list.List([]), @list.List([]), toks)
  let ntn1 = make_notation_key(InConstrEntry, toks)
  ntn1.ntn_key
}

///|
fn ntn_is_approximation_aux(
  toks1 : @list.List[Symbol],
  toks2 : @list.List[Symbol],
) -> Bool {
  match (toks1, toks2) {
    (More(Terminal(s1), tail=toks1), More(Terminal(s2), tail=toks2)) =>
      s1 == s2 && ntn_is_approximation_aux(toks1, toks2)
    (More(NonTerminal(_), tail=toks1), More(NonTerminal(_), tail=toks2)) =>
      ntn_is_approximation_aux(toks1, toks2)
    (More(SProdList(_, l1), tail=toks1), More(SProdList(_, l2), tail=toks2)) =>
      ntn_is_approximation_aux(l1, l2) && ntn_is_approximation_aux(toks1, toks2)
    (More(NonTerminal(_), tail=toks1), More(SProdList(_, l2), tail=toks2)) =>
      ntn_is_approximation_aux1(toks1, l2, l2, toks2) ||
      ntn_is_approximation_aux(toks1, toks2)
    (Empty, Empty) => true
    (More(Break(_), tail=_), _) | (_, More(Break(_), tail=_)) =>
      abort("assert false: is_approximation")
    (More(Terminal(_) | NonTerminal(_) | SProdList(_), tail=_), _) => false
    (Empty, _) => false
  }
}

///|
fn ntn_is_approximation_aux1(
  toks1 : @list.List[Symbol],
  l2 : @list.List[Symbol],
  l2full : @list.List[Symbol],
  toks2 : @list.List[Symbol],
) -> Bool {
  match (toks1, l2) {
    (More(Terminal(s1), tail=toks1), More(Terminal(s2), tail=l2)) if s1 == s2 =>
      ntn_is_approximation_aux1(toks1, l2, l2full, toks2)
    (More(NonTerminal(_), tail=toks1), Empty) =>
      ntn_is_approximation_aux1(toks1, l2full, l2full, toks2) ||
      ntn_is_approximation_aux(toks1, toks2)
    _ => false
  }
}

///|
/// [is_approximation ntn ntn']: tell if a non-recursive notation is an
/// instance of a recursive one
fn ntn_is_approximation(
  ntn : String,
  ntn1 : String,
) -> Bool raise @lib.UserError {
  let (_, toks) = ntn_interp_list_parser(
    @list.List([]),
    @list.List([]),
    ntn_raw_analyze_anonymous_notation_tokens(ntn_split_notation_string(ntn)),
  )
  let (_, toks1) = ntn_interp_list_parser(
    @list.List([]),
    @list.List([]),
    ntn_raw_analyze_anonymous_notation_tokens(ntn_split_notation_string(ntn1)),
  )
  ntn_is_approximation_aux(toks, toks1)
}

///|
fn ntn_match_notation_key(
  strict : Bool,
  ntn : String,
  ntn1 : String,
) -> Bool raise @lib.UserError {
  if ntn.contains(" ") {
    if @clib.CString::string_contains(where_=ntn1, what="..") {
      ntn_is_approximation(ntn, ntn1)
    } else {
      ntn == ntn1
    }
  } else {
    let toks = ntn_decompose_notation_pure_key(ntn1)
    let trms = toks.filter_map(t => {
      match t {
        Terminal(s) => Some(s)
        _ => None
      }
    })
    if strict {
      trms.length() == 1 && trms.head() == Some(ntn)
    } else {
      trms.any(s => s == ntn)
    }
  }
}

///|
/// OCaml's [String.compare] (see [@clib.CString::compare]).
fn ntn_string_compare(s1 : String, s2 : String) -> Int32 {
  @clib.CString::compare(s1, s2)
}

///|
/// A browsed notation: the notation, its scope and its data.
type NtnBrowsed = (Notation, String, (Bool?, Bool?, NtnNotationData))

///|
fn ntn_browse_notation(
  strict : Bool,
  ntn : String,
  map : @sorted_map.SortedMap[String, Scope],
) -> @list.List[NtnBrowsed] raise @lib.UserError {
  let ntn = interpret_notation_string(ntn)
  let find = (ntn1 : Notation) => {
    ntn_match_notation_key(strict, ntn, ntn1.ntn_key)
  }
  // [String.Map.fold]: in [String.compare] order
  let l = @kernel.id_map_bindings(map).fold(init=@list.List([]), (l, b) => {
    let (scope_name, sc) = b
    sc.notations.fold(init=l, (l, ntn, data) => {
      if find(ntn) {
        ntn_extract_notation_data(data).map(d => (ntn, scope_name, d)).concat(l)
      } else {
        l
      }
    })
  })
  // [List.sort] is a stable merge sort
  let a = l.to_array()
  for i in 1..<a.length() {
    let x = a[i]
    let mut j = i
    while j > 0 && ntn_string_compare(a[j - 1].0.ntn_key, x.0.ntn_key) > 0 {
      a[j] = a[j - 1]
      j = j - 1
    }
    a[j] = x
  }
  @list.List(a)
}

///|
type NtnRefOfNotation = (
  Bool?,
  Bool?,
  Notation,
  String,
  String,
  Interpretation,
  @kernel.GlobRef,
)

///|
fn ntn_global_reference_of_notation(
  head : Bool,
  test_ : (@kernel.GlobRef) -> Bool,
  b : NtnBrowsed,
) -> NtnRefOfNotation? {
  let (ntn, sc, (on_parsing, on_printing, data)) = b
  let interp = data.not_interp
  let (_, df) = data.not_location
  match interp.1 {
    NRef(ref_, _) if test_(ref_) =>
      Some((on_parsing, on_printing, ntn, df, sc, interp, ref_))
    NApp(NRef(ref_, _), l) if head ||
      (l.all(ntn_is_nvar_or_nhole) && test_(ref_)) =>
      Some((on_parsing, on_printing, ntn, df, sc, interp, ref_))
    _ => None
  }
}

///|
/// [notation_as_reference_error]
pub(all) enum NotationAsReferenceErrorKind {
  AmbiguousNotationAsReference(String)
  NotationNotReference(
    @kernel.Env,
    @engine.EvarMap,
    String,
    @list.List[(String, NotationConstr)],
  )
}

///|
/// [exception NotationAsReferenceError of notation_as_reference_error]
pub(all) suberror NotationAsReferenceError {
  NotationAsReferenceError(NotationAsReferenceErrorKind)
}

///|
fn[A] ntn_error_ambiguous_notation(loc : @lib.Loc?, ntn : String) -> A raise {
  @lib.Loc::raise_with_loc(
    NotationAsReferenceError(AmbiguousNotationAsReference(ntn)),
    loc?,
  )
}

///|
fn[A] ntn_error_notation_not_reference(
  loc : @lib.Loc?,
  ntn : String,
  ntns : @list.List[NtnBrowsed],
) -> A raise {
  let ntns = ntns.map(b => {
    let (_, _, (_, _, data)) = b
    (data.not_location.1, data.not_interp.1)
  })
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  @lib.Loc::raise_with_loc(
    NotationAsReferenceError(NotationNotReference(env, sigma, ntn, ntns)),
    loc?,
  )
}

///|
/// [interp_notation_as_global_reference_expanded ?loc ~head test_ ntn sc]
pub fn interp_notation_as_global_reference_expanded(
  loc? : @lib.Loc,
  head~ : Bool,
  test_ : (@kernel.GlobRef) -> Bool,
  ntn : String,
  sc : String?,
) -> (
  Notation,
  String,
  NotationWithOptionalScope,
  Interpretation,
  @kernel.GlobRef,
) raise {
  let scopes = match sc {
    Some(sc) => {
      let scope = find_delimiters_scope(sc)
      @sorted_map.SortedMap::singleton(scope, find_scope(scope))
    }
    None => ntn_scope_map.val
  }
  let ntns = ntn_browse_notation(true, ntn, scopes)
  let refs = ntns.map(b => ntn_global_reference_of_notation(head, test_, b))
  let make_scope = (sc : String) => {
    if sc == ntn_default_scope {
      LastLonelyNotation
    } else {
      NotationInScope(sc)
    }
  }
  match refs.filter_map(x => x) {
    More((Some(true), _, ntn1, df, sc, interp, ref_), tail=Empty) =>
      // why not if the only one?
      (ntn1, df, make_scope(sc), interp, ref_)
    Empty => ntn_error_notation_not_reference(loc, ntn, ntns)
    refs => {
      let f = (r : NtnRefOfNotation) => {
        let (on_parsing, _, ntn1, _, sc, _, _) = r
        let def = ntn_find_default(ntn1, ntn_scope_stack.val)
        match def {
          None => false
          Some(sc1) => on_parsing == Some(true) && sc == sc1
        }
      }
      match refs.filter(f) {
        More((_, _, ntn1, df, sc, interp, ref_), tail=Empty) =>
          (ntn1, df, make_scope(sc), interp, ref_)
        Empty => ntn_error_notation_not_reference(loc, ntn, ntns)
        _ => ntn_error_ambiguous_notation(loc, ntn)
      }
    }
  }
}

///|
/// [interp_notation_as_global_reference ?loc ~head test_ ntn sc]: if head is
/// true, also allows applied global references. Raises
/// [NotationAsReferenceError] if not resolvable as a global reference.
pub fn interp_notation_as_global_reference(
  loc? : @lib.Loc,
  head~ : Bool,
  test_ : (@kernel.GlobRef) -> Bool,
  ntn : String,
  sc : String?,
) -> @kernel.GlobRef raise {
  let (_, _, _, _, ref_) = interp_notation_as_global_reference_expanded(
    loc?,
    head~,
    test_,
    ntn,
    sc,
  )
  ref_
}

///|
fn ntn_pr_delimiter_depth(d : DelimiterDepth) -> @lib.Pp {
  match d {
    DelimOnlyTmpScope => @lib.str("%_")
    DelimUnboundedScope => @lib.str("%")
  }
}

///|
fn ntn_pr_scope_delimiter(p : ScopeDelimiter) -> @lib.Pp {
  ntn_pr_delimiter_depth(p.0) + @lib.str(p.1)
}

///|
fn ntn_pr_id_infos(p : (String, NotationVarType)) -> @lib.Pp? {
  let (id, var_type) = p
  match var_type {
    NtnTypeVarList(_) | NtnTypeVarTuple(_) => None // TODO
    NtnTypeVar(((_, scopes), _), _) =>
      // XXX level? kind?
      match scopes {
        Empty => None
        _ => {
          // IDK how to insert delimiters in the constr for printing so
          // instead use "in constr" modifier even though it's ignored
          // (#20297). Also not sure if we can ever see multiple scopes but
          // if we do we produce invalid syntax. This is why we print
          // comment syntax "(* x in scope foo *)" instead of "(x in scope
          // foo)".
          let pp = @lib.str(id) +
            @lib.str(" in ") +
            @lib.str(@clib.CString::lplural(scopes.to_array(), "scope")) +
            @lib.spc() +
            @lib.prlist(ntn_pr_scope_delimiter, scopes)
          Some(pp)
        }
      }
  }
}

///|
let ntn_notation_gram_locs : Ref[
  @sorted_map.SortedMap[Notation, @list.List[@lib.Loc]],
] = @library.Summary::ref_(
  stage=Synterp,
  name="ntn-gram-locs",
  @sorted_map.SortedMap::empty(),
)

///|
/// [declare_ntn_gram_loc ntn loc]
pub fn declare_ntn_gram_loc(ntn : Notation, loc : @lib.Loc?) -> Unit {
  match loc {
    None => ()
    Some(loc) =>
      ntn_notation_gram_locs.val = ntn_notation_gram_locs.val.update(ntn, old => {
        let old = old.unwrap_or(@list.List([]))
        Some(old.prepend(loc))
      })
  }
}

///|
/// [get_ntn_gram_locs ntn decl_loc]; raises [@library.NotFound] if no
/// grammar location was recorded for [ntn] (as OCaml).
fn ntn_get_ntn_gram_locs(
  ntn : Notation,
  decl_loc : @lib.Loc?,
) -> @list.List[@lib.Loc] raise @library.NotFound {
  let list = match ntn_notation_gram_locs.val.get(ntn) {
    Some(l) => l
    None => raise @library.NotFound
  }
  match decl_loc {
    None => list
    // Filter out the implicit [Reserve Notation] that every [Notation]
    // performs.
    Some(decl_loc) => list.filter(x => x != decl_loc)
  }
}

///|
fn ntn_pr_ids_infos(ids : @list.List[(String, NotationVarType)]) -> @lib.Pp {
  let pp = ids.filter_map(ntn_pr_id_infos)
  match pp {
    Empty => @lib.mt()
    _ =>
      @lib.spc() +
      @lib.surround(
        @lib.str("*") +
        @lib.spc() +
        @lib.prlist_with_sep(@lib.pr_comma, x => x, pp) +
        @lib.spc() +
        @lib.str("*"),
      )
  }
}

///|
/// [locate_notation prglob ntn scope]
pub fn locate_notation(
  prglob : (@pretyping.GlobConstr) -> @lib.Pp raise,
  ntn : String,
  scope : String?,
) -> @lib.Pp raise {
  let ntns = ntn_factorize_entries(
    ntn_browse_notation(false, ntn, ntn_scope_map.val),
  )
  let scopes = match scope {
    Some(sc) => push_scope(sc, ntn_scope_stack.val)
    None => ntn_scope_stack.val
  }
  match ntns {
    Empty => @lib.str("Unknown notation")
    _ => {
      let blocks = []
      for e in ntns {
        let (ntn, l) = e
        let scope = ntn_find_default(ntn, scopes)
        let items = []
        for x in l {
          let (sc, (on_parsing, on_printing, data)) = x
          let (ids, r) = data.not_interp
          let ((libpath, secpath, loc), df) = data.not_location
          let full_path = @kernel.DirPath::make(libpath.ids + secpath.ids)
          let reserved = ntn_get_ntn_gram_locs(ntn, loc)
            .to_array()
            .rev_fold(init=@lib.mt(), (x, rloc) => {
              x +
              @lib.spc() +
              @lib.surround(@lib.str("reserved in ") + rloc.pr_use_dp())
            })
          items.push(
            @lib.hov(
              2,
              @lib.str("Notation") +
              @lib.spc() +
              pr_notation_info(prglob, df, r) +
              ntn_pr_ids_infos(ids) +
              (if sc == ntn_default_scope {
                @lib.mt()
              } else {
                @lib.spc() + @lib.str(": ") + @lib.str(sc)
              }) +
              (if Some(sc) == scope {
                @lib.spc() + @lib.str("(default interpretation)")
              } else {
                @lib.mt()
              }) +
              ntn_pr_non_empty(
                @lib.spc(),
                ntn_pr_notation_status(on_parsing, on_printing),
              ) +
              @lib.spc() +
              @lib.surround(
                @lib.str("defined in ") +
                (match loc {
                  Some(loc) => loc.pr_use_dp()
                  None => full_path.print()
                }),
              ) +
              reserved,
            ),
          )
        }
        blocks.push(@lib.prlist_with_sep(@lib.fnl, x => x, @list.List(items)))
      }
      @lib.prlist_with_sep(@lib.fnl, x => x, @list.List(blocks))
    }
  }
}

///|
fn ntn_collect_notation_in_scope(
  scope : String,
  sc : Scope,
  known : @list.List[Notation],
) -> (@list.List[(Bool?, Bool?, NtnNotationData)], @list.List[Notation]) {
  if scope == ntn_default_scope {
    abort("assert false: collect_notation_in_scope")
  }
  sc.notations.fold(init=(@list.List([]), known), (acc, ntn, d) => {
    let (l, known) = acc
    if known.any(n => notation_eq(ntn, n)) {
      acc
    } else {
      (ntn_extract_notation_data(d).concat(l), known.prepend(ntn))
    }
  })
}

///|
fn ntn_collect_notations(
  stack : Scopes,
) -> @list.List[(String, @list.List[(Bool?, Bool?, NtnNotationData)])] raise {
  let mut all : @list.List[
    (String, @list.List[(Bool?, Bool?, NtnNotationData)]),
  ] = @list.List([])
  let mut knownntn : @list.List[Notation] = @list.List([])
  for item in stack {
    match item {
      OpenScopeItem(scope) =>
        if !all.any(p => p.0 == scope) {
          let (l, k) = ntn_collect_notation_in_scope(
            scope,
            find_scope(scope),
            knownntn,
          )
          all = all.prepend((scope, l))
          knownntn = k
        }
      LonelyNotationItem(ntn) =>
        if !knownntn.any(n => notation_eq(ntn, n)) {
          // e.g. if only printing: [Not_found]
          match find_scope(ntn_default_scope).notations.get(ntn) {
            None => ()
            Some(d) => {
              let datas = ntn_extract_notation_data(d)
              all = match all {
                More((s, lonelyntn), tail=rest) if s == ntn_default_scope =>
                  rest.prepend((s, datas.concat(lonelyntn)))
                _ => all.prepend((ntn_default_scope, datas))
              }
              knownntn = knownntn.prepend(ntn)
            }
          }
        }
    }
  }
  all
}

///|
fn ntn_pr_visible_in_scope(
  prglob : (@pretyping.GlobConstr) -> @lib.Pp raise,
  p : (String, @list.List[(Bool?, Bool?, NtnNotationData)]),
) -> @lib.Pp raise {
  let (scope, ntns) = p
  let mut strm = @lib.mt()
  for d in ntns.rev() {
    strm = ntn_pr_notation_data(prglob, d) + @lib.fnl() + strm
  }
  (if scope == ntn_default_scope {
    @lib.str(@clib.CString::plural(ntns.length(), "Lonely notation"))
  } else {
    @lib.str("Visible in scope ") + @lib.str(scope)
  }) +
  @lib.fnl() +
  strm
}

///|
fn ntn_pr_scope_stack(
  prglob : (@pretyping.GlobConstr) -> @lib.Pp raise,
  stack : Scopes,
) -> @lib.Pp raise {
  let l = ntn_collect_notations(stack)
  let mut pp = @lib.mt()
  for i, x in l.to_array() {
    if i > 0 {
      pp = pp + @lib.fnl()
    }
    pp = pp + ntn_pr_visible_in_scope(prglob, x)
  }
  pp
}

///|
/// [pr_visibility prglob scope]
pub fn pr_visibility(
  prglob : (@pretyping.GlobConstr) -> @lib.Pp raise,
  scope : String?,
) -> @lib.Pp raise {
  match scope {
    Some(scope) =>
      ntn_pr_scope_stack(prglob, push_scope(scope, ntn_scope_stack.val))
    None => ntn_pr_scope_stack(prglob, ntn_scope_stack.val)
  }
}

// ---------------------------------------------------------------------------
// Enabling/disabling notations

///|
/// The notations found while toggling: either a notation (its location and
/// specific notation) or an abbreviation (its path), with its
/// interpretation.
type NtnFound = @list.List[
  (
    @clib.Union[(NotationLocation, SpecificNotation), @library.FullPath],
    Interpretation,
  ),
]

///|
fn ntn_toggle_main_notation(
  on : Bool,
  use_ : NotationUse,
  found : Ref[NtnFound],
  test_ : (Interpretation) -> Bool raise,
  ntn_data : SpecificNotation,
  main : NtnParsingNotationData,
) -> NtnParsingNotationData raise {
  let found_ = (d : NtnNotationData) => {
    found.val = found.val.prepend(
      (Inl((d.not_location, ntn_data)), d.not_interp),
    )
  }
  match (main, use_) {
    (OnlyParsingData(_, d), OnlyPrinting) if test_(d.not_interp) =>
      @lib.user_err(
        @lib.strbrk("Unexpected only printing for an only parsing notation."),
      )
    (OnlyParsingData(is_on, d) as x, OnlyParsing | ParsingAndPrinting) if test_(
        d.not_interp,
      ) =>
      if is_on != on {
        found_(d)
        OnlyParsingData(on, d)
      } else {
        x
      }
    (ParsingAndPrintingData(is_parsing_on, is_printing_on, d) as x, _) if test_(
        d.not_interp,
      ) => {
      let parsing_changed = match use_ {
        OnlyPrinting => false
        OnlyParsing | ParsingAndPrinting => is_parsing_on != on
      }
      let printing_changed = match use_ {
        OnlyParsing => false
        OnlyPrinting | ParsingAndPrinting => is_printing_on != on
      }
      if parsing_changed || printing_changed {
        found_(d)
        ParsingAndPrintingData(
          is_parsing_on != parsing_changed,
          is_printing_on != printing_changed,
          d,
        )
      } else {
        x
      }
    }
    _ => main
  }
}

///|
fn ntn_toggle_extra_only_printing_notation(
  on : Bool,
  use_ : NotationUse,
  found : Ref[NtnFound],
  test_ : (Interpretation) -> Bool raise,
  ntn_data : SpecificNotation,
  x : (Bool, NtnNotationData),
) -> (Bool, NtnNotationData) raise {
  let (is_on, d) = x
  match use_ {
    OnlyParsing =>
      @lib.user_err(
        @lib.strbrk("Unexpected only parsing for an only printing notation."),
      )
    OnlyPrinting | ParsingAndPrinting =>
      if test_(d.not_interp) {
        if is_on != on {
          found.val = found.val.prepend(
            (Inl((d.not_location, ntn_data)), d.not_interp),
          )
          (on, d)
        } else {
          x
        }
      } else {
        x
      }
  }
}

///|
fn ntn_toggle_notation_data(
  on : Bool,
  use_ : NotationUse,
  found : Ref[NtnFound],
  test_ : (Interpretation) -> Bool raise,
  ntn_data : SpecificNotation,
  data : (NtnParsingNotationData, @list.List[(Bool, NtnNotationData)]),
) -> (NtnParsingNotationData, @list.List[(Bool, NtnNotationData)]) raise {
  let (main, extra) = data
  let main1 = ntn_toggle_main_notation(on, use_, found, test_, ntn_data, main)
  // List.Smart.map
  let mut changed = false
  let extra1 = extra.map(x => {
    let y = ntn_toggle_extra_only_printing_notation(
      on, use_, found, test_, ntn_data, x,
    )
    if !physical_equal(x, y) {
      changed = true
    }
    y
  })
  let extra1 = if changed { extra1 } else { extra }
  if physical_equal(main1, main) && physical_equal(extra1, extra) {
    data
  } else {
    (main1, extra1)
  }
}

///|
/// ['a notation_query_pattern_gen]
pub(all) struct NotationQueryPatternGen[A] {
  notation_entry_pattern : @list.List[NotationEntry]
  interp_rule_key_pattern : @clib.Union[String, A]?
  use_pattern : NotationUse
  scope_pattern : NotationWithOptionalScope?
  interpretation_pattern : Interpretation?
}

///|
/// [notation_query_pattern]
pub type NotationQueryPattern = NotationQueryPatternGen[@library.Qualid]

///|
fn ntn_match_notation_interpretation(
  notation_interpretation : Interpretation?,
  pat : Interpretation,
) -> Bool raise {
  match notation_interpretation {
    None => true
    Some(pat1) => finer_interpretation_than(pat, pat1)
  }
}

///|
fn ntn_match_notation_entry(
  notation_entry_pattern : @list.List[NotationEntry],
  notation_entry : NotationEntry,
) -> Bool {
  notation_entry_pattern.is_empty() ||
  notation_entry_pattern.any(e => notation_entry_eq(notation_entry, e))
}

///|
fn ntn_match_notation_rule(
  interp_rule_key_pattern : @clib.Union[String, @library.Qualid]?,
  notation_key : String,
) -> Bool raise {
  match interp_rule_key_pattern {
    None => true
    Some(Inl(ntn)) => ntn_match_notation_key(false, ntn, notation_key)
    Some(Inr(_)) => false
  }
}

///|
fn ntn_toggle_notations_by_interpretation(
  on : Bool,
  found : Ref[NtnFound],
  ntn_pattern : NotationQueryPattern,
  ntn_data : SpecificNotation,
  data : (NtnParsingNotationData, @list.List[(Bool, NtnNotationData)]),
) -> (NtnParsingNotationData, @list.List[(Bool, NtnNotationData)]) raise {
  let use_ = ntn_pattern.use_pattern
  let test_ = (pat : Interpretation) => {
    ntn_match_notation_interpretation(ntn_pattern.interpretation_pattern, pat)
  }
  ntn_toggle_notation_data(on, use_, found, test_, ntn_data, data)
}

///|
fn ntn_toggle_notations_in_scope(
  on : Bool,
  found : Ref[NtnFound],
  inscope : NotationWithOptionalScope,
  ntn_pattern : NotationQueryPattern,
  ntns : @sorted_map.SortedMap[
    Notation,
    (NtnParsingNotationData, @list.List[(Bool, NtnNotationData)]),
  ],
) -> @sorted_map.SortedMap[
  Notation,
  (NtnParsingNotationData, @list.List[(Bool, NtnNotationData)]),
] raise {
  match
    (ntn_pattern.notation_entry_pattern, ntn_pattern.interp_rule_key_pattern) {
    // This is the table of notations, not of abbreviations
    (_, Some(Inr(_))) => ntns
    (More(_, tail=_) as ntn_entries, Some(Inl(ntn))) => {
      // shortcut ([List.fold_right]: the last entry first)
      let mut ntns = ntns
      for ntn_entry in ntn_entries.rev() {
        let ntn : Notation = { ntn_entry, ntn_key: ntn, }
        match ntns.get(ntn) {
          Some(d) =>
            ntns = ntns.insert(
              ntn,
              ntn_toggle_notations_by_interpretation(
                on,
                found,
                ntn_pattern,
                (inscope, ntn),
                d,
              ),
            )
          None => ()
        }
      }
      ntns
    }
    // Deal with full notations
    (ntn_entries, ntn_rule) =>
      ntns.map((ntn1, data) => {
        if ntn_match_notation_entry(ntn_entries, ntn1.ntn_entry) &&
          ntn_match_notation_rule(ntn_rule, ntn1.ntn_key) {
          ntn_toggle_notations_by_interpretation(
            on,
            found,
            ntn_pattern,
            (inscope, ntn1),
            data,
          )
        } else {
          data
        }
      })
  }
}

///|
let ntn_warn_abbreviation_not_bound_to_entry : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="conflicting-abbreviation-entry",
  category=@lib.CoreCategories::syntax(),
  _ => {
    @lib.strbrk(
      "Activation of abbreviations does not expect mentioning a grammar entry.",
    )
  },
)

///|
let ntn_warn_abbreviation_not_bound_to_scope : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="conflicting-abbreviation-scope",
  category=@lib.CoreCategories::syntax(),
  _ => {
    @lib.strbrk(
      "Activation of abbreviations does not expect mentioning a scope.",
    )
  },
)

///|
fn ntn_toggle_abbreviations(
  on : Bool,
  found : Ref[NtnFound],
  ntn_pattern : NotationQueryPattern,
) -> Unit raise {
  // [raise Exit] is an early [return]
  let qid = match
    (
      ntn_pattern.interp_rule_key_pattern,
      ntn_pattern.notation_entry_pattern,
      ntn_pattern.scope_pattern,
    ) {
    (Some(Inr(qid)), Empty, None) => Some(qid)
    (Some(Inr(_)), entries, inscope) => {
      if !entries.is_empty() {
        ntn_warn_abbreviation_not_bound_to_entry.warn(())
      }
      if inscope is Some(_) {
        ntn_warn_abbreviation_not_bound_to_scope.warn(())
      }
      return
    }
    // Not about abbreviation, shortcut
    (Some(Inl(_)), _, _) | (None, More(_), _) | (None, _, Some(_)) => return
    (None, Empty, None) => None
  }
  let test_ = (_ : @kernel.KerName, abbrev : AbbreviationData) => {
    let sp = Abbreviation::full_path(abbrev)
    let a = Abbreviation::interp(abbrev)
    let res = ntn_match_notation_interpretation(
      ntn_pattern.interpretation_pattern,
      a,
    )
    let res1 = match qid {
      Some(qid) => @library.is_qualid_suffix_of_full_path(qid, sp)
      None => true
    }
    let res2 = res && res1
    if res2 {
      found.val = found.val.prepend((Inr(sp), a))
    }
    res2
  }
  Abbreviation::toggle_if(on~, use_=ntn_pattern.use_pattern, test_)
}

///|
let ntn_warn_nothing_to_enable_or_disable : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="no-notation-to-enable-or-disable",
  category=@lib.CoreCategories::syntax(),
  _ => @lib.strbrk("Found no matching notation to enable or disable."),
)

///|
/// [toggle_notations ~on ~all ?verbose prglob ntn_pattern]
pub fn toggle_notations(
  on~ : Bool,
  all~ : Bool,
  verbose~ : Bool = true,
  prglob : (@pretyping.GlobConstr) -> @lib.Pp raise,
  ntn_pattern : NotationQueryPattern,
) -> Unit raise {
  let found : Ref[NtnFound] = Ref(@list.List([]))
  // Deal with (parsing) notations
  match ntn_pattern.scope_pattern {
    None =>
      ntn_scope_map.val = ntn_scope_map.val.map((sc, scope) => {
        let inscope = if sc == ntn_default_scope {
          LastLonelyNotation
        } else {
          NotationInScope(sc)
        }
        {
          notations: ntn_toggle_notations_in_scope(
            on,
            found,
            inscope,
            ntn_pattern,
            scope.notations,
          ),
          delimiters: scope.delimiters,
        }
      })
    Some(inscope) => {
      // shortcut when a scope is given
      let sc = match inscope {
        NotationInScope(sc) => sc
        LastLonelyNotation => ntn_default_scope
      }
      let scope = find_scope(sc)
      ntn_scope_map.val = ntn_scope_map.val.insert(sc, {
        notations: ntn_toggle_notations_in_scope(
          on,
          found,
          inscope,
          ntn_pattern,
          scope.notations,
        ),
        delimiters: scope.delimiters,
      })
    }
  }
  // Deal with abbreviations
  ntn_toggle_abbreviations(on, found, ntn_pattern)
  match found.val {
    Empty => ntn_warn_nothing_to_enable_or_disable.warn(())
    More(_, tail=More(_, tail=_)) if !all =>
      @lib.user_err(
        @lib.strbrk(
          "More than one interpretation bound to this notation, confirm with the \"all\" modifier.",
        ),
      )
    _ =>
      if verbose {
        let items = []
        for x in found.val {
          let (kind, i) = x
          let (vars, a) = i
          match kind {
            Inl((l, (sc, ntn))) => {
              let sc = match sc {
                NotationInScope(sc) => sc
                LastLonelyNotation => ntn_default_scope
              }
              let data : NtnNotationData = {
                not_interp: i,
                not_location: l,
                not_user_warns: None,
              }
              items.push(
                @lib.hov(
                  0,
                  @lib.str("Notation ") +
                  ntn_pr_notation_data(prglob, (Some(true), Some(true), data)) +
                  (match ntn.ntn_entry {
                    InCustomEntry(s) =>
                      @lib.str(" (in custom ") +
                      ntn_pr_custom_entry(s) +
                      @lib.str(")")
                    InConstrEntry => @lib.mt()
                  }) +
                  (if sc == ntn_default_scope {
                    @lib.mt()
                  } else {
                    @lib.brk(1, 2) + @lib.str(": ") + @lib.str(sc)
                  }),
                ),
              )
            }
            Inr(sp) =>
              items.push(
                @lib.hov(
                  0,
                  @lib.str("Notation ") +
                  @library.pr_path(sp) +
                  @lib.prlist(
                    (p : (String, NotationVarType)) => {
                      @lib.spc() + @lib.str(p.0)
                    },
                    vars,
                  ) +
                  @lib.spc() +
                  @lib.str(":=") +
                  @lib.spc() +
                  prglob(glob_constr_of_notation_constr(a)),
                ),
              )
          }
        }
        @lib.Feedback::msg_info(
          @lib.str("The following notations have been ") +
          @lib.str(if on { "enabled" } else { "disabled" }) +
          (match ntn_pattern.use_pattern {
            OnlyParsing => @lib.str(" for parsing")
            OnlyPrinting => @lib.str(" for printing")
            ParsingAndPrinting => @lib.mt()
          }) +
          @lib.str(":") +
          @lib.fnl() +
          @lib.prlist_with_sep(@lib.fnl, x => x, @list.List(items)),
        )
      }
  }
}

// ---------------------------------------------------------------------------
// Synchronisation with reset

///|
priv struct NtnFrozen {
  scope_map : @sorted_map.SortedMap[String, Scope]
  scope_stack : @list.List[ScopeItem]
  arguments_scope : @sorted_map.SortedMap[
    @kernel.GlobRef,
    (@list.List[Subscopes], @list.List[ScopeClass?], NtnScopeClassMap),
  ]
  delimiters_map : @sorted_map.SortedMap[String, String]
  scope_class_map : NtnScopeClassMap
  prim_token_interp_infos : @sorted_map.SortedMap[
    String,
    (RequiredModule, PrimTokenInterpInfo),
  ]
  prim_token_uninterp_infos : @sorted_map.SortedMap[
    @kernel.GlobRef,
    @list.List[(String, (PrimTokenInterpInfo, Bool))],
  ]
  entry_coercion_map : @sorted_map.SortedMap[
    (NotationEntry, NotationEntry),
    @list.List[((Int32, EntryRelativeLevel), EntryCoercion)],
  ]
  entry_has_global_map : @sorted_map.SortedMap[@kernel.KerName, Int32]
  entry_has_ident_map : @sorted_map.SortedMap[@kernel.KerName, Int32]
}

///|
fn ntn_freeze() -> NtnFrozen {
  {
    scope_map: ntn_scope_map.val,
    scope_stack: ntn_scope_stack.val,
    arguments_scope: ntn_arguments_scope.val,
    delimiters_map: ntn_delimiters_map.val,
    scope_class_map: ntn_scope_class_map.val,
    prim_token_interp_infos: ntn_prim_token_interp_infos.val,
    prim_token_uninterp_infos: ntn_prim_token_uninterp_infos.val,
    entry_coercion_map: ntn_entry_coercion_map.val,
    entry_has_global_map: ntn_entry_has_global_map.val,
    entry_has_ident_map: ntn_entry_has_ident_map.val,
  }
}

///|
fn ntn_unfreeze(f : NtnFrozen) -> Unit {
  ntn_scope_map.val = f.scope_map
  ntn_scope_stack.val = f.scope_stack
  ntn_delimiters_map.val = f.delimiters_map
  ntn_arguments_scope.val = f.arguments_scope
  ntn_scope_class_map.val = f.scope_class_map
  ntn_prim_token_interp_infos.val = f.prim_token_interp_infos
  ntn_prim_token_uninterp_infos.val = f.prim_token_uninterp_infos
  ntn_entry_coercion_map.val = f.entry_coercion_map
  ntn_entry_has_global_map.val = f.entry_has_global_map
  ntn_entry_has_ident_map.val = f.entry_has_ident_map
}

///|
fn ntn_init() -> Unit {
  ntn_init_scope_map()
  ntn_delimiters_map.val = @sorted_map.SortedMap::empty()
  ntn_scope_class_map.val = ntn_initial_scope_class_map
  ntn_prim_token_interp_infos.val = @sorted_map.SortedMap::empty()
  ntn_prim_token_uninterp_infos.val = @sorted_map.SortedMap::empty()
}

///|
fn init_notation_part2() -> Unit {
  @library.Summary::declare_summary("symbols", {
    stage: Interp,
    freeze_function: ntn_freeze,
    unfreeze_function: f => ntn_unfreeze(f),
    init_function: () => ntn_init(),
  })
}

///|
/// [with_notation_protection f x]: runs [f x] and restores the notation
/// state (and the uninterpretation table) afterwards, also on error.
pub fn[A, B] with_notation_protection(f : (A) -> B raise?, x : A) -> B raise? {
  let st = ntn_freeze()
  defer ntn_unfreeze(st)
  with_notation_uninterpretation_protection(f, x)
}
