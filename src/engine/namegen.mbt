// Port of engine/namegen.ml: generating new or fresh names and dealing
// with alpha-renaming.
//
// Notes on the port:
// - The GADT [Namegen.Generator.t] (generators over [Nameops.Fresh.t] or
//   over sets of identifiers) is the record of operations [Generator[A]];
//   [Generator.fresh] / [Generator.idset] are [Generator::fresh()] /
//   [Generator::idset()].
// - In [hdchar], a global reference missing from the name table yields
//   ["zz"] only in the debugger (as in OCaml); otherwise it is an anomaly
//   (OCaml's uncaught [Not_found]).
// - The options "Mangle Names", "Mangle Names Light" and "Mangle Names
//   Prefix" are declared in [fn init] (package initialisation), as in OCaml.

///|
/// Namegen.intro_pattern_naming_expr: general evar naming using intro
/// patterns.
#derive(Eq, Debug)
pub(all) enum IntroPatternNamingExpr {
  IntroIdentifier(String)
  IntroFresh(String)
  IntroAnonymous
}

///|
/// Namegen.intro_pattern_naming_eq
pub fn intro_pattern_naming_eq(
  nam1 : IntroPatternNamingExpr,
  nam2 : IntroPatternNamingExpr,
) -> Bool {
  match (nam1, nam2) {
    (IntroAnonymous, IntroAnonymous) => true
    (IntroIdentifier(id1), IntroIdentifier(id2)) => id1 == id2
    (IntroFresh(id1), IntroFresh(id2)) => id1 == id2
    _ => false
  }
}

// Conventional names -------------------------------------------------------------

///|
/// Namegen.default_prop_ident ("H")
pub let default_prop_ident : String = "H"

///|
/// Namegen.default_small_ident ("H")
pub let default_small_ident : String = "H"

///|
/// Namegen.default_type_ident ("X")
pub let default_type_ident : String = "X"

///|
/// Namegen.default_non_dependent_ident ("H")
pub let default_non_dependent_ident : String = "H"

///|
let default_non_dependent_string : String = "H"

///|
/// Namegen.default_dependent_ident ("x")
pub let default_dependent_ident : String = "x"

///|
let default_generated_non_letter_string : String = "x"

// Globality of identifiers -------------------------------------------------------

///|
fn is_imported_modpath(mp : @kernel.ModPath) -> Bool {
  match mp {
    MPfile(dp) => {
      fn find_prefix(mp : @kernel.ModPath) -> Bool {
        match mp {
          MPfile(dp1) => dp1 != dp
          MPdot(mp, _) => find_prefix(mp)
          MPbound(_) => false
        }
      }

      find_prefix(@library.Lib::current_mp())
    }
    _ => false
  }
}

///|
fn is_imported_ref(r : @kernel.GlobRef) -> Bool {
  match r {
    VarRef(_) => false
    IndRef(ind) => is_imported_modpath(ind.mind.modpath)
    ConstructRef(c) => is_imported_modpath(c.ind.mind.modpath)
    ConstRef(kn) => is_imported_modpath(kn.modpath)
  }
}

///|
fn namegen_locate(id : String) -> @kernel.GlobRef? {
  let r = @library.Nametab::locate_extended_nowarn(@library.qualid_of_ident(id)) catch {
    _ => return None
  }
  match r {
    TrueGlobal(r) => Some(r)
    Abbrev(_) => None
  }
}

///|
/// Namegen.is_global: is [id] the short name of a global reference of the
/// current library?
pub fn is_global(id : String) -> Bool {
  match namegen_locate(id) {
    Some(r) => !is_imported_ref(r)
    None => false
  }
}

///|
/// Namegen.is_constructor
pub fn is_constructor(id : String) -> Bool {
  namegen_locate(id) is Some(ConstructRef(_))
}

// Generating "intuitive" names from a type -----------------------------------------

///|
fn global_of_constr(c : @kernel.Constr) -> @kernel.GlobRef {
  match c {
    Const(c, _) => ConstRef(c)
    Ind(i, _) => IndRef(i)
    Construct(c, _) => ConstructRef(c)
    Var(id) => VarRef(id)
    _ => abort("global_of_constr")
  }
}

///|
/// Namegen.lowercase_first_char: [nat] gives ["n"].
pub fn lowercase_first_char(id : String) -> String {
  match @clib.Unicode::split_at_first_letter(id) {
    None => @clib.Unicode::lowercase_first_char(id)
    Some((s, s2)) =>
      if s2.length() == 0 {
        // No letter, e.g. __, or __'_, etc.
        default_generated_non_letter_string
      } else {
        s + @clib.Unicode::lowercase_first_char(s2)
      }
  }
}

///|
/// Namegen.sort_hdchar
pub fn sort_hdchar(s : @kernel.Sort) -> String {
  match s {
    SProp => "P"
    Prop => "P"
    Set => "S"
    Type(_) | GSort(_) | VSort(_) => "T"
  }
}

///|
fn basename_of_global_or_zz(
  r : @kernel.GlobRef,
) -> String raise @library.NotFound {
  lowercase_first_char(@library.Nametab::basename_of_global(r)) catch {
    @library.NotFound if @lib.in_debugger.val => "zz"
    // OCaml lets Not_found escape (a noncritical error)
    e => raise e
  }
}

///|
/// Namegen.hdchar: a suggested (lowercase) name for an object of type [c],
/// computed from the head of [c].
pub fn hdchar(
  env : @kernel.Env,
  sigma : EvarMap,
  c : @kernel.Constr,
) -> String raise @library.NotFound {
  fn hdrec(k : Int32, c : @kernel.Constr) -> String raise @library.NotFound {
    match kind(sigma, c) {
      Prod(_, _, c) | Lambda(_, _, c) | LetIn(_, _, _, c) => hdrec(k + 1, c)
      Cast(c, _, _) | App(c, _) => hdrec(k, c)
      Proj(kn, _, _) => lowercase_first_char(env.projection_repr_label(kn.repr))
      Const(kn, _) => lowercase_first_char(kn.label)
      Ind(x, _) => basename_of_global_or_zz(IndRef(x))
      Construct(x, _) => basename_of_global_or_zz(ConstructRef(x))
      Var(id) => lowercase_first_char(id)
      Sort(s) => sort_hdchar(ESorts::kind(sigma, s))
      Rel(n) =>
        if n <= k {
          "p" // the initial term is flexible product/function
        } else {
          match env.lookup_rel_opt(n - k) {
            None => "y"
            Some(d) =>
              match d.name() {
                Name(id) => lowercase_first_char(id)
                // the OCaml handler [with Not_found -> "y"] also covers this
                Anonymous =>
                  hdrec(0, Vars::lift(n - k, d.get_type())) catch {
                    @library.NotFound => "y"
                  }
              }
          }
        }
      Fix(f) => fix_name(f.decl.names[f.index])
      CoFix(f) => fix_name(f.decl.names[f.index])
      Evar(_) | Meta(_) | Case(_) => "y" // We could do better...
      Int(_) => "i"
      Float(_) => "f"
      String(_) => "s"
      Array(_) => "a"
    }
  }

  hdrec(0, c)
}

///|
fn fix_name(na : @kernel.BinderAnnot) -> String {
  match na.name {
    Name(id) => lowercase_first_char(id)
    Anonymous => abort("hdchar: anonymous fixpoint")
  }
}

///|
/// Namegen.id_of_name_using_hdchar
pub fn id_of_name_using_hdchar(
  env : @kernel.Env,
  sigma : EvarMap,
  a : @kernel.Constr,
  na : @kernel.Name,
) -> String raise @library.NotFound {
  match na {
    Anonymous => hdchar(env, sigma, a)
    Name(id) => id
  }
}

///|
/// Namegen.named_hd
pub fn named_hd(
  env : @kernel.Env,
  sigma : EvarMap,
  a : @kernel.Constr,
  na : @kernel.Name,
) -> @kernel.Name raise @library.NotFound {
  match na {
    Anonymous => Name(hdchar(env, sigma, a))
    x => x
  }
}

///|
fn map_annot_name(
  f : (@kernel.Name) -> @kernel.Name raise?,
  na : @kernel.BinderAnnot,
) -> @kernel.BinderAnnot raise? {
  { name: f(na.name), relevance: na.relevance, }
}

///|
/// Namegen.mkProd_name
pub fn mk_prod_name(
  env : @kernel.Env,
  sigma : EvarMap,
  nab : (@kernel.BinderAnnot, @kernel.Constr, @kernel.Constr),
) -> @kernel.Constr raise @library.NotFound {
  let (n, a, b) = nab
  mk_prod(map_annot_name(na => named_hd(env, sigma, a, na), n), a, b)
}

///|
/// Namegen.mkLambda_name
pub fn mk_lambda_name(
  env : @kernel.Env,
  sigma : EvarMap,
  nab : (@kernel.BinderAnnot, @kernel.Constr, @kernel.Constr),
) -> @kernel.Constr raise @library.NotFound {
  let (n, a, b) = nab
  mk_lambda(map_annot_name(na => named_hd(env, sigma, a, na), n), a, b)
}

///|
/// Namegen.lambda_name
pub fn lambda_name(
  env : @kernel.Env,
  sigma : EvarMap,
  nab : (@kernel.BinderAnnot, @kernel.Constr, @kernel.Constr),
) -> @kernel.Constr raise @library.NotFound {
  mk_lambda_name(env, sigma, nab)
}

///|
/// Namegen.prod_name
pub fn prod_name(
  env : @kernel.Env,
  sigma : EvarMap,
  nab : (@kernel.BinderAnnot, @kernel.Constr, @kernel.Constr),
) -> @kernel.Constr raise @library.NotFound {
  mk_prod_name(env, sigma, nab)
}

///|
/// Namegen.prod_create
pub fn prod_create(
  env : @kernel.Env,
  sigma : EvarMap,
  rab : (@kernel.Relevance, @kernel.Constr, @kernel.Constr),
) -> @kernel.Constr raise @library.NotFound {
  let (r, a, b) = rab
  mk_prod({ name: named_hd(env, sigma, a, Anonymous), relevance: r, }, a, b)
}

///|
/// Namegen.lambda_create
pub fn lambda_create(
  env : @kernel.Env,
  sigma : EvarMap,
  rab : (@kernel.Relevance, @kernel.Constr, @kernel.Constr),
) -> @kernel.Constr raise @library.NotFound {
  let (r, a, b) = rab
  mk_lambda({ name: named_hd(env, sigma, a, Anonymous), relevance: r, }, a, b)
}

///|
/// Namegen.name_assumption
pub fn name_assumption(
  env : @kernel.Env,
  sigma : EvarMap,
  d : @kernel.RelDecl,
) -> @kernel.RelDecl raise @library.NotFound {
  match d {
    LocalAssum(na, t) =>
      LocalAssum(map_annot_name(n => named_hd(env, sigma, t, n), na), t)
    LocalDef(na, c, t) =>
      LocalDef(map_annot_name(n => named_hd(env, sigma, c, n), na), c, t)
  }
}

///|
/// Namegen.name_context
pub fn name_context(
  env : @kernel.Env,
  sigma : EvarMap,
  hyps : @kernel.RelContext,
) -> @kernel.RelContext raise @library.NotFound {
  let mut env = env
  let mut acc : @list.List[@kernel.RelDecl] = @list.List([])
  for d in hyps.oldest_first() {
    let d2 = name_assumption(env, sigma, d)
    env = push_rel(d2, env)
    acc = acc.prepend(d2)
  }
  { decls: acc, }
}

///|
/// Namegen.mkProd_or_LetIn_name
pub fn mk_prod_or_letin_name(
  env : @kernel.Env,
  sigma : EvarMap,
  b : @kernel.Constr,
  d : @kernel.RelDecl,
) -> @kernel.Constr raise @library.NotFound {
  mk_prod_or_letin(name_assumption(env, sigma, d), b)
}

///|
/// Namegen.mkLambda_or_LetIn_name
pub fn mk_lambda_or_letin_name(
  env : @kernel.Env,
  sigma : EvarMap,
  b : @kernel.Constr,
  d : @kernel.RelDecl,
) -> @kernel.Constr raise @library.NotFound {
  mk_lambda_or_letin(name_assumption(env, sigma, d), b)
}

///|
/// Namegen.it_mkProd_or_LetIn_name
pub fn it_mk_prod_or_letin_name(
  env : @kernel.Env,
  sigma : EvarMap,
  b : @kernel.Constr,
  hyps : @kernel.RelContext,
) -> @kernel.Constr raise @library.NotFound {
  it_mk_prod_or_letin_e(b, name_context(env, sigma, hyps))
}

///|
/// Namegen.it_mkLambda_or_LetIn_name
pub fn it_mk_lambda_or_letin_name(
  env : @kernel.Env,
  sigma : EvarMap,
  b : @kernel.Constr,
  hyps : @kernel.RelContext,
) -> @kernel.Constr raise @library.NotFound {
  it_mk_lambda_or_letin_e(b, name_context(env, sigma, hyps))
}

// Fresh names ----------------------------------------------------------------------

// A mode where auto-generated names are mangled to test dependence of
// scripts on auto-generated names; a lighter version only adds a prefix.

///|
let get_mangle_names_getter : Ref[@library.Getter[Bool]?] = Ref(None)

///|
let get_mangle_names_light_getter : Ref[@library.Getter[Bool]?] = Ref(None)

///|
let mangle_names_prefix_getter : Ref[@library.Getter[String]?] = Ref(None)

///|
fn init_namegen() -> Unit {
  get_mangle_names_getter.val = Some(
    @library.declare_bool_option_and_ref(key=["Mangle", "Names"], value=false) catch {
      _ => abort("declaring Mangle Names")
    },
  )
  get_mangle_names_light_getter.val = Some(
    @library.declare_bool_option_and_ref(
      key=["Mangle", "Names", "Light"],
      value=false,
    ) catch {
      _ => abort("declaring Mangle Names Light")
    },
  )
  mangle_names_prefix_getter.val = Some(
    @library.declare_interpreted_string_option_and_ref(
      x => {
        match @clib.Unicode::ident_refutation(x) {
          Some(_) =>
            @lib.user_err(@lib.str("Not a valid identifier: \"" + x + "\"."))
          _ => x
        }
      },
      x => x,
      key=["Mangle", "Names", "Prefix"],
      value="_",
    ) catch {
      _ => abort("declaring Mangle Names Prefix")
    },
  )
}

///|
/// Namegen.get_mangle_names (the "Mangle Names" option)
pub fn get_mangle_names() -> Bool {
  (get_mangle_names_getter.val.unwrap().get)()
}

///|
/// The "Mangle Names Light" option
pub fn get_mangle_names_light() -> Bool {
  (get_mangle_names_light_getter.val.unwrap().get)()
}

///|
/// The "Mangle Names Prefix" option
pub fn mangle_names_prefix() -> String {
  (mangle_names_prefix_getter.val.unwrap().get)()
}

///|
/// Namegen.mangle_id: "foo" becomes "_0" with "Mangle Names", and "_foo"
/// with "Mangle Names Light" too; otherwise it is left alone.
pub fn mangle_id(id : String) -> String {
  let prfx = mangle_names_prefix()
  if get_mangle_names() {
    if get_mangle_names_light() {
      prfx + id
    } else {
      prfx + "0"
    }
  } else {
    id
  }
}

///|
fn next_ident_away_from_post_mangling(
  id : String,
  bad : (String) -> Bool raise?,
) -> String raise? {
  let mut id = id
  while bad(id) {
    id = increment_subscript(id)
  }
  id
}

///|
/// Namegen.next_ident_away_from: looks for the next "good" name by lifting
/// the subscript.
pub fn next_ident_away_from(
  id : String,
  bad : (String) -> Bool raise?,
) -> String raise? {
  let id = mangle_id(id)
  next_ident_away_from_post_mangling(id, bad)
}

///|
/// Restart subscript from x0 if name starts with xN, or x00 if name starts
/// with x0N, etc.
fn restart_subscript(id : String) -> String {
  if !has_subscript(id) {
    id
  } else {
    forget_subscript(id)
  }
}

///|
/// Namegen.Generator.t: a strategy for generating fresh identifiers with
/// respect to an avoidance state of type [A] ([Fresh] or a set of
/// identifiers).
struct Generator[A] {
  max_map_ : (A) -> @sorted_map.SortedMap[String, Subscript]
  is_fresh_ : (String, A) -> Bool
  gen_ident_ : (Bool, (String) -> Bool, String, A) -> (String, A)
}

///|
/// Namegen.Generator.fresh: generation from a [Fresh] state.
pub fn Generator::fresh() -> Generator[Fresh] {
  {
    max_map_: avoid => avoid.max_map(),
    is_fresh_: (id, avoid) => !avoid.mem(id),
    gen_ident_: (mangle, filter, id, state) => {
      let id = if mangle { mangle_id(id) } else { id }
      let mut st = state
      let mut id = id
      while true {
        let (id2, st2) = st.fresh(id)
        if filter(id2) {
          st = st2
          id = id2
        } else {
          id = id2
          break
        }
      }
      (id, state.add(id))
    },
  }
}

///|
/// Namegen.Generator.idset: generation from a set of identifiers to avoid.
pub fn Generator::idset() -> Generator[@sorted_set.SortedSet[String]] {
  {
    max_map_: avoid => {
      let mut accu : @sorted_map.SortedMap[String, Subscript] = @sorted_map.SortedMap::empty()
      for id in avoid {
        let (id, ss) = get_subscript(id)
        match accu.get(id) {
          Some(old_ss) if Compare::compare(ss, old_ss) <= 0 => ()
          _ => accu = accu.insert(id, ss)
        }
      }
      accu
    },
    is_fresh_: (id, avoid) => !avoid.contains(id),
    gen_ident_: (mangle, filter, id, state) => {
      let mut id = if mangle { mangle_id(id) } else { id }
      while state.contains(id) || filter(id) {
        id = increment_subscript(id)
      }
      (id, state.insert(id))
    },
  }
}

///|
/// Namegen.Generator.max_map
pub fn[A] Generator::max_map(
  self : Generator[A],
  avoid : A,
) -> @sorted_map.SortedMap[String, Subscript] {
  (self.max_map_)(avoid)
}

///|
/// Namegen.Generator.is_fresh
pub fn[A] Generator::is_fresh(
  self : Generator[A],
  id : String,
  avoid : A,
) -> Bool {
  (self.is_fresh_)(id, avoid)
}

///|
/// Namegen.Generator.gen_ident
pub fn[A] Generator::gen_ident(
  self : Generator[A],
  mangle~ : Bool = true,
  filter~ : (String) -> Bool = _ => false,
  id : String,
  state : A,
) -> (String, A) {
  (self.gen_ident_)(mangle, filter, id, state)
}

///|
/// Namegen.Generator.next_name_away
pub fn[A] Generator::next_name_away(
  self : Generator[A],
  na : @kernel.Name,
  avoid : A,
) -> (String, A) {
  let id = match na {
    Name(id) => id
    Anonymous => default_non_dependent_ident
  }
  let id = mangle_id(id)
  let id = if self.is_fresh(id, avoid) { id } else { restart_subscript(id) }
  self.gen_ident(mangle=false, id, avoid)
}

///|
/// Namegen.visible_ids: the identifiers which would be captured when
/// printing [c] under the names [nenv] (short names of the global
/// references of [c] and names of its free de Bruijn indices). [NotFound]
/// if [c] has an evar that is not in [sigma]: this happens, for instance, in
/// the message of [assert_fails tac], as the terms of a tactic closure are
/// printed without their evars, and makes the tactic fail.
fn visible_ids(
  sigma : EvarMap,
  env_t : (NamesContext, @kernel.Constr),
) -> @sorted_set.SortedSet[String] raise @library.NotFound {
  let (nenv, c) = env_t
  let nenv_arr = nenv.to_array()
  let mut gseen : @sorted_set.SortedSet[@kernel.GlobRef] = @sorted_set.SortedSet::empty()
  let mut vseen : @sorted_set.SortedSet[Int32] = @sorted_set.SortedSet::empty()
  let mut ids : @sorted_set.SortedSet[String] = @sorted_set.SortedSet::empty()
  // the type of [visible]'s effect ([raise?] of [iter_with_binders_e])
  let succ : (Int32) -> Int32 raise @library.NotFound = n => n + 1
  fn visible(n : Int32, c : @kernel.Constr) -> Unit raise @library.NotFound {
    match kind(sigma, c) {
      Const(_) | Ind(_) | Construct(_) | Var(_) as c => {
        let g = global_of_constr(c)
        if !gseen.contains(g) {
          gseen = gseen.insert(g)
          let short = @library.Nametab::shortest_qualid_of_global(
            force_short=true,
            @sorted_set.SortedSet::empty(),
            g,
          ) catch {
            // This may happen if given pathological terms or when
            // manipulating open modules
            _ => return
          }
          let (dir, id) = @library.repr_qualid(short)
          if dir.is_empty() {
            ids = ids.insert(id)
          }
        }
      }
      Rel(p) =>
        if p > n && !vseen.contains(p - n) {
          vseen = vseen.insert(p - n)
          let i = p - n - 1
          if i >= 0 && i < nenv_arr.length() {
            match nenv_arr[i] {
              Name(id) => ids = ids.insert(id)
              Anonymous => ()
            }
          }
        }
      Evar(evk, args) =>
        if sigma.find_opt(evk) is None {
          // Not_found is not fatal in the debugger
          guard @lib.in_debugger.val else { raise @library.NotFound }
          args.skip_iter(a => visible(n, a))
        } else {
          for a in expand_existential(sigma, (evk, args)) {
            visible(n, a)
          }
        }
      // (not in upstream: deep applications by a loop)
      App(_) =>
        @kernel.fold_app_spine(
          c => kind(sigma, c),
          (_, c) => visible(n, c),
          (),
          c,
        )
      _ => iter_with_binders_e(sigma, succ, visible, n, c)
    }
  }

  visible(1, c) // n = 1 to count the binder to rename
  ids
}

///|
/// 1- Looks for a fresh name for printing in cases pattern
fn[A] next_name_away_in_cases_pattern(
  gen : Generator[A],
  sigma : EvarMap,
  env_t : (NamesContext, @kernel.Constr),
  na : @kernel.Name,
  avoid : A,
) -> (String, A) raise @library.NotFound {
  let id = match na {
    Name(id) => id
    Anonymous => default_dependent_ident
  }
  let visible = visible_ids(sigma, env_t)
  let bad = (id : String) => is_constructor(id) || visible.contains(id)
  gen.gen_ident(filter=bad, id, avoid)
}

///|
/// Namegen.next_ident_away_in_goal: 2- looks for a fresh name for
/// introduction in a goal. If the name is fresh in the context but used as
/// a global name, a free subscript is looked for starting from the current
/// one; if it is not fresh in the context, starting from 0.
pub fn next_ident_away_in_goal(
  env : @kernel.Env,
  id : String,
  avoid : @sorted_set.SortedSet[String],
) -> String {
  let id = if avoid.contains(id) { restart_subscript(id) } else { id }
  let bad = (id : String) => {
    avoid.contains(id) || (is_global(id) && !env.mem_named(id))
  }
  next_ident_away_from(id, bad)
}

///|
fn[A] next_name_away_in_goal(
  gen : Generator[A],
  env : @kernel.Env,
  na : @kernel.Name,
  avoid : A,
) -> (String, A) {
  let id = match na {
    Name(id) => id
    Anonymous => default_non_dependent_ident
  }
  let id = if gen.is_fresh(id, avoid) { id } else { restart_subscript(id) }
  let bad = (id : String) => is_global(id) && !env.mem_named(id)
  gen.gen_ident(filter=bad, id, avoid)
}

///|
/// Namegen.next_global_ident_away: 3- the next fresh name outside [avoid]
/// that is moreover valid as a global identifier.
pub fn next_global_ident_away(
  senv : @kernel.SafeEnvironment,
  id : String,
  avoid : @sorted_set.SortedSet[String],
) -> String {
  let id = if avoid.contains(id) { restart_subscript(id) } else { id }
  let bad = (id : String) => {
    avoid.contains(id) || @kernel.exists_objlabel(id, senv)
  }
  next_ident_away_from(id, bad)
}

///|
/// Namegen.next_ident_away: 4- the next fresh name outside [avoid]; if the
/// name is already used, the same name with the lowest available subscript.
pub fn next_ident_away(
  id : String,
  avoid : @sorted_set.SortedSet[String],
) -> String {
  let id = mangle_id(id)
  if avoid.contains(id) {
    next_ident_away_from_post_mangling(restart_subscript(id), id => {
      avoid.contains(id)
    })
  } else {
    id
  }
}

///|
/// Namegen.next_name_away_with_default
pub fn next_name_away_with_default(
  default : String,
  na : @kernel.Name,
  avoid : @sorted_set.SortedSet[String],
) -> String {
  let id = match na {
    Name(id) => id
    Anonymous => default
  }
  next_ident_away(id, avoid)
}

///|
let reserved_type_name : Ref[
  (@kernel.Env, EvarMap, @kernel.Constr) -> @kernel.Name,
] = Ref((_, _, _) => Anonymous)

///|
/// Namegen.set_reserved_typed_name
pub fn set_reserved_typed_name(
  f : (@kernel.Env, EvarMap, @kernel.Constr) -> @kernel.Name,
) -> Unit {
  reserved_type_name.val = f
}

///|
/// Namegen.next_name_away_with_default_using_types
pub fn next_name_away_with_default_using_types(
  env : @kernel.Env,
  sigma : EvarMap,
  default : String,
  na : @kernel.Name,
  avoid : @sorted_set.SortedSet[String],
  t : @kernel.Constr,
) -> String {
  let id = match na {
    Name(id) => id
    Anonymous =>
      match (reserved_type_name.val)(env, sigma, t) {
        Name(id) => id
        Anonymous => default
      }
  }
  next_ident_away(id, avoid)
}

///|
/// Namegen.next_name_away
pub fn next_name_away(
  na : @kernel.Name,
  avoid : @sorted_set.SortedSet[String],
) -> String {
  next_name_away_with_default(default_non_dependent_string, na, avoid)
}

///|
/// Namegen.make_all_rel_context_name_different: names all the declarations
/// of [ctx] with pairwise distinct names, also distinct from the names of
/// [env].
pub fn make_all_rel_context_name_different(
  env : @kernel.Env,
  sigma : EvarMap,
  ctx : @kernel.RelContext,
) -> (@kernel.Env, @kernel.RelContext) raise @library.NotFound {
  let mut avoid = env.named_context_val().ids()
  for d in env.rel_context().decls {
    match d.name() {
      Name(id) => avoid = avoid.insert(id)
      Anonymous => ()
    }
  }
  let mut newenv = env
  let mut acc : @list.List[@kernel.RelDecl] = @list.List([])
  for decl in ctx.oldest_first() {
    let na = named_hd(newenv, sigma, decl.get_type(), decl.name())
    let id = next_name_away(na, avoid)
    avoid = avoid.insert(id)
    let decl : @kernel.RelDecl = match decl {
      LocalAssum(na, t) => LocalAssum({ ..na, name: Name(id), }, t)
      LocalDef(na, b, t) => LocalDef({ ..na, name: Name(id), }, b, t)
    }
    newenv = push_rel(decl, newenv)
    acc = acc.prepend(decl)
  }
  (newenv, { decls: acc, })
}

///|
/// Namegen.make_all_name_different
pub fn make_all_name_different(
  env : @kernel.Env,
  sigma : EvarMap,
) -> @kernel.Env raise @library.NotFound {
  // FIXME: this is inefficient, but only used in printing
  let sign = env.named_context_val()
  let rels = rel_context(env)
  let env0 = env.reset_with_named_context(sign)
  make_all_rel_context_name_different(env0, sigma, rels).0
}

///|
/// 5- Looks for the next fresh name outside a list; also avoids names that
/// would clash with short names of global references.
fn[A] next_ident_away_for_default_printing(
  gen : Generator[A],
  sigma : EvarMap,
  env_t : (NamesContext, @kernel.Constr),
  id : String,
  avoid : A,
) -> (String, A) raise @library.NotFound {
  let visible = visible_ids(sigma, env_t)
  let bad = (id : String) => visible.contains(id)
  gen.gen_ident(filter=bad, id, avoid)
}

///|
fn[A] next_name_away_for_default_printing(
  gen : Generator[A],
  sigma : EvarMap,
  env_t : (NamesContext, @kernel.Constr),
  na : @kernel.Name,
  avoid : A,
) -> (String, A) raise @library.NotFound {
  let id = match na {
    Name(id) => id
    // In principle, an anonymous name is not dependent and will not be
    // taken into account by the function compute_displayed_name_in; just
    // in case, invent a valid name
    Anonymous => default_non_dependent_ident
  }
  next_ident_away_for_default_printing(gen, sigma, env_t, id, avoid)
}

// Displaying terms avoiding bound variables clashes -----------------------------

///|
/// Namegen.renaming_flags
pub(all) enum RenamingFlags {
  /// The term is the body of a binder and the environment excludes this
  /// binder: there is a missing binder in the environment.
  RenamingForCasesPattern(NamesContext, @kernel.Constr)
  RenamingForGoal
  RenamingElsewhereFor(NamesContext, @kernel.Constr)
}

///|
fn[A] next_name_for_display(
  gen : Generator[A],
  env : @kernel.Env,
  sigma : EvarMap,
  flags : RenamingFlags,
  na : @kernel.Name,
  avoid : A,
) -> (String, A) raise @library.NotFound {
  match flags {
    RenamingForCasesPattern(nenv, c) =>
      next_name_away_in_cases_pattern(gen, sigma, (nenv, c), na, avoid)
    RenamingForGoal => next_name_away_in_goal(gen, env, na, avoid)
    RenamingElsewhereFor(nenv, c) =>
      next_name_away_for_default_printing(gen, sigma, (nenv, c), na, avoid)
  }
}

///|
/// Namegen.compute_displayed_name_in: the name to display for a binder
/// [na] of body [c] ([Anonymous] if the binder is not dependent).
/// Remark: an anonymous variable may be dependent in evar contexts.
pub fn[A] compute_displayed_name_in(
  gen : Generator[A],
  env : @kernel.Env,
  sigma : EvarMap,
  flags : RenamingFlags,
  avoid : A,
  na : @kernel.Name,
  c : @kernel.Constr,
) -> (@kernel.Name, A) raise @library.NotFound {
  if Vars::noccurn(sigma, 1, c) {
    (Anonymous, avoid)
  } else {
    let (fresh_id, avoid) = next_name_for_display(
      gen, env, sigma, flags, na, avoid,
    )
    (Name(fresh_id), avoid)
  }
}

///|
/// Namegen.compute_displayed_name_in_gen (polymorphic in the term, as
/// upstream: rocq-elpi passes a [Constr option])
pub fn[A, B] compute_displayed_name_in_gen(
  gen : Generator[A],
  f : (EvarMap, Int32, B) -> Bool,
  env : @kernel.Env,
  sigma : EvarMap,
  avoid : A,
  na : @kernel.Name,
  c : B,
) -> (@kernel.Name, A) {
  if f(sigma, 1, c) {
    (Anonymous, avoid)
  } else {
    // [RenamingForGoal]: only flag which does not need a constr, maybe to be
    // refined
    let (fresh_id, avoid) = next_name_away_in_goal(gen, env, na, avoid)
    (Name(fresh_id), avoid)
  }
}

///|
/// Namegen.compute_displayed_let_name_in
pub fn[A] compute_displayed_let_name_in(
  gen : Generator[A],
  env : @kernel.Env,
  sigma : EvarMap,
  flags : RenamingFlags,
  avoid : A,
  na : @kernel.Name,
) -> (@kernel.Name, A) raise @library.NotFound {
  let (fresh_id, avoid) = next_name_for_display(
    gen, env, sigma, flags, na, avoid,
  )
  (Name(fresh_id), avoid)
}
