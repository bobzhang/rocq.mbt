// Port of engine/termops.ml: utilities for term manipulation that are not
// needed in the kernel.
//
// Notes on the port:
// - OCaml lists of terms passed as arguments or returned as plain results
//   (e.g. [prod_applist], [collect_metas], [dependency_closure]) are arrays;
//   contexts and [names_context] stay [@list.List]s (most recent first).
// - [Not_found] is [@library.NotFound]; the local [Occur] exception is the
//   private suberror [TermopsOccur].
// - The term printer of [Internal] is a hook (the printing package is not
//   ported yet); it defaults to [Constr::debug_print] as in OCaml.
// - [is_Prop], [is_Set], [is_Type] keep their OCaml capitalisation to avoid
//   clashing with [EConstr.isType] ([is_type]).
// - [it_mkNamedProd_wo_LetIn] (on kernel terms) is
//   [it_mk_named_prod_wo_letin_constr], since the EConstr function of the
//   same name is already [it_mk_named_prod_wo_letin].
// - [ConstrData.hash] uses MoonBit's hashing of the leaves, so hash values
//   differ from OCaml's (only consistency with [equal] matters).

// Raising traversals ---------------------------------------------------------
// The EConstr iterators of econstr.mbt take non-raising callbacks; the occur
// checks below need to escape with an exception, so they use these variants
// (same traversal, raising callback).

///|
fn[A] iterate_binders(g : (A) -> A, k : Int, n : A) -> A {
  let mut n = n
  for _ in 0..<k {
    n = g(n)
  }
  n
}

///|
/// Constr.iter_with_binders with a raising callback (the head is not
/// expanded).
fn[A, E : Error] kiter_with_binders_raise(
  g : (A) -> A,
  f : (A, @kernel.Constr) -> Unit raise E,
  n : A,
  c : @kernel.Constr,
) -> Unit raise E {
  match c {
    Rel(_)
    | Meta(_)
    | Var(_)
    | Sort(_)
    | Const(_)
    | Ind(_)
    | Construct(_)
    | Int(_)
    | Float(_)
    | String(_) => ()
    Cast(c, _, t) => {
      f(n, c)
      f(n, t)
    }
    Prod(_, t, c) | Lambda(_, t, c) => {
      f(n, t)
      f(g(n), c)
    }
    LetIn(_, b, t, c) => {
      f(n, b)
      f(n, t)
      f(g(n), c)
    }
    App(c, l) => {
      f(n, c)
      for x in l {
        f(n, x)
      }
    }
    Proj(_, _, c) => f(n, c)
    Evar(_, args) => args.skip_iter(fn(x) raise E { f(n, x) })
    Case(_, _, pms, p, iv, c, bl) => {
      for x in pms {
        f(n, x)
      }
      f(iterate_binders(g, p.names.length(), n), p.body)
      match iv {
        NoInvert => ()
        CaseInvert(indices) =>
          for x in indices {
            f(n, x)
          }
      }
      f(n, c)
      for br in bl {
        f(iterate_binders(g, br.names.length(), n), br.body)
      }
    }
    Fix({ decl, .. }) | CoFix({ decl, .. }) => {
      for t in decl.types {
        f(n, t)
      }
      let n2 = iterate_binders(g, decl.types.length(), n)
      for b in decl.bodies {
        f(n2, b)
      }
    }
    Array(_, t, def, ty) => {
      for x in t {
        f(n, x)
      }
      f(n, def)
      f(n, ty)
    }
  }
}

///|
/// EConstr.iter with a raising callback.
fn[E : Error] iter_raise(
  sigma : EvarMap,
  f : (@kernel.Constr) -> Unit raise E,
  c : @kernel.Constr,
) -> Unit raise E {
  let c = whd_evar(sigma, c)
  match c {
    Evar(evk, args) =>
      for a in expand_existential(sigma, (evk, args)) {
        f(a)
      }
    _ => kiter_with_binders_raise((_ : Unit) => (), fn(_, x) raise E { f(x) }, (), c)
  }
}

///|
/// EConstr.iter_with_binders with a raising callback.
fn[A, E : Error] iter_with_binders_raise(
  sigma : EvarMap,
  g : (A) -> A,
  f : (A, @kernel.Constr) -> Unit raise E,
  n : A,
  c : @kernel.Constr,
) -> Unit raise E {
  let c = whd_evar(sigma, c)
  match c {
    Evar(evk, args) =>
      for a in expand_existential(sigma, (evk, args)) {
        f(n, a)
      }
    _ => kiter_with_binders_raise(g, f, n, c)
  }
}

///|
fn[E : Error] map_array_raise(
  f : (@kernel.Constr) -> @kernel.Constr raise E,
  a : Array[@kernel.Constr],
) -> Array[@kernel.Constr] raise E {
  let r = []
  let mut changed = false
  for x in a {
    let y = f(x)
    if !physical_equal(x, y) {
      changed = true
    }
    r.push(y)
  }
  if changed {
    r
  } else {
    a
  }
}

///|
/// Constr.map with a raising callback, preserving sharing.
fn[E : Error] kmap_raise(
  f : (@kernel.Constr) -> @kernel.Constr raise E,
  c : @kernel.Constr,
) -> @kernel.Constr raise E {
  match c {
    Rel(_)
    | Meta(_)
    | Var(_)
    | Sort(_)
    | Const(_)
    | Ind(_)
    | Construct(_)
    | Int(_)
    | Float(_)
    | String(_)
    | Evar(_) => c
    Cast(b, k, t) => {
      let b2 = f(b)
      let t2 = f(t)
      if physical_equal(b2, b) && physical_equal(t2, t) {
        c
      } else {
        Cast(b2, k, t2)
      }
    }
    Prod(na, t, b) => {
      let t2 = f(t)
      let b2 = f(b)
      if physical_equal(t2, t) && physical_equal(b2, b) {
        c
      } else {
        Prod(na, t2, b2)
      }
    }
    Lambda(na, t, b) => {
      let t2 = f(t)
      let b2 = f(b)
      if physical_equal(t2, t) && physical_equal(b2, b) {
        c
      } else {
        Lambda(na, t2, b2)
      }
    }
    LetIn(na, bo, t, b) => {
      let bo2 = f(bo)
      let t2 = f(t)
      let b2 = f(b)
      if physical_equal(bo2, bo) && physical_equal(t2, t) && physical_equal(b2, b) {
        c
      } else {
        LetIn(na, bo2, t2, b2)
      }
    }
    App(h, l) => {
      let h2 = f(h)
      let l2 = map_array_raise(f, l)
      if physical_equal(h2, h) && physical_equal(l2, l) {
        c
      } else {
        @kernel.mk_app(h2, l2)
      }
    }
    Proj(p, r, b) => {
      let b2 = f(b)
      if physical_equal(b2, b) {
        c
      } else {
        Proj(p, r, b2)
      }
    }
    Case(ci, u, pms, p, iv, b, bl) => {
      let pms2 = map_array_raise(f, pms)
      let pb = f(p.body)
      let iv2 = match iv {
        NoInvert => iv
        CaseInvert(indices) => {
          let i2 = map_array_raise(f, indices)
          if physical_equal(i2, indices) {
            iv
          } else {
            CaseInvert(i2)
          }
        }
      }
      let b2 = f(b)
      let mut bl_changed = false
      let bl2 = []
      for br in bl {
        let body = f(br.body)
        if physical_equal(body, br.body) {
          bl2.push(br)
        } else {
          bl_changed = true
          bl2.push(({ names: br.names, body } : @kernel.CaseBranch))
        }
      }
      if physical_equal(pms2, pms) &&
        physical_equal(pb, p.body) &&
        physical_equal(iv2, iv) &&
        physical_equal(b2, b) &&
        !bl_changed {
        c
      } else {
        Case(ci, u, pms2, { ..p, body: pb }, iv2, b2, if bl_changed {
          bl2
        } else {
          bl
        })
      }
    }
    Fix(fx) => {
      let tl = map_array_raise(f, fx.decl.types)
      let bl = map_array_raise(f, fx.decl.bodies)
      if physical_equal(tl, fx.decl.types) && physical_equal(bl, fx.decl.bodies) {
        c
      } else {
        Fix({ ..fx, decl: { names: fx.decl.names, types: tl, bodies: bl } })
      }
    }
    CoFix(fx) => {
      let tl = map_array_raise(f, fx.decl.types)
      let bl = map_array_raise(f, fx.decl.bodies)
      if physical_equal(tl, fx.decl.types) && physical_equal(bl, fx.decl.bodies) {
        c
      } else {
        CoFix({ ..fx, decl: { names: fx.decl.names, types: tl, bodies: bl } })
      }
    }
    Array(u, t, def, ty) => {
      let t2 = map_array_raise(f, t)
      let def2 = f(def)
      let ty2 = f(ty)
      if physical_equal(t2, t) && physical_equal(def2, def) && physical_equal(ty2, ty) {
        c
      } else {
        Array(u, t2, def2, ty2)
      }
    }
  }
}

///|
/// EConstr.map with a raising callback.
fn[E : Error] map_raise(
  sigma : EvarMap,
  f : (@kernel.Constr) -> @kernel.Constr raise E,
  c : @kernel.Constr,
) -> @kernel.Constr raise E {
  let c = whd_evar(sigma, c)
  match c {
    Evar(evk, args) => {
      let evi = sigma.find(evk)
      let ctx = evar_filtered_context(evi).to_array()
      let vals : Array[(String, @kernel.Constr?)] = []
      let mut args2 = args
      let mut changed = false
      for decl in ctx {
        match args2.view() {
          None => abort("map_raise: instance mismatch")
          Some((o, rest)) => {
            match o {
              Some(a) => {
                let a2 = f(a)
                if !physical_equal(a2, a) {
                  changed = true
                }
                vals.push((decl.id(), Some(a2)))
              }
              None => {
                let v : @kernel.Constr = Var(decl.id())
                let a2 = f(v)
                if !(a2 is Var(id) && id == decl.id()) {
                  changed = true
                  vals.push((decl.id(), Some(a2)))
                } else {
                  vals.push((decl.id(), None))
                }
              }
            }
            args2 = rest
          }
        }
      }
      if args2.view() is Some(_) {
        abort("map_raise: instance mismatch")
      }
      if !changed {
        return c
      }
      let mut res = @clib.SList::empty()
      for i = vals.length() - 1; i >= 0; i = i - 1 {
        let (id, o) = vals[i]
        res = match o {
          None => @clib.SList::default(res)
          Some(a) =>
            if a is Var(id2) && id2 == id {
              @clib.SList::default(res)
            } else {
              @clib.SList::cons(a, res)
            }
        }
      }
      Evar(evk, res)
    }
    _ => kmap_raise(f, c)
  }
}

///|
/// Context.Named.Declaration.exists
fn named_decl_exists(
  f : (@kernel.Constr) -> Bool,
  d : @kernel.NamedDecl,
) -> Bool {
  match d {
    NLocalAssum(_, _, ty) => f(ty)
    NLocalDef(_, _, c, ty) => f(c) || f(ty)
  }
}

///|
/// Context.Rel.fold_outside: folds from the outermost declaration.
fn[A] rel_fold_outside(
  f : (@kernel.RelDecl, A) -> A,
  ctx : @kernel.RelContext,
  init~ : A,
) -> A {
  let mut acc = init
  for d in ctx.oldest_first() {
    acc = f(d, acc)
  }
  acc
}

// Internal printers -----------------------------------------------------------

///|
/// Namespace for the OCaml module [Termops.Internal].
pub(all) struct Internal {}

///|
fn fallback_printer(
  _env : @kernel.Env,
  sigma : EvarMap,
  c : @kernel.Constr,
) -> @lib.Pp {
  Internal::debug_print_constr(sigma, c)
}

///|
let term_printer : Ref[(@kernel.Env, EvarMap, @kernel.Constr) -> @lib.Pp] = Ref(
  fallback_printer,
)

///|
/// Termops.Internal.debug_print_constr: raw printing of a term, with the
/// defined evars substituted.
pub fn Internal::debug_print_constr(
  sigma : EvarMap,
  c : @kernel.Constr,
) -> @lib.Pp {
  to_constr(abort_on_undefined_evars=false, sigma, c).debug_print()
}

///|
/// Termops.Internal.print_constr_env: pretty-print a term with the printer
/// registered by [set_print_constr] (the raw printer by default).
pub fn Internal::print_constr_env(
  env : @kernel.Env,
  sigma : EvarMap,
  t : @kernel.Constr,
) -> @lib.Pp {
  (term_printer.val)(env, sigma, t)
}

///|
/// Termops.Internal.set_print_constr
pub fn Internal::set_print_constr(
  f : (@kernel.Env, EvarMap, @kernel.Constr) -> @lib.Pp,
) -> Unit {
  term_printer.val = f
}

///|
fn pr_var_decl(
  env : @kernel.Env,
  sigma : EvarMap,
  decl : @kernel.NamedDecl,
) -> @lib.Pp {
  let pbody = match decl {
    NLocalAssum(_) => @lib.mt()
    NLocalDef(_, _, c, _) => {
      let pb = Internal::print_constr_env(env, sigma, c)
      @lib.str(" := ") + pb + @lib.cut()
    }
  }
  let pt = Internal::print_constr_env(env, sigma, decl.get_type())
  let ptyp = @lib.str(" : ") + pt
  @lib.str(decl.id()) + @lib.hov(0, pbody + ptyp)
}

///|
/// Termops.Internal.pr_rel_decl
pub fn Internal::pr_rel_decl(
  env : @kernel.Env,
  sigma : EvarMap,
  decl : @kernel.RelDecl,
) -> @lib.Pp {
  let pbody = match decl {
    LocalAssum(_) => @lib.mt()
    LocalDef(_, c, _) => {
      let pb = Internal::print_constr_env(env, sigma, c)
      @lib.str(":=") + @lib.spc() + pb + @lib.spc()
    }
  }
  let ptyp = Internal::print_constr_env(env, sigma, decl.get_type())
  match decl.name() {
    Anonymous =>
      @lib.hov(
        0,
        @lib.str("<>") + @lib.spc() + pbody + @lib.str(":") + @lib.spc() + ptyp,
      )
    Name(id) =>
      @lib.hov(
        0,
        @lib.str(id) + @lib.spc() + pbody + @lib.str(":") + @lib.spc() + ptyp,
      )
  }
}

///|
/// Termops.Internal.print_named_context
pub fn Internal::print_named_context(
  env : @kernel.Env,
  sigma : EvarMap,
) -> @lib.Pp {
  @lib.hv(
    0,
    env.fold_named_context(
      (env, _status, d, pps) => pps + @lib.ws(2) + pr_var_decl(env, sigma, d),
      init=@lib.mt(),
    ),
  )
}

///|
/// Termops.Internal.print_rel_context
pub fn Internal::print_rel_context(
  env : @kernel.Env,
  sigma : EvarMap,
) -> @lib.Pp {
  @lib.hv(
    0,
    env.fold_rel_context(
      (env, d, pps) => pps + @lib.ws(2) + Internal::pr_rel_decl(env, sigma, d),
      init=@lib.mt(),
    ),
  )
}

///|
/// Termops.Internal.print_env
pub fn Internal::print_env(env : @kernel.Env, sigma : EvarMap) -> @lib.Pp {
  let sign_env = env.fold_named_context(
    (env, _status, d, pps) => pps + @lib.fnl() + pr_var_decl(env, sigma, d),
    init=@lib.mt(),
  )
  let db_env = env.fold_rel_context(
    (env, d, pps) => pps + @lib.fnl() + Internal::pr_rel_decl(env, sigma, d),
    init=@lib.mt(),
  )
  sign_env + db_env
}

///|
/// Termops.Internal.print_kconstr: [print_constr_env], with the failures of
/// the printer turned into an "EXCEPTION" message. MoonBit printers cannot
/// raise, so this is [print_constr_env].
pub fn Internal::print_kconstr(
  env : @kernel.Env,
  sigma : EvarMap,
  a : @kernel.Constr,
) -> @lib.Pp {
  Internal::print_constr_env(env, sigma, a)
}

// Environments and evar printing ----------------------------------------------

///|
/// Termops.vars_of_env: the identifiers bound in [env] (named and named rel
/// declarations).
pub fn vars_of_env(env : @kernel.Env) -> @sorted_set.SortedSet[String] {
  let s = env.named_context_val().ids()
  rel_fold_outside(
    (decl, s) => {
      match decl.name() {
        Name(id) => s.insert(id)
        Anonymous => s
      }
    },
    env.rel_context(),
    init=s,
  )
}

///|
/// Termops.pr_global_env
pub fn pr_global_env(
  env : @kernel.Env,
  g : @kernel.GlobRef,
) -> @lib.Pp raise @library.NotFound {
  @library.Nametab::pr_global_env(vars_of_env(env), g)
}

///|
/// Termops.evar_suggested_name: a name for the undefined evar [evk], from
/// its name, its source or the head of its type; homonymous evars are
/// numbered.
pub fn evar_suggested_name(
  env : @kernel.Env,
  sigma : EvarMap,
  evk : Int,
) -> String {
  fn base_id(evk2 : Int, evi : EvarInfo) -> String {
    match sigma.evar_ident(evk2) {
      Some(id) => id.basename
      None =>
        match evar_source(evi).1 {
          ImplicitArg(_, (_, id), _) => id
          VarInstance(id) => id
          QuestionMark({ qm_name: Name(id), .. }) => id
          GoalEvar => "Goal"
          _ => {
            let env = env.reset_with_named_context(evar_hyps(evi))
            id_of_name_using_hdchar(env, sigma, evar_concl(evi), Anonymous)
          }
        }
    }
  }
  let names : Array[(Int, String)] = []
  for k, evi in sigma.undefined_map() {
    names.push((k, base_id(k, evi)))
  }
  let id = match names.search_by(p => p.0 == evk) {
    Some(i) => names[i].1
    None => abort("evar_suggested_name: Not_found")
  }
  let mut seen = false
  let mut n = 0
  for p in names {
    let (evk2, id2) = p
    if seen {
      ()
    } else if evk == evk2 {
      seen = true
    } else if id == id2 {
      n = n + 1
    }
  }
  if n == 0 {
    id
  } else {
    add_suffix(id, (n - 1).to_string())
  }
}

///|
/// Termops.evar_string
pub fn evar_string(env : @kernel.Env, sigma : EvarMap, evk : Int) -> String {
  match sigma.evar_ident(evk) {
    Some(id) => @library.string_of_path(id)
    None => evar_suggested_name(env, sigma, evk)
  }
}

///|
/// Termops.pr_existential_key
pub fn pr_existential_key(
  env : @kernel.Env,
  sigma : EvarMap,
  evk : Int,
) -> @lib.Pp {
  match sigma.evar_ident(evk) {
    None => @lib.str("?") + @lib.str(evar_suggested_name(env, sigma, evk))
    Some(id) => @lib.str("?") + @library.pr_path(id)
  }
}

///|
fn pr_decl(
  env : @kernel.Env,
  sigma : EvarMap,
  decl : @kernel.NamedDecl,
  ok : Bool,
) -> @lib.Pp {
  match decl {
    NLocalAssum(id, _, _) =>
      if ok {
        @lib.str(id)
      } else {
        @lib.str("{") + @lib.str(id) + @lib.str("}")
      }
    NLocalDef(id, _, c, _) =>
      @lib.str(if ok { "(" } else { "{" }) +
      @lib.str(id) +
      @lib.str(":=") +
      Internal::print_kconstr(env, sigma, c) +
      @lib.str(if ok { ")" } else { "}" })
  }
}

///|
fn pr_evar_source(
  env : @kernel.Env,
  sigma : EvarMap,
  k : EvarKind,
) -> @lib.Pp raise @library.NotFound {
  match k {
    NamedHole(id) => @lib.str(id)
    QuestionMark(_) => @lib.str("underscore")
    CasesType(false) => @lib.str("pattern-matching return predicate")
    CasesType(true) => @lib.str("subterm of pattern-matching return predicate")
    BinderType(Name(id)) => @lib.str("type of ") + @lib.str(id)
    BinderType(Anonymous) => @lib.str("type of anonymous binder")
    EvarType(ido, evk) => {
      let pp = match ido {
        Some(id) => @lib.str("?") + @lib.str(id)
        None =>
          if sigma.is_undefined(evk) {
            pr_existential_key(env, sigma, evk)
          } else {
            // defined
            @lib.str("an internal placeholder")
          }
      }
      @lib.str("type of ") + pp
    }
    ImplicitArg(c, (_, id), _) =>
      @lib.str("parameter ") +
      @lib.str(id) +
      @lib.spc() +
      @lib.str("of") +
      @lib.spc() +
      pr_global_env(env, c)
    InternalHole => @lib.str("internal placeholder")
    TomatchTypeParameter(ind, n) =>
      @lib.pr_nth(n) +
      @lib.str(" argument of type ") +
      pr_global_env(env, IndRef(ind))
    GoalEvar => @lib.str("goal evar")
    ImpossibleCase => @lib.str("type of impossible pattern-matching clause")
    MatchingVar(_) => @lib.str("matching variable")
    VarInstance(id) => @lib.str("instance of ") + @lib.str(id)
    SubEvar(where_, evk) =>
      (match where_ {
        None => @lib.str("subterm of ")
        Some(Body) => @lib.str("body of ")
        Some(Domain) => @lib.str("domain of ")
        Some(Codomain) => @lib.str("codomain of ")
      }) +
      @lib.str("?X" + evk.to_string())
    RewriteRulePattern(Anonymous) => @lib.str("anonymous pattern variable")
    RewriteRulePattern(Name(id)) => @lib.str("pattern variable ") + @lib.str(id)
  }
}

///|
/// Termops.pr_evar_info
pub fn pr_evar_info(
  env : @kernel.Env,
  sigma : EvarMap,
  evi : EvarInfo,
) -> @lib.Pp raise @library.NotFound {
  let ctx = evar_context(evi).to_array()
  let phyps = match evar_filter(evi).repr() {
    None => {
      let ds = ctx.map(c => (c, true))
      ds.rev_in_place()
      @lib.prvect_with_sep(@lib.spc, (d : (@kernel.NamedDecl, Bool)) => pr_decl(env, sigma, d.0, d.1), ds[:])
    }
    Some(filter) =>
      if filter.length() != ctx.length() {
        @lib.str("Ill-formed filtered context")
      } else {
        let ds = ctx.mapi((i, c) => (c, filter[i]))
        ds.rev_in_place()
        @lib.prvect_with_sep(
          @lib.spc,
          (d : (@kernel.NamedDecl, Bool)) => pr_decl(env, sigma, d.0, d.1),
          ds[:],
        )
      }
  }
  let pb = match evar_body(evi) {
    EvarEmpty => Internal::print_kconstr(env, sigma, evar_concl(evi))
    EvarDefined(c) => @lib.str("=> ") + Internal::print_kconstr(env, sigma, c)
  }
  let candidates = match evar_body(evi) {
    EvarEmpty =>
      match evar_candidates(evi) {
        None => @lib.mt()
        Some(l) =>
          @lib.spc() +
          @lib.str("{") +
          @lib.prvect_with_sep(
            () => @lib.str("|"),
            c => Internal::print_kconstr(env, sigma, c),
            l[:],
          ) +
          @lib.str("}")
      }
    _ => @lib.mt()
  }
  let src = @lib.str("(") +
    pr_evar_source(env, sigma, evar_source(evi).1) +
    @lib.str(")")
  @lib.hov(
    2,
    @lib.str("[") +
    phyps +
    @lib.spc() +
    @lib.str("|-") +
    @lib.spc() +
    pb +
    @lib.str("]") +
    candidates +
    @lib.spc() +
    src,
  )
}

///|
fn compute_evar_dependency_graph(
  sigma : EvarMap,
) -> @sorted_map.SortedMap[Int, @sorted_set.SortedSet[Int]] {
  sigma.fold(
    (evk, evi, acc) => match evar_body(evi) {
      EvarEmpty => acc
      EvarDefined(c) => {
        let mut acc = acc
        for evk2 in evars_of_term(sigma, c) {
          let tab = acc.get(evk2).unwrap_or(@sorted_set.SortedSet::empty())
          acc = acc.insert(evk2, tab.insert(evk))
        }
        acc
      }
    },
    @sorted_map.SortedMap::empty(),
  )
}

///|
fn evar_dependency_closure(
  n : Int,
  sigma : EvarMap,
) -> Array[(Int, EvarInfo)] {
  let graph = compute_evar_dependency_graph(sigma)
  let mut n = n
  let mut curr : @sorted_set.SortedSet[Int] = @sorted_set.SortedSet::empty()
  for k, _ in sigma.undefined_map() {
    curr = curr.insert(k)
  }
  let mut accu : @sorted_set.SortedSet[Int] = @sorted_set.SortedSet::empty()
  while n != 0 {
    let mut ncurr : @sorted_set.SortedSet[Int] = @sorted_set.SortedSet::empty()
    for evk in curr {
      match graph.get(evk) {
        Some(deps) => ncurr = ncurr.union(deps)
        None => ()
      }
    }
    accu = curr.union(accu)
    curr = ncurr
    n = n - 1
  }
  let deps = curr.union(accu)
  deps.to_array().map(ev => (ev, sigma.find(ev)))
}

///|
fn has_no_evar(sigma : EvarMap) -> Bool {
  sigma.fold((_, _, acc) => acc + 1, 0) == 0
}

///|
/// Termops.pr_evd_level
pub fn pr_evd_level(sigma : EvarMap, l : @kernel.Level) -> @lib.Pp {
  sigma.ustate().pr_uctx_level(l)
}

///|
/// Termops.pr_evd_qglobal
pub fn pr_evd_qglobal(sigma : EvarMap, q : @kernel.QGlobal) -> @lib.Pp {
  sigma.ustate().pr_uctx_qglobal(q)
}

///|
/// Termops.pr_evd_qvar
pub fn pr_evd_qvar(sigma : EvarMap, q : @kernel.QVar) -> @lib.Pp {
  sigma.ustate().pr_uctx_qvar(q)
}

///|
/// Termops.pr_evd_quality
pub fn pr_evd_quality(sigma : EvarMap, q : @kernel.Quality) -> @lib.Pp {
  pr_quality(sigma.quality_printer(), q)
}

///|
/// Termops.reference_of_level
pub fn reference_of_level(
  sigma : EvarMap,
  l : @kernel.Level,
) -> @lib.CAst[@library.FullPath]? {
  sigma.ustate().qualid_of_level(l)
}

///|
/// Termops.pr_evar_universe_context (deprecated: [UState::pr]).
pub fn pr_evar_universe_context(u : UState) -> @lib.Pp {
  u.pr()
}

///|
fn print_env_short(env : @kernel.Env, sigma : EvarMap) -> @lib.Pp {
  let pr_rel_decl = (d : @kernel.RelDecl) => match d {
    LocalAssum(n, _) => @lib.str(n.name.to_string())
    LocalDef(n, b, _) =>
      @lib.str("(") +
      @lib.str(n.name.to_string()) +
      @lib.str(" := ") +
      Internal::print_kconstr(env, sigma, b) +
      @lib.str(")")
  }
  let pr_named_decl = (d : @kernel.NamedDecl) => pr_rel_decl(d.to_rel_decl())
  let nc = env.named_context().rev()
  let rc = env.rel_context().decls.rev()
  @lib.str("[") +
  @lib.pr_sequence(pr_named_decl, nc) +
  @lib.str("]") +
  @lib.spc() +
  @lib.str("[") +
  @lib.pr_sequence(pr_rel_decl, rc) +
  @lib.str("]")
}

///|
/// Termops.pr_evar_constraints
pub fn pr_evar_constraints(
  sigma : EvarMap,
  pbs : @list.List[EvarConstraint],
) -> @lib.Pp {
  let pr_evconstr = (pb : EvarConstraint) => {
    let (pbty, env, t1, t2) = pb
    // Give names to every de Bruijn variable of the conversion problem.
    let env = make_all_name_different(env, sigma)
    @lib.hov(
      2,
      @lib.hov(2, print_env_short(env, sigma)) +
      @lib.spc() +
      @lib.str("|-") +
      @lib.spc() +
      Internal::print_kconstr(env, sigma, t1) +
      @lib.spc() +
      @lib.str(
        match pbty {
          CONV => "=="
          CUMUL => "<="
        },
      ) +
      @lib.spc() +
      Internal::print_kconstr(env, sigma, t2),
    )
  }
  @lib.prlist_with_sep(@lib.fnl, pr_evconstr, pbs)
}

///|
fn pr_evar_map_gen(
  with_univs : Bool,
  pr_evars : (EvarMap) -> @lib.Pp raise @library.NotFound,
  sigma : EvarMap,
) -> @lib.Pp raise @library.NotFound {
  let uvs = sigma.ustate()
  let (_, conv_pbs) = sigma.extract_all_conv_pbs()
  let evs = if has_no_evar(sigma) {
    @lib.mt()
  } else {
    pr_evars(sigma) + @lib.fnl()
  }
  let svs = if with_univs { uvs.pr() } else { @lib.mt() }
  let cstrs = if conv_pbs.is_empty() {
    @lib.mt()
  } else {
    @lib.str("CONSTRAINTS:") +
    @lib.brk(0, 1) +
    pr_evar_constraints(sigma, conv_pbs) +
    @lib.fnl()
  }
  let pr_evset = (s : @sorted_set.SortedSet[Int]) => @lib.prvect_with_sep(
    @lib.spc,
    (e : Int) => @lib.str("?X" + e.to_string()),
    s.to_array()[:],
  )
  let typeclasses = {
    let evars = sigma.get_typeclass_evars()
    if evars.is_empty() {
      @lib.mt()
    } else {
      @lib.str("TYPECLASSES:") + @lib.brk(0, 1) + pr_evset(evars) + @lib.fnl()
    }
  }
  let obligations = {
    let evars = sigma.get_obligation_evars()
    if evars.is_empty() {
      @lib.mt()
    } else {
      @lib.str("OBLIGATIONS:") + @lib.brk(0, 1) + pr_evset(evars) + @lib.fnl()
    }
  }
  let shelf = @lib.str("SHELF:") +
    @lib.brk(0, 1) +
    sigma.pr_shelf() +
    @lib.fnl()
  let future_goals = @lib.str("FUTURE GOALS STACK:") +
    @lib.brk(0, 1) +
    sigma.pr_future_goals_stack() +
    @lib.fnl()
  evs + svs + cstrs + typeclasses + obligations + shelf + future_goals
}

///|
fn pr_evar_list_t(
  env : @kernel.Env,
  sigma : EvarMap,
  l : Array[(Int, EvarInfo)],
) -> @lib.Pp raise @library.NotFound {
  let pr_alias = (ev : Int) => match sigma.is_aliased_evar(ev) {
    None => @lib.mt()
    Some(ev2) =>
      @lib.str(" (aliased to ") + @lib.str("?X" + ev2.to_string()) + @lib.str(")")
  }
  let items : Array[@lib.Pp] = []
  for p in l {
    let (ev, evi) = p
    items.push(
      @lib.h(
        @lib.str("?X" + ev.to_string()) +
        @lib.str("==") +
        pr_evar_info(env, sigma, evi) +
        pr_alias(ev) +
        (match evar_body(evi) {
          EvarEmpty =>
            @lib.str(" {") + pr_existential_key(env, sigma, ev) + @lib.str("}")
          EvarDefined(_) => @lib.mt()
        }),
      ),
    )
  }
  @lib.hv(0, @lib.prvect_with_sep(@lib.fnl, x => x, items[:]))
}

///|
fn evd_to_list(d : EvarMap) -> Array[(Int, EvarInfo)] {
  // Defined evars first (in decreasing order), then undefined ones, the
  // whole list being reversed as in OCaml.
  let l : Array[(Int, EvarInfo)] = []
  d.fold(
    (evk, evi, _) => match evar_body(evi) {
      EvarDefined(_) => l.push((evk, evi))
      EvarEmpty => ()
    },
    (),
  )
  d.fold(
    (evk, evi, _) => match evar_body(evi) {
      EvarEmpty => l.push((evk, evi))
      EvarDefined(_) => ()
    },
    (),
  )
  l.rev_in_place()
  l
}

///|
fn pr_evar_by_depth(
  depth : Int?,
  env : @kernel.Env,
  sigma : EvarMap,
) -> @lib.Pp raise @library.NotFound {
  match depth {
    None =>
      @lib.str("EVARS:") +
      @lib.brk(0, 1) +
      pr_evar_list_t(env, sigma, evd_to_list(sigma)) +
      @lib.fnl()
    Some(n) =>
      @lib.str("UNDEFINED EVARS:") +
      (if n == 0 {
        @lib.mt()
      } else {
        @lib.str(" (+level ") + @lib.int(n) + @lib.str(" closure):")
      }) +
      @lib.brk(0, 1) +
      pr_evar_list_t(env, sigma, evar_dependency_closure(n, sigma)) +
      @lib.fnl()
  }
}

///|
fn pr_evar_by_filter(
  filter : (Int, EvarInfo) -> Bool,
  env : @kernel.Env,
  sigma : EvarMap,
) -> @lib.Pp raise @library.NotFound {
  let elts : Array[(Int, EvarInfo)] = []
  sigma.fold((evk, evi, _) => elts.push((evk, evi)), ())
  let defined = elts.filter(p => evar_body(p.1) is EvarDefined(_) &&
    filter(p.0, p.1))
  let undefined = elts.filter(p => evar_body(p.1) is EvarEmpty &&
    filter(p.0, p.1))
  let prdef = if defined.is_empty() {
    @lib.mt()
  } else {
    @lib.str("DEFINED EVARS:") +
    @lib.brk(0, 1) +
    pr_evar_list_t(env, sigma, defined)
  }
  let prundef = if undefined.is_empty() {
    @lib.mt()
  } else {
    @lib.str("UNDEFINED EVARS:") +
    @lib.brk(0, 1) +
    pr_evar_list_t(env, sigma, undefined)
  }
  prdef + prundef
}

///|
/// Termops.pr_evar_map: [depth = None] prints all evars, [Some(n)] the
/// undefined ones and the closure of depth [n] of their dependencies.
pub fn pr_evar_map(
  with_univs? : Bool = true,
  depth : Int?,
  env : @kernel.Env,
  sigma : EvarMap,
) -> @lib.Pp raise @library.NotFound {
  pr_evar_map_gen(with_univs, sigma => pr_evar_by_depth(depth, env, sigma), sigma)
}

///|
/// Termops.pr_evar_map_filter
pub fn pr_evar_map_filter(
  with_univs? : Bool = true,
  filter : (Int, EvarInfo) -> Bool,
  env : @kernel.Env,
  sigma : EvarMap,
) -> @lib.Pp raise @library.NotFound {
  pr_evar_map_gen(
    with_univs,
    sigma => pr_evar_by_filter(filter, env, sigma),
    sigma,
  )
}

// Instances, contexts -----------------------------------------------------------

///|
/// Termops.rel_vect: [|Rel (n+m);...;Rel(n+1)|]
pub fn rel_vect(n : Int, m : Int) -> Array[@kernel.Constr] {
  Array::makei(m, i => Rel(n + m - i))
}

///|
/// Termops.rel_list: [Rel (n+m);...;Rel(n+1)]
pub fn rel_list(n : Int, m : Int) -> @list.List[@kernel.Constr] {
  let mut l : @list.List[@kernel.Constr] = @list.List([])
  for p = 1; p <= m; p = p + 1 {
    l = l.prepend(mk_rel(n + p))
  }
  l
}

///|
/// Termops.push_rel_assum
pub fn push_rel_assum(
  xt : (@kernel.BinderAnnot, @kernel.Constr),
  env : @kernel.Env,
) -> @kernel.Env {
  push_rel(LocalAssum(xt.0, xt.1), env)
}

///|
/// Termops.push_rels_assum: the list is most recent first.
pub fn push_rels_assum(
  assums : @list.List[(@kernel.BinderAnnot, @kernel.Constr)],
  env : @kernel.Env,
) -> @kernel.Env {
  env.push_rel_context({
    decls: assums.map(xt => (LocalAssum(xt.0, xt.1) : @kernel.RelDecl)),
  })
}

///|
/// Termops.lookup_rel_id: the index, body and type of the innermost
/// declaration named [id].
pub fn lookup_rel_id(
  id : String,
  sign : @kernel.RelContext,
) -> (Int, @kernel.Constr?, @kernel.Constr) raise @library.NotFound {
  let mut n = 1
  for decl in sign.decls {
    if decl.name() is Name(id2) && id2 == id {
      return (n, decl.get_value(), decl.get_type())
    }
    n = n + 1
  }
  raise @library.NotFound
}

///|
/// Term.mkNamedProd_wo_LetIn on kernel terms.
fn mk_named_prod_wo_letin_constr(
  decl : @kernel.NamedDecl,
  c : @kernel.Constr,
) -> @kernel.Constr {
  match decl {
    NLocalAssum(id, r, t) =>
      Prod(
        { name: Name(id), relevance: r },
        t,
        @kernel.subst_vars([id], c),
      )
    NLocalDef(id, _, b, _) => @kernel.subst1(b, @kernel.subst_vars([id], c))
  }
}

///|
/// Termops.it_mkNamedProd_wo_LetIn (on kernel terms; the context is most
/// recent first).
pub fn it_mk_named_prod_wo_letin_constr(
  init : @kernel.Constr,
  ctx : @list.List[@kernel.NamedDecl],
) -> @kernel.Constr {
  ctx.fold(init~, (c, d) => mk_named_prod_wo_letin_constr(d, c))
}

///|
/// Termops.it_mkLambda_or_LetIn_from_no_LetIn: ad hoc version reinserting
/// let-ins, assuming the body is defined in the context where the let-ins
/// are expanded.
pub fn it_mk_lambda_or_letin_from_no_letin(
  c : @kernel.Constr,
  decls : @kernel.RelContext,
) -> @kernel.Constr {
  let ds = decls.oldest_first()
  fn aux(k : Int, i : Int, c : @kernel.Constr) -> @kernel.Constr {
    if i >= ds.length() {
      c
    } else {
      match ds[i] {
        LocalDef(na, b, t) =>
          LetIn(na, b, t, aux(k - 1, i + 1, @kernel.liftn(1, k, c)))
        LocalAssum(na, t) => Lambda(na, t, aux(k - 1, i + 1, c))
      }
    }
  }

  aux(ds.length(), 0, c)
}

// Head manipulations -----------------------------------------------------------

///|
/// Termops.strip_head_cast: strips head casts and flattens head applications.
pub fn strip_head_cast(sigma : EvarMap, c : @kernel.Constr) -> @kernel.Constr {
  match kind(sigma, c) {
    App(f, cl) => {
      let mut f = f
      let mut cl2 = cl
      while true {
        match kind(sigma, f) {
          App(g, cl1) => {
            f = g
            cl2 = cl1 + cl2
          }
          Cast(c, _, _) => f = c
          _ => break
        }
      }
      if cl2.length() == 0 {
        f
      } else {
        mk_app_e(f, cl2)
      }
    }
    Cast(c, _, _) => strip_head_cast(sigma, c)
    _ => c
  }
}

///|
/// Termops.drop_extra_implicit_args: removes trailing evar arguments.
pub fn drop_extra_implicit_args(
  sigma : EvarMap,
  c : @kernel.Constr,
) -> @kernel.Constr {
  match kind(sigma, c) {
    App(f, args) if is_evar(sigma, args[args.length() - 1]) =>
      drop_extra_implicit_args(
        sigma,
        mk_app_e(f, args[0:args.length() - 1].to_owned()),
      )
    _ => c
  }
}

///|
/// Termops.last_arg
pub fn last_arg(sigma : EvarMap, c : @kernel.Constr) -> @kernel.Constr {
  match kind(sigma, c) {
    App(_, cl) => cl[cl.length() - 1]
    _ => abort("Anomaly: last_arg.")
  }
}

///|
/// Termops.adjust_app_list_size
pub fn adjust_app_list_size(
  f1 : @kernel.Constr,
  l1 : @list.List[@kernel.Constr],
  f2 : @kernel.Constr,
  l2 : @list.List[@kernel.Constr],
) -> (
  @kernel.Constr,
  @list.List[@kernel.Constr],
  @kernel.Constr,
  @list.List[@kernel.Constr],
) {
  let len1 = l1.length()
  let len2 = l2.length()
  if len1 == len2 {
    (f1, l1, f2, l2)
  } else if len1 < len2 {
    let extras = l2.take(len2 - len1)
    let restl2 = l2.drop(len2 - len1)
    (f1, l1, applist(f2, extras), restl2)
  } else {
    let extras = l1.take(len1 - len2)
    let restl1 = l1.drop(len1 - len2)
    (applist(f1, extras), restl1, f2, l2)
  }
}

///|
/// Termops.adjust_app_array_size
pub fn adjust_app_array_size(
  f1 : @kernel.Constr,
  l1 : Array[@kernel.Constr],
  f2 : @kernel.Constr,
  l2 : Array[@kernel.Constr],
) -> (@kernel.Constr, Array[@kernel.Constr], @kernel.Constr, Array[@kernel.Constr]) {
  let len1 = l1.length()
  let len2 = l2.length()
  if len1 == len2 {
    (f1, l1, f2, l2)
  } else if len1 < len2 {
    let k = len2 - len1
    (f1, l1, mk_app_e(f2, l2[0:k].to_owned()), l2[k:].to_owned())
  } else {
    let k = len1 - len2
    (mk_app_e(f1, l1[0:k].to_owned()), l1[k:].to_owned(), f2, l2)
  }
}

// Generic iterators ------------------------------------------------------------

///|
/// EConstr.annotate_case: the case node with the return clause and the
/// branches decomposed into their typed contexts and bodies.
pub fn annotate_case(
  env : @kernel.Env,
  sigma : EvarMap,
  c : @kernel.Constr,
) -> (
  @kernel.CaseInfo,
  @kernel.Instance,
  Array[@kernel.Constr],
  ((@kernel.RelContext, @kernel.Constr), @kernel.Relevance),
  @kernel.CaseInvert,
  @kernel.Constr,
  Array[(@kernel.RelContext, @kernel.Constr)],
) {
  match c {
    Case(ci, u, pms, _, iv, scrut, _) => {
      let ec = expand_case_e(env, sigma, c)
      // Too bad we need to fetch this data in the environment, should be in
      // the case_info instead.
      let (_, mip) = @kernel.lookup_mind_specif(env, ci.ind)
      let p = decompose_lambda_n_decls_e(sigma, mip.mind_nrealdecls + 1, ec.ret)
      let bl = ec.branches.mapi((i, b) => decompose_lambda_n_decls_e(
        sigma,
        ci.cstr_ndecls[i],
        b,
      ))
      (ci, u, pms, (p, ec.ret_relevance), iv, scrut, bl)
    }
    _ => abort("annotate_case: not a case")
  }
}

///|
/// Termops.fold_rec_types
fn[A] fold_rec_types(
  g : (@kernel.RelDecl, A) -> A,
  decl : @kernel.RecDecl,
  e : A,
) -> A {
  let mut e = e
  for i, na in decl.names {
    e = g(LocalAssum(na, @kernel.lift(i, decl.types[i])), e)
  }
  e
}

///|
fn[A] fold_ctx_outside(
  g : (@kernel.RelDecl, A) -> A,
  ctx : @kernel.RelContext,
  l : A,
) -> A {
  rel_fold_outside(g, ctx, init=l)
}

///|
fn arrays_phys_eq(a : Array[@kernel.Constr], b : Array[@kernel.Constr]) -> Bool {
  if a.length() != b.length() {
    return false
  }
  for i, x in a {
    if !physical_equal(x, b[i]) {
      return false
    }
  }
  true
}

///|
fn map_invert_e(
  f : (@kernel.Constr) -> @kernel.Constr,
  iv : @kernel.CaseInvert,
) -> @kernel.CaseInvert {
  match iv {
    NoInvert => iv
    CaseInvert(indices) => {
      let indices2 = indices.map(f)
      if arrays_phys_eq(indices, indices2) {
        iv
      } else {
        CaseInvert(indices2)
      }
    }
  }
}

///|
/// Termops.map_constr_with_binders_left_to_right: maps [f(l, _)] on the
/// immediate subterms of [c], left to right, [g] updating [l] at each binder
/// traversal. Applications are split so that partial applications are
/// visited as subterms.
pub fn[A] map_constr_with_binders_left_to_right(
  env : @kernel.Env,
  sigma : EvarMap,
  g : (@kernel.RelDecl, A) -> A,
  f : (A, @kernel.Constr) -> @kernel.Constr,
  l : A,
  c : @kernel.Constr,
) -> @kernel.Constr {
  let c = kind(sigma, c)
  match c {
    Rel(_)
    | Meta(_)
    | Var(_)
    | Sort(_)
    | Const(_)
    | Ind(_)
    | Construct(_)
    | Int(_)
    | Float(_)
    | String(_) => c
    Cast(b, k, t) => {
      let b2 = f(l, b)
      let t2 = f(l, t)
      if physical_equal(b2, b) && physical_equal(t2, t) {
        c
      } else {
        Cast(b2, k, t2)
      }
    }
    Prod(na, t, b) => {
      let t2 = f(l, t)
      let b2 = f(g(LocalAssum(na, t), l), b)
      if physical_equal(t2, t) && physical_equal(b2, b) {
        c
      } else {
        Prod(na, t2, b2)
      }
    }
    Lambda(na, t, b) => {
      let t2 = f(l, t)
      let b2 = f(g(LocalAssum(na, t), l), b)
      if physical_equal(t2, t) && physical_equal(b2, b) {
        c
      } else {
        Lambda(na, t2, b2)
      }
    }
    LetIn(na, bo, t, b) => {
      let bo2 = f(l, bo)
      let t2 = f(l, t)
      let b2 = f(g(LocalDef(na, bo, t), l), b)
      if physical_equal(bo2, bo) && physical_equal(t2, t) && physical_equal(b2, b) {
        c
      } else {
        LetIn(na, bo2, t2, b2)
      }
    }
    App(_, al) if al.length() == 0 => abort("map_constr_with_binders_left_to_right")
    App(t, al) => {
      // Special treatment to be able to recognize partially applied subterms
      let a = al[al.length() - 1]
      let app = mk_app_e(t, al[0:al.length() - 1].to_owned())
      let app2 = f(l, app)
      let a2 = f(l, a)
      if physical_equal(app2, app) && physical_equal(a2, a) {
        c
      } else {
        mk_app_e(app2, [a2])
      }
    }
    Proj(p, r, b) => {
      let b2 = f(l, b)
      if physical_equal(b2, b) {
        c
      } else {
        Proj(p, r, b2)
      }
    }
    Evar(_) => {
      let ev = dest_evar(sigma, c) catch { _ => abort("unreachable") }
      let ev2 = map_existential(sigma, x => f(l, x), ev)
      if physical_equal(ev2.1, ev.1) {
        c
      } else {
        mk_evar(ev2)
      }
    }
    Case(ci, u, pms, p, iv, b, bl) => {
      let (_, _, _, (p0, _), _, _, bl0) = annotate_case(env, sigma, c)
      let f_ctx = (
        nas : Array[@kernel.BinderAnnot],
        body : @kernel.Constr,
        ctx : @kernel.RelContext,
        c0 : @kernel.Constr,
      ) => {
        let c2 = f(fold_ctx_outside(g, ctx, l), c0)
        if physical_equal(c2, c0) {
          (nas, body, false)
        } else {
          (nas, c2, true)
        }
      }
      // In v8 concrete syntax, predicate is after the term to match!
      let b2 = f(l, b)
      let pms2 = pms.map(x => f(l, x))
      let (_, pbody2, pchanged) = f_ctx(p.names, p.body, p0.0, p0.1)
      let iv2 = map_invert_e(x => f(l, x), iv)
      let bl2 = bl.mapi((i, br) => {
        let (_, body2, ch) = f_ctx(br.names, br.body, bl0[i].0, bl0[i].1)
        if ch {
          ({ names: br.names, body: body2 } : @kernel.CaseBranch)
        } else {
          br
        }
      })
      let bl_same = bl2.iter().zip(bl.iter()).all(p => physical_equal(p.0, p.1))
      if physical_equal(b2, b) &&
        arrays_phys_eq(pms2, pms) &&
        !pchanged &&
        physical_equal(iv2, iv) &&
        bl_same {
        c
      } else {
        Case(ci, u, pms2, { ..p, body: pbody2 }, iv2, b2, bl2)
      }
    }
    Fix(fx) => {
      let l2 = fold_rec_types(g, fx.decl, l)
      let tl2 = []
      let bl2 = []
      for i, t in fx.decl.types {
        tl2.push(f(l, t))
        bl2.push(f(l2, fx.decl.bodies[i]))
      }
      if arrays_phys_eq(fx.decl.types, tl2) && arrays_phys_eq(fx.decl.bodies, bl2) {
        c
      } else {
        Fix({ ..fx, decl: { names: fx.decl.names, types: tl2, bodies: bl2 } })
      }
    }
    CoFix(fx) => {
      let l2 = fold_rec_types(g, fx.decl, l)
      let tl2 = []
      let bl2 = []
      for i, t in fx.decl.types {
        tl2.push(f(l, t))
        bl2.push(f(l2, fx.decl.bodies[i]))
      }
      if arrays_phys_eq(fx.decl.types, tl2) && arrays_phys_eq(fx.decl.bodies, bl2) {
        c
      } else {
        CoFix({ ..fx, decl: { names: fx.decl.names, types: tl2, bodies: bl2 } })
      }
    }
    Array(u, t, def, ty) => {
      let t2 = t.map(x => f(l, x))
      let def2 = f(l, def)
      let ty2 = f(l, ty)
      if physical_equal(def2, def) && arrays_phys_eq(t2, t) && physical_equal(ty2, ty) {
        c
      } else {
        Array(u, t2, def2, ty2)
      }
    }
  }
}

///|
/// Termops.map_constr_with_full_binders (strong map).
pub fn[A] map_constr_with_full_binders(
  env : @kernel.Env,
  sigma : EvarMap,
  g : (@kernel.RelDecl, A) -> A,
  f : (A, @kernel.Constr) -> @kernel.Constr,
  l : A,
  cstr : @kernel.Constr,
) -> @kernel.Constr {
  let cstr = kind(sigma, cstr)
  match cstr {
    Rel(_)
    | Meta(_)
    | Var(_)
    | Sort(_)
    | Const(_)
    | Ind(_)
    | Construct(_)
    | Int(_)
    | Float(_)
    | String(_) => cstr
    Cast(c, k, t) => {
      let c2 = f(l, c)
      let t2 = f(l, t)
      if physical_equal(c, c2) && physical_equal(t, t2) {
        cstr
      } else {
        Cast(c2, k, t2)
      }
    }
    Prod(na, t, c) => {
      let t2 = f(l, t)
      let c2 = f(g(LocalAssum(na, t), l), c)
      if physical_equal(t, t2) && physical_equal(c, c2) {
        cstr
      } else {
        Prod(na, t2, c2)
      }
    }
    Lambda(na, t, c) => {
      let t2 = f(l, t)
      let c2 = f(g(LocalAssum(na, t), l), c)
      if physical_equal(t, t2) && physical_equal(c, c2) {
        cstr
      } else {
        Lambda(na, t2, c2)
      }
    }
    LetIn(na, b, t, c) => {
      let b2 = f(l, b)
      let t2 = f(l, t)
      let c2 = f(g(LocalDef(na, b, t), l), c)
      if physical_equal(b, b2) && physical_equal(t, t2) && physical_equal(c, c2) {
        cstr
      } else {
        LetIn(na, b2, t2, c2)
      }
    }
    App(c, al) => {
      let c2 = f(l, c)
      let al2 = al.map(x => f(l, x))
      if physical_equal(c, c2) && arrays_phys_eq(al, al2) {
        cstr
      } else {
        mk_app_e(c2, al2)
      }
    }
    Proj(p, r, c) => {
      let c2 = f(l, c)
      if physical_equal(c2, c) {
        cstr
      } else {
        Proj(p, r, c2)
      }
    }
    Evar(evk, args) => {
      let ev2 = map_existential(sigma, x => f(l, x), (evk, args))
      if physical_equal(ev2.1, args) {
        cstr
      } else {
        mk_evar(ev2)
      }
    }
    Case(ci, u, pms, p, iv, c, bl) => {
      let (_, _, _, (p0, _), _, _, bl0) = annotate_case(env, sigma, cstr)
      let pms2 = pms.map(x => f(l, x))
      let pb = f(fold_ctx_outside(g, p0.0, l), p0.1)
      let pchanged = !physical_equal(pb, p0.1)
      let iv2 = map_invert_e(x => f(l, x), iv)
      let c2 = f(l, c)
      let mut bl_changed = false
      let bl2 = bl.mapi((i, br) => {
        let (ctx, c0) = bl0[i]
        let c3 = f(fold_ctx_outside(g, ctx, l), c0)
        if physical_equal(c3, c0) {
          br
        } else {
          bl_changed = true
          ({ names: br.names, body: c3 } : @kernel.CaseBranch)
        }
      })
      if arrays_phys_eq(pms, pms2) &&
        !pchanged &&
        physical_equal(iv2, iv) &&
        physical_equal(c, c2) &&
        !bl_changed {
        cstr
      } else {
        Case(
          ci,
          u,
          pms2,
          if pchanged {
            { ..p, body: pb }
          } else {
            p
          },
          iv2,
          c2,
          bl2,
        )
      }
    }
    Fix(fx) => {
      let tl2 = fx.decl.types.map(x => f(l, x))
      let l2 = fold_rec_types(g, fx.decl, l)
      let bl2 = fx.decl.bodies.map(x => f(l2, x))
      if arrays_phys_eq(fx.decl.types, tl2) && arrays_phys_eq(fx.decl.bodies, bl2) {
        cstr
      } else {
        Fix({ ..fx, decl: { names: fx.decl.names, types: tl2, bodies: bl2 } })
      }
    }
    CoFix(fx) => {
      let tl2 = fx.decl.types.map(x => f(l, x))
      let l2 = fold_rec_types(g, fx.decl, l)
      let bl2 = fx.decl.bodies.map(x => f(l2, x))
      if arrays_phys_eq(fx.decl.types, tl2) && arrays_phys_eq(fx.decl.bodies, bl2) {
        cstr
      } else {
        CoFix({ ..fx, decl: { names: fx.decl.names, types: tl2, bodies: bl2 } })
      }
    }
    Array(u, t, def, ty) => {
      let t2 = t.map(x => f(l, x))
      let def2 = f(l, def)
      let ty2 = f(l, ty)
      if physical_equal(def, def2) && arrays_phys_eq(t, t2) && physical_equal(ty, ty2) {
        cstr
      } else {
        Array(u, t2, def2, ty2)
      }
    }
  }
}

///|
/// Termops.fold_constr_with_full_binders: folds [f(n, _, _)] on the
/// immediate subterms of [c], left to right, [g] updating [n] at each binder
/// traversal (with the declaration of the binder).
pub fn[A, B] fold_constr_with_full_binders(
  env : @kernel.Env,
  sigma : EvarMap,
  g : (@kernel.RelDecl, A) -> A,
  f : (A, B, @kernel.Constr) -> B,
  n : A,
  acc : B,
  c : @kernel.Constr,
) -> B {
  let c = kind(sigma, c)
  match c {
    Rel(_)
    | Meta(_)
    | Var(_)
    | Sort(_)
    | Const(_)
    | Ind(_)
    | Construct(_)
    | Int(_)
    | Float(_)
    | String(_) => acc
    Cast(c, _, t) => f(n, f(n, acc, c), t)
    Prod(na, t, c) | Lambda(na, t, c) => f(g(LocalAssum(na, t), n), f(n, acc, t), c)
    LetIn(na, b, t, c) =>
      f(g(LocalDef(na, b, t), n), f(n, f(n, acc, b), t), c)
    App(c, l) => {
      let mut acc = f(n, acc, c)
      for x in l {
        acc = f(n, acc, x)
      }
      acc
    }
    Proj(_, _, c) => f(n, acc, c)
    Evar(evk, args) => {
      let mut acc = acc
      for x in expand_existential(sigma, (evk, args)) {
        acc = f(n, acc, x)
      }
      acc
    }
    Case(_, _, pms, _, iv, _, _) => {
      let (_, _, _, (p, _), _, cc, bl) = annotate_case(env, sigma, c)
      let f_ctx = (acc : B, ctxc : (@kernel.RelContext, @kernel.Constr)) => f(
        fold_ctx_outside(g, ctxc.0, n),
        acc,
        ctxc.1,
      )
      let mut acc = acc
      for x in pms {
        acc = f(n, acc, x)
      }
      acc = f_ctx(acc, p)
      match iv {
        NoInvert => ()
        CaseInvert(indices) =>
          for x in indices {
            acc = f(n, acc, x)
          }
      }
      acc = f(n, acc, cc)
      for b in bl {
        acc = f_ctx(acc, b)
      }
      acc
    }
    Fix({ decl, .. }) | CoFix({ decl, .. }) => {
      let n2 = fold_rec_types(g, decl, n)
      let mut acc = acc
      for i, t in decl.types {
        acc = f(n2, f(n, acc, t), decl.bodies[i])
      }
      acc
    }
    Array(_, t, def, ty) => {
      let mut acc = acc
      for x in t {
        acc = f(n, acc, x)
      }
      f(n, f(n, acc, def), ty)
    }
  }
}

///|
fn[A, B] fold_map_array(
  f : (B, A) -> (B, A),
  acc : B,
  a : Array[A],
) -> (B, Array[A]) {
  let mut acc = acc
  let mut changed = false
  let r = []
  for x in a {
    let (acc2, y) = f(acc, x)
    acc = acc2
    if !physical_equal(x, y) {
      changed = true
    }
    r.push(y)
  }
  (acc, if changed { r } else { a })
}

///|
/// Termops.fold_map_constr_with_full_binders: a mix of the two above.
pub fn[A, B] fold_map_constr_with_full_binders(
  env : @kernel.Env,
  sigma : EvarMap,
  g : (@kernel.RelDecl, A) -> A,
  f : (A, B, @kernel.Constr) -> (B, @kernel.Constr),
  l : A,
  acc : B,
  cstr : @kernel.Constr,
) -> (B, @kernel.Constr) {
  let cstr = kind(sigma, cstr)
  match cstr {
    Rel(_)
    | Meta(_)
    | Var(_)
    | Sort(_)
    | Const(_)
    | Ind(_)
    | Construct(_)
    | Int(_)
    | Float(_)
    | String(_) => (acc, cstr)
    Cast(c, k, t) => {
      let (acc, c2) = f(l, acc, c)
      let (acc, t2) = f(l, acc, t)
      if physical_equal(c, c2) && physical_equal(t, t2) {
        (acc, cstr)
      } else {
        (acc, Cast(c2, k, t2))
      }
    }
    Prod(na, t, c) => {
      let (acc, t2) = f(l, acc, t)
      let (acc, c2) = f(g(LocalAssum(na, t), l), acc, c)
      if physical_equal(t, t2) && physical_equal(c, c2) {
        (acc, cstr)
      } else {
        (acc, Prod(na, t2, c2))
      }
    }
    Lambda(na, t, c) => {
      let (acc, t2) = f(l, acc, t)
      let (acc, c2) = f(g(LocalAssum(na, t), l), acc, c)
      if physical_equal(t, t2) && physical_equal(c, c2) {
        (acc, cstr)
      } else {
        (acc, Lambda(na, t2, c2))
      }
    }
    LetIn(na, b, t, c) => {
      let (acc, b2) = f(l, acc, b)
      let (acc, t2) = f(l, acc, t)
      let (acc, c2) = f(g(LocalDef(na, b, t), l), acc, c)
      if physical_equal(b, b2) && physical_equal(t, t2) && physical_equal(c, c2) {
        (acc, cstr)
      } else {
        (acc, LetIn(na, b2, t2, c2))
      }
    }
    App(c, al) => {
      let (acc, c2) = f(l, acc, c)
      let (acc, al2) = fold_map_array((acc, x) => f(l, acc, x), acc, al)
      if physical_equal(c, c2) && arrays_phys_eq(al, al2) {
        (acc, cstr)
      } else {
        (acc, mk_app_e(c2, al2))
      }
    }
    Proj(p, r, c) => {
      let (acc, c2) = f(l, acc, c)
      if physical_equal(c2, c) {
        (acc, cstr)
      } else {
        (acc, Proj(p, r, c2))
      }
    }
    Evar(evk, args) => {
      let args0 = expand_existential(sigma, (evk, args))
      let (acc, args2) = fold_map_array((acc, x) => f(l, acc, x), acc, args0)
      if physical_equal(args0, args2) {
        (acc, cstr)
      } else {
        (acc, mk_levar(sigma, evk, args2))
      }
    }
    Case(ci, u, pms, p, iv, c, bl) => {
      let (_, _, _, (p0, _), _, _, bl0) = annotate_case(env, sigma, cstr)
      let (acc, pms2) = fold_map_array((acc, x) => f(l, acc, x), acc, pms)
      let (acc, pb) = f(fold_ctx_outside(g, p0.0, l), acc, p0.1)
      let pchanged = !physical_equal(pb, p0.1)
      let (acc, iv2) = match iv {
        NoInvert => (acc, iv)
        CaseInvert(indices) => {
          let (acc, i2) = fold_map_array((acc, x) => f(l, acc, x), acc, indices)
          if physical_equal(i2, indices) {
            (acc, iv)
          } else {
            (acc, CaseInvert(i2))
          }
        }
      }
      let (acc, c2) = f(l, acc, c)
      let mut acc = acc
      let mut bl_changed = false
      let bl2 = []
      for i, br in bl {
        let (ctx, c0) = bl0[i]
        let (acc2, c3) = f(fold_ctx_outside(g, ctx, l), acc, c0)
        acc = acc2
        if physical_equal(c3, c0) {
          bl2.push(br)
        } else {
          bl_changed = true
          bl2.push(({ names: br.names, body: c3 } : @kernel.CaseBranch))
        }
      }
      if physical_equal(pms, pms2) &&
        !pchanged &&
        physical_equal(iv2, iv) &&
        physical_equal(c, c2) &&
        !bl_changed {
        (acc, cstr)
      } else {
        (
          acc,
          Case(
            ci,
            u,
            pms2,
            if pchanged {
              { ..p, body: pb }
            } else {
              p
            },
            iv2,
            c2,
            bl2,
          ),
        )
      }
    }
    Fix(fx) => {
      let (acc, tl2) = fold_map_array((acc, x) => f(l, acc, x), acc, fx.decl.types)
      let l2 = fold_rec_types(g, fx.decl, l)
      let (acc, bl2) = fold_map_array(
        (acc, x) => f(l2, acc, x),
        acc,
        fx.decl.bodies,
      )
      if physical_equal(tl2, fx.decl.types) && physical_equal(bl2, fx.decl.bodies) {
        (acc, cstr)
      } else {
        (acc, Fix({ ..fx, decl: { names: fx.decl.names, types: tl2, bodies: bl2 } }))
      }
    }
    CoFix(fx) => {
      let (acc, tl2) = fold_map_array((acc, x) => f(l, acc, x), acc, fx.decl.types)
      let l2 = fold_rec_types(g, fx.decl, l)
      let (acc, bl2) = fold_map_array(
        (acc, x) => f(l2, acc, x),
        acc,
        fx.decl.bodies,
      )
      if physical_equal(tl2, fx.decl.types) && physical_equal(bl2, fx.decl.bodies) {
        (acc, cstr)
      } else {
        (
          acc,
          CoFix({ ..fx, decl: { names: fx.decl.names, types: tl2, bodies: bl2 } }),
        )
      }
    }
    Array(u, t, def, ty) => {
      let (acc, t2) = fold_map_array((acc, x) => f(l, acc, x), acc, t)
      let (acc, def2) = f(l, acc, def)
      let (acc, ty2) = f(l, acc, ty)
      if physical_equal(def, def2) && physical_equal(t, t2) && physical_equal(ty, ty2) {
        (acc, cstr)
      } else {
        (acc, Array(u, t2, def2, ty2))
      }
    }
  }
}

// Occur checks -----------------------------------------------------------------

///|
/// Termops.Occur
priv suberror TermopsOccur

///|
/// Termops.occur_meta: does a metavariable occur in [c]?
pub fn occur_meta(sigma : EvarMap, c : @kernel.Constr) -> Bool {
  fn occrec(h : ExpandHandle, c : @kernel.Constr) -> Unit raise TermopsOccur {
    let (h, knd) = expand_kind(sigma, h, c)
    match knd {
      Meta(_) => raise TermopsOccur
      Evar(evk, args) => {
        let evi = sigma.find_undefined(evk)
        let args = expand_instance(skip=true, evi, h, args)
        args.skip_iter(c => occrec(h, c))
      }
      _ =>
        expand_iter_with_binders(
          sigma,
          (_ : Unit) => (),
          (_, h, c) => occrec(h, c),
          (),
          h,
          knd,
        )
    }
  }

  try {
    occrec(expand_empty_handle, c)
    false
  } catch {
    TermopsOccur => true
  }
}

///|
/// Termops.occur_existential
pub fn occur_existential(sigma : EvarMap, c : @kernel.Constr) -> Bool {
  fn occrec(h : ExpandHandle, c : @kernel.Constr) -> Unit raise TermopsOccur {
    let (h, knd) = expand_kind(sigma, h, c)
    match knd {
      Evar(_) => raise TermopsOccur
      _ =>
        expand_iter_with_binders(
          sigma,
          (_ : Unit) => (),
          (_, h, c) => occrec(h, c),
          (),
          h,
          knd,
        )
    }
  }

  try {
    occrec(expand_empty_handle, c)
    false
  } catch {
    TermopsOccur => true
  }
}

///|
/// Termops.occur_meta_or_existential
pub fn occur_meta_or_existential(sigma : EvarMap, c : @kernel.Constr) -> Bool {
  fn occrec(h : ExpandHandle, c : @kernel.Constr) -> Unit raise TermopsOccur {
    let (h, knd) = expand_kind(sigma, h, c)
    match knd {
      Evar(_) | Meta(_) => raise TermopsOccur
      _ =>
        expand_iter_with_binders(
          sigma,
          (_ : Unit) => (),
          (_, h, c) => occrec(h, c),
          (),
          h,
          knd,
        )
    }
  }

  try {
    occrec(expand_empty_handle, c)
    false
  } catch {
    TermopsOccur => true
  }
}

///|
/// Termops.occur_metavariable
pub fn occur_metavariable(sigma : EvarMap, m : Int, c : @kernel.Constr) -> Bool {
  fn occrec(c : @kernel.Constr) -> Unit raise TermopsOccur {
    match kind(sigma, c) {
      Meta(m2) => if m == m2 { raise TermopsOccur }
      Evar(_, args) => args.skip_iter(occrec)
      _ => iter_raise(sigma, occrec, c)
    }
  }

  try {
    occrec(c)
    false
  } catch {
    TermopsOccur => true
  }
}

///|
/// Termops.occur_evar: does the evar [n] occur in [c] (defined evars being
/// expanded, but the bodies of the evars of the instances not being looked
/// into)?
pub fn occur_evar(sigma : EvarMap, n : Int, c : @kernel.Constr) -> Bool {
  fn occur_rec(c : @kernel.Constr) -> Unit raise TermopsOccur {
    match kind(sigma, c) {
      Evar(sp, args) =>
        if sp == n {
          raise TermopsOccur
        } else {
          args.skip_iter(occur_rec)
        }
      _ => iter_raise(sigma, occur_rec, c)
    }
  }

  try {
    occur_rec(c)
    false
  } catch {
    TermopsOccur => true
  }
}

///|
/// [EConstr.destRef] as an option.
fn dest_ref_opt(
  sigma : EvarMap,
  c : @kernel.Constr,
) -> (@kernel.GlobRef, @kernel.Instance)? {
  match kind(sigma, c) {
    Const(c, u) => Some((ConstRef(c), u))
    Ind(i, u) => Some((IndRef(i), u))
    Construct(c, u) => Some((ConstructRef(c), u))
    Var(id) => Some((VarRef(id), EInstance::empty()))
    _ => None
  }
}

///|
fn occur_in_global(env : @kernel.Env, id : String, gr : @kernel.GlobRef) -> Bool {
  env.vars_of_global(gr).contains(id)
}

///|
/// Termops.occur_var: does [id] occur in [c], directly or through the
/// section variables a global reference depends on?
pub fn occur_var(
  env : @kernel.Env,
  sigma : EvarMap,
  id : String,
  c : @kernel.Constr,
) -> Bool {
  fn occur_rec(c : @kernel.Constr) -> Unit raise TermopsOccur {
    match dest_ref_opt(sigma, c) {
      Some((gr, _)) => if occur_in_global(env, id, gr) { raise TermopsOccur }
      None => iter_raise(sigma, occur_rec, c)
    }
  }

  try {
    occur_rec(c)
    false
  } catch {
    TermopsOccur => true
  }
}

///|
/// Termops.occur_vars
pub fn occur_vars(
  env : @kernel.Env,
  sigma : EvarMap,
  ids : @sorted_set.SortedSet[String],
  c : @kernel.Constr,
) -> Bool {
  fn occur_rec(c : @kernel.Constr) -> Unit raise TermopsOccur {
    match dest_ref_opt(sigma, c) {
      Some((gr, _)) => {
        let vars = env.vars_of_global(gr)
        if !ids.intersection(vars).is_empty() {
          raise TermopsOccur
        }
      }
      None => iter_raise(sigma, occur_rec, c)
    }
  }

  try {
    occur_rec(c)
    false
  } catch {
    TermopsOccur => true
  }
}

///|
priv suberror OccurInGlobal {
  OccurInGlobal(@kernel.GlobRef)
}

///|
/// Termops.occur_var_indirectly: a global reference (other than [id]
/// itself) of [c] which depends on the section variable [id], if any.
pub fn occur_var_indirectly(
  env : @kernel.Env,
  sigma : EvarMap,
  id : String,
  c : @kernel.Constr,
) -> @kernel.GlobRef? {
  let var_ref : @kernel.GlobRef = VarRef(id)
  fn occur_rec(c : @kernel.Constr) -> Unit raise OccurInGlobal {
    match dest_ref_opt(sigma, c) {
      Some((gr, _)) =>
        if gr != var_ref && occur_in_global(env, id, gr) {
          raise OccurInGlobal(gr)
        }
      None => iter_raise(sigma, occur_rec, c)
    }
  }

  try {
    occur_rec(c)
    None
  } catch {
    OccurInGlobal(gr) => Some(gr)
  }
}

///|
/// Termops.occur_var_in_decl
pub fn occur_var_in_decl(
  env : @kernel.Env,
  sigma : EvarMap,
  hyp : String,
  decl : @kernel.NamedDecl,
) -> Bool {
  named_decl_exists(c => occur_var(env, sigma, hyp, c), decl)
}

///|
/// Termops.occur_vars_in_decl
pub fn occur_vars_in_decl(
  env : @kernel.Env,
  sigma : EvarMap,
  hyps : @sorted_set.SortedSet[String],
  decl : @kernel.NamedDecl,
) -> Bool {
  named_decl_exists(c => occur_vars(env, sigma, hyps, c), decl)
}

///|
/// Termops.local_occur_var: as [occur_var], assuming [id] not to be a
/// section variable.
pub fn local_occur_var(sigma : EvarMap, id : String, c : @kernel.Constr) -> Bool {
  fn occur(c : @kernel.Constr) -> Unit raise TermopsOccur {
    match kind(sigma, c) {
      Var(id2) => if id == id2 { raise TermopsOccur }
      _ => iter_raise(sigma, occur, c)
    }
  }

  try {
    occur(c)
    false
  } catch {
    TermopsOccur => true
  }
}

///|
/// Termops.local_occur_var_in_decl
pub fn local_occur_var_in_decl(
  sigma : EvarMap,
  hyp : String,
  decl : @kernel.NamedDecl,
) -> Bool {
  named_decl_exists(c => local_occur_var(sigma, hyp, c), decl)
}

///|
/// Termops.free_rels: the free de Bruijn indices of [m].
pub fn free_rels(sigma : EvarMap, m : @kernel.Constr) -> @sorted_set.SortedSet[Int] {
  fn frec(
    depth : Int,
    acc : @sorted_set.SortedSet[Int],
    c : @kernel.Constr,
  ) -> @sorted_set.SortedSet[Int] {
    match kind(sigma, c) {
      Rel(n) => if n >= depth { acc.insert(n - depth + 1) } else { acc }
      Evar(_, args) => args.skip_fold(init=acc, (acc, c) => frec(depth, acc, c))
      _ => fold_with_binders_e(sigma, d => d + 1, frec, depth, acc, c)
    }
  }

  frec(1, @sorted_set.SortedSet::empty(), m)
}

///|
/// Termops.collect_metas: all metavariable occurrences, in left-to-right
/// order, without repetition.
pub fn collect_metas(sigma : EvarMap, c : @kernel.Constr) -> Array[Int] {
  let acc : Array[Int] = []
  fn collrec(c : @kernel.Constr) -> Unit {
    match kind(sigma, c) {
      Meta(mv) => if !acc.contains(mv) { acc.push(mv) }
      Evar(_, args) => args.skip_iter(collrec)
      _ => iter_e(sigma, collrec, c)
    }
  }

  collrec(c)
  acc
}

///|
/// Termops.collect_vars: the visible variables of [c] (not the section
/// variables the global references depend on; see [global_vars_set]).
pub fn collect_vars(sigma : EvarMap, c : @kernel.Constr) -> @sorted_set.SortedSet[String] {
  fn aux(
    vars : @sorted_set.SortedSet[String],
    c : @kernel.Constr,
  ) -> @sorted_set.SortedSet[String] {
    match kind(sigma, c) {
      Var(id) => vars.insert(id)
      _ => fold_e(sigma, aux, vars, c)
    }
  }

  aux(@sorted_set.SortedSet::empty(), c)
}

///|
fn dependent_main(
  noevar : Bool,
  sigma : EvarMap,
  m : @kernel.Constr,
  t : @kernel.Constr,
) -> Bool {
  let eqc = (x, y) => eq_constr_nounivs(sigma, x, y)
  fn deprec(m : @kernel.Constr, t : @kernel.Constr) -> Unit raise TermopsOccur {
    if eqc(m, t) {
      raise TermopsOccur
    } else {
      match (kind(sigma, m), kind(sigma, t)) {
        (App(_, lm), App(ft, lt)) if lm.length() < lt.length() => {
          deprec(m, mk_app_e(ft, lt[0:lm.length()].to_owned()))
          for x in lt[lm.length():] {
            deprec(m, x)
          }
        }
        (_, Cast(c, _, _)) if noevar && is_meta(sigma, c) => ()
        (_, Evar(_)) if noevar => ()
        _ =>
          iter_with_binders_raise(
            sigma,
            (c : @kernel.Constr) => @kernel.lift(1, c),
            deprec,
            m,
            t,
          )
      }
    }
  }

  try {
    deprec(m, t)
    false
  } catch {
    TermopsOccur => true
  }
}

///|
/// Termops.dependent: is [m] a subterm of [t] ([m] being lifted through
/// the binders of [t])?
pub fn dependent(sigma : EvarMap, c : @kernel.Constr, t : @kernel.Constr) -> Bool {
  dependent_main(false, sigma, c, t)
}

///|
/// Termops.dependent_no_evar
pub fn dependent_no_evar(
  sigma : EvarMap,
  c : @kernel.Constr,
  t : @kernel.Constr,
) -> Bool {
  dependent_main(true, sigma, c, t)
}

///|
/// Termops.dependent_in_decl
pub fn dependent_in_decl(
  sigma : EvarMap,
  a : @kernel.Constr,
  decl : @kernel.NamedDecl,
) -> Bool {
  named_decl_exists(c => dependent(sigma, a, c), decl)
}

///|
/// Termops.count_occurrences
pub fn count_occurrences(
  sigma : EvarMap,
  m : @kernel.Constr,
  t : @kernel.Constr,
) -> Int {
  let n = Ref(0)
  fn countrec(m : @kernel.Constr, t : @kernel.Constr) -> Unit {
    if eq_constr_e(sigma, m, t) {
      n.val = n.val + 1
    } else {
      match (kind(sigma, m), kind(sigma, t)) {
        (App(_, lm), App(ft, lt)) if lm.length() < lt.length() => {
          countrec(m, mk_app_e(ft, lt[0:lm.length()].to_owned()))
          for x in lt[lm.length():] {
            countrec(m, x)
          }
        }
        (_, Cast(c, _, _)) if is_meta(sigma, c) => ()
        (_, Evar(_)) => ()
        _ =>
          iter_with_binders_e(
            sigma,
            (c : @kernel.Constr) => @kernel.lift(1, c),
            countrec,
            m,
            t,
          )
      }
    }
  }

  countrec(m, t)
  n.val
}

///|
/// Termops.pop: lifts by -1 the positive indexes in [c].
pub fn pop(t : @kernel.Constr) -> @kernel.Constr {
  Vars::lift(-1, t)
}

// Metavariables ------------------------------------------------------------------

///|
/// Termops.meta_value_map
pub type MetaValueMap = Array[(Int, @kernel.Constr)]

///|
/// Termops.meta_type_map
pub type MetaTypeMap = Array[(Int, @kernel.Constr)]

///|
/// Termops.isMetaOf
pub fn is_meta_of(sigma : EvarMap, mv : Int, c : @kernel.Constr) -> Bool {
  match kind(sigma, c) {
    Meta(mv2) => mv == mv2
    _ => false
  }
}

///|
/// Termops.subst_meta: substitution of metavariables (kernel terms).
pub fn subst_meta(bl : MetaValueMap, c : @kernel.Constr) -> @kernel.Constr {
  match c {
    Meta(i) =>
      match bl.search_by(p => p.0 == i) {
        Some(k) => bl[k].1
        None => c
      }
    _ => @kernel.map_constr(x => subst_meta(bl, x), c)
  }
}

///|
/// Termops.strip_outer_cast
pub fn strip_outer_cast(sigma : EvarMap, c : @kernel.Constr) -> @kernel.Constr {
  match kind(sigma, c) {
    Cast(c, _, _) => strip_outer_cast(sigma, c)
    _ => c
  }
}

// Replacing subterms --------------------------------------------------------------

///|
fn prefix_application(
  sigma : EvarMap,
  eq_fun : (EvarMap, Int, @kernel.Constr) -> Bool,
  k : Int,
  l1 : Int,
  t : @kernel.Constr,
) -> Array[@kernel.Constr]? {
  if 0 < l1 {
    match kind(sigma, t) {
      App(f2, cl2) => {
        let l2 = cl2.length()
        if l1 <= l2 && eq_fun(sigma, k, mk_app_e(f2, cl2[0:l1].to_owned())) {
          Some(cl2[l1:].to_owned())
        } else {
          None
        }
      }
      _ => None
    }
  } else {
    None
  }
}

///|
/// Termops.replace_term_gen: replaces the subterms matching [eq_fun] by
/// [by_c] in [in_t]; if [ar] is non-zero, applications of larger length are
/// handled atomically.
pub fn replace_term_gen(
  sigma : EvarMap,
  eq_fun : (EvarMap, Int, @kernel.Constr) -> Bool,
  ar : Int,
  by_c : @kernel.Constr,
  in_t : @kernel.Constr,
) -> @kernel.Constr {
  fn substrec(k : Int, t : @kernel.Constr) -> @kernel.Constr {
    match prefix_application(sigma, eq_fun, k, ar, t) {
      Some(args) => mk_app_e(Vars::lift(k, by_c), args)
      None =>
        if eq_fun(sigma, k, t) {
          Vars::lift(k, by_c)
        } else {
          map_with_binders_e(sigma, k => k + 1, substrec, k, t)
        }
    }
  }

  substrec(0, in_t)
}

///|
/// Termops.replace_term: replaces [c] by [byc] in [t] (works if [c] and
/// [byc] have free de Bruijn indices).
pub fn replace_term(
  sigma : EvarMap,
  c : @kernel.Constr,
  byc : @kernel.Constr,
  t : @kernel.Constr,
) -> @kernel.Constr {
  let cache : Map[Int, @kernel.Constr] = Map([])
  let ar = decompose_app_e(sigma, c).1.length()
  let eq = (sigma : EvarMap, k : Int, t : @kernel.Constr) => {
    let c = match cache.get(k) {
      Some(c) => c
      None => {
        let c = Vars::lift(k, c)
        cache[k] = c
        c
      }
    }
    eq_constr_e(sigma, c, t)
  }
  replace_term_gen(sigma, eq, ar, byc, t)
}

///|
/// Termops.subst_term: replaces [c] by [Rel 1] in [t].
pub fn subst_term(sigma : EvarMap, c : @kernel.Constr, t : @kernel.Constr) -> @kernel.Constr {
  replace_term(sigma, c, mk_rel(1), t)
}

///|
/// Termops.add_vname
pub fn add_vname(
  vars : @sorted_set.SortedSet[String],
  na : @kernel.Name,
) -> @sorted_set.SortedSet[String] {
  match na {
    Name(id) => vars.insert(id)
    Anonymous => vars
  }
}

// Names environments ------------------------------------------------------------------

///|
/// Termops.names_context (most recent first)
pub type NamesContext = @list.List[@kernel.Name]

///|
/// Termops.add_name
pub fn add_name(n : @kernel.Name, nl : NamesContext) -> NamesContext {
  nl.prepend(n)
}

///|
/// Termops.lookup_name_of_rel
pub fn lookup_name_of_rel(
  p : Int,
  names : NamesContext,
) -> @kernel.Name raise @library.NotFound {
  if p < 1 {
    raise @library.NotFound
  }
  match names.nth(p - 1) {
    Some(n) => n
    None => raise @library.NotFound
  }
}

///|
/// Termops.lookup_rel_of_name
pub fn lookup_rel_of_name(
  id : String,
  names : NamesContext,
) -> Int raise @library.NotFound {
  let mut n = 1
  for na in names {
    if na is Name(id2) && id2 == id {
      return n
    }
    n = n + 1
  }
  raise @library.NotFound
}

///|
/// Termops.empty_names_context
pub let empty_names_context : NamesContext = @list.List([])

///|
/// Termops.ids_of_rel_context: the names of a rel context, outermost first
/// (as [Context.Rel.fold_outside] builds them).
pub fn ids_of_rel_context(sign : @kernel.RelContext) -> @list.List[String] {
  rel_fold_outside(
    (decl, l) => match decl.name() {
      Name(id) => l.prepend(id)
      Anonymous => l
    },
    sign,
    init=@list.List([]),
  )
}

///|
/// Termops.ids_of_named_context
pub fn ids_of_named_context(
  sign : @list.List[@kernel.NamedDecl],
) -> @list.List[String] {
  sign.to_array().rev_fold(init=@list.List([]), (idl, decl) => idl.prepend(decl.id()))
}

///|
/// Termops.ids_of_context
pub fn ids_of_context(env : @kernel.Env) -> @list.List[String] {
  ids_of_rel_context(env.rel_context()).concat(
    ids_of_named_context(env.named_context()),
  )
}

///|
/// Termops.names_of_rel_context
pub fn names_of_rel_context(env : @kernel.Env) -> NamesContext {
  env.rel_context().decls.map(d => d.name())
}

///|
/// Termops.is_section_variable_sign: whether [id] has [SecVar] status in
/// the context. With [check] (default), [id] must be bound.
pub fn is_section_variable_sign(
  check? : Bool = true,
  sign : @kernel.NamedContextVal,
  id : String,
) -> Bool {
  if check && !sign.env_named_map.contains(id) {
    abort("Anomaly: is_section_variable_sign: unbound variable " + id)
  }
  sign.var_status(id) is SecVar
}

///|
/// Termops.is_section_variable_env
pub fn is_section_variable_env(
  check? : Bool = true,
  env : @kernel.Env,
  id : String,
) -> Bool {
  is_section_variable_sign(check~, env.named_context_val(), id)
}

///|
/// Termops.is_section_variable (deprecated): is [id] bound in [env]?
pub fn is_section_variable(env : @kernel.Env, id : String) -> Bool {
  env.lookup_named(id) is Some(_)
}

///|
/// Termops.is_template_polymorphic_ref
pub fn is_template_polymorphic_ref(
  env : @kernel.Env,
  sigma : EvarMap,
  f : @kernel.Constr,
) -> Bool {
  match kind(sigma, f) {
    Ind(ind, u) | Construct({ ind, .. }, u) =>
      if !EInstance::is_empty(u) {
        false
      } else {
        env.template_polymorphic_ind(ind)
      }
    _ => false
  }
}

///|
/// Termops.is_template_polymorphic_ind
pub fn is_template_polymorphic_ind(
  env : @kernel.Env,
  sigma : EvarMap,
  f : @kernel.Constr,
) -> Bool {
  match kind(sigma, f) {
    Ind(ind, u) =>
      if !EInstance::is_empty(u) {
        false
      } else {
        env.template_polymorphic_ind(ind)
      }
    _ => false
  }
}

///|
/// Termops.base_sort_cmp
pub fn base_sort_cmp(
  pb : @kernel.ConvPb,
  s0 : @kernel.Sort,
  s1 : @kernel.Sort,
) -> Bool {
  match (s0, s1) {
    (SProp, SProp) | (Prop, Prop) | (Set, Set) | (Type(_), Type(_)) => true
    (VSort(q1, _), VSort(q2, _)) => q1 == q2
    (VSort(_), _) | (_, VSort(_)) => false
    (GSort(q1, _), GSort(q2, _)) => q1 == q2
    (GSort(_), _) | (_, GSort(_)) => false
    (SProp, _) | (_, SProp) => false
    (Prop, Set) | (Prop, Type(_)) | (Set, Type(_)) => pb is CUMUL
    (Set, Prop) | (Type(_), Prop) | (Type(_), Set) => false
  }
}

///|
/// Termops.is_Prop
pub fn is_Prop(sigma : EvarMap, c : @kernel.Constr) -> Bool {
  match kind(sigma, c) {
    Sort(u) => ESorts::kind(sigma, u) is Prop
    Cast(c, _, _) => is_Prop(sigma, c)
    _ => false
  }
}

///|
/// Termops.is_Set
pub fn is_Set(sigma : EvarMap, c : @kernel.Constr) -> Bool {
  match kind(sigma, c) {
    Sort(u) => ESorts::kind(sigma, u) is Set
    Cast(c, _, _) => is_Set(sigma, c)
    _ => false
  }
}

///|
/// Termops.is_Type
pub fn is_Type(sigma : EvarMap, c : @kernel.Constr) -> Bool {
  match kind(sigma, c) {
    Sort(u) => ESorts::kind(sigma, u) is Type(_)
    Cast(c, _, _) => is_Type(sigma, c)
    _ => false
  }
}

///|
/// Termops.compare_constr_univ: [eq_constr] extended with universe erasure.
pub fn compare_constr_univ(
  _env : @kernel.Env,
  sigma : EvarMap,
  f : (@kernel.ConvPb, @kernel.Constr, @kernel.Constr) -> Bool,
  cv_pb : @kernel.ConvPb,
  t1 : @kernel.Constr,
  t2 : @kernel.Constr,
) -> Bool {
  match (kind(sigma, t1), kind(sigma, t2)) {
    (Sort(s1), Sort(s2)) =>
      base_sort_cmp(cv_pb, ESorts::kind(sigma, s1), ESorts::kind(sigma, s2))
    (Prod(_, t1, c1), Prod(_, t2, c2)) => f(CONV, t1, t2) && f(cv_pb, c1, c2)
    (Const(c, _), Const(c2, _)) => c == c2
    (Ind(i, _), Ind(i2, _)) => i == i2
    (Construct(i, _), Construct(i2, _)) => i == i2
    _ => compare_constr(sigma, (t1, t2) => f(CONV, t1, t2), t1, t2)
  }
}

///|
/// Termops.constr_cmp
pub fn constr_cmp(
  env : @kernel.Env,
  sigma : EvarMap,
  cv_pb : @kernel.ConvPb,
  t1 : @kernel.Constr,
  t2 : @kernel.Constr,
) -> Bool {
  fn compare(
    cv_pb : @kernel.ConvPb,
    t1 : @kernel.Constr,
    t2 : @kernel.Constr,
  ) -> Bool {
    compare_constr_univ(env, sigma, compare, cv_pb, t1, t2)
  }

  compare(cv_pb, t1, t2)
}

///|
/// Termops.eq_constr: syntactic equality, erasing universes.
pub fn eq_constr(
  env : @kernel.Env,
  sigma : EvarMap,
  t1 : @kernel.Constr,
  t2 : @kernel.Constr,
) -> Bool {
  constr_cmp(env, sigma, CONV, t1, t2)
}

///|
/// Termops.nb_lam: the number of head lambdas, ignoring casts.
pub fn nb_lam(sigma : EvarMap, c : @kernel.Constr) -> Int {
  let mut n = 0
  let mut c = c
  while true {
    match kind(sigma, c) {
      Lambda(_, _, b) => {
        n = n + 1
        c = b
      }
      Cast(b, _, _) => c = b
      _ => break
    }
  }
  n
}

///|
/// Termops.nb_prod: the number of head products, ignoring casts.
pub fn nb_prod(sigma : EvarMap, c : @kernel.Constr) -> Int {
  let mut n = 0
  let mut c = c
  while true {
    match kind(sigma, c) {
      Prod(_, _, b) => {
        n = n + 1
        c = b
      }
      Cast(b, _, _) => c = b
      _ => break
    }
  }
  n
}

///|
/// Termops.nb_prod_modulo_zeta
pub fn nb_prod_modulo_zeta(sigma : EvarMap, x : @kernel.Constr) -> Int {
  let mut n = 0
  let mut c = x
  while true {
    match kind(sigma, c) {
      Prod(_, _, t) => {
        n = n + 1
        c = t
      }
      LetIn(_, a, _, t) => c = Vars::subst1(a, t)
      Cast(b, _, _) => c = b
      _ => break
    }
  }
  n
}

///|
/// Termops.eta_reduce_head: reduces a series of head eta-redexes, or
/// nothing at all.
pub fn eta_reduce_head(sigma : EvarMap, c : @kernel.Constr) -> @kernel.Constr {
  match kind(sigma, c) {
    Lambda(_, _, c1) =>
      match kind(sigma, eta_reduce_head(sigma, c1)) {
        App(f, cl) => {
          let lastn = cl.length() - 1
          if lastn < 0 {
            abort("Anomaly: application without arguments.")
          }
          match kind(sigma, cl[lastn]) {
            Rel(1) => {
              let c2 = if lastn == 0 {
                f
              } else {
                mk_app_e(f, cl[0:lastn].to_owned())
              }
              if Vars::noccurn(sigma, 1, c2) {
                Vars::lift(-1, c2)
              } else {
                c
              }
            }
            _ => c
          }
        }
        _ => c
      }
    _ => c
  }
}

///|
/// Termops.eta_expand_instantiation: eta-expands the instantiation [inst]
/// of the context [ctxt].
pub fn eta_expand_instantiation(
  evars? : @kernel.EvarHandler,
  env : @kernel.Env,
  inst : Array[@kernel.Constr],
  ctxt : @kernel.RelContext,
) -> Array[@kernel.Constr] {
  let eta_inst = Array::make(inst.length(), mk_prop)
  let subst : Array[@kernel.Constr] = []
  let mut i = 0
  for d in ctxt.oldest_first() {
    match d {
      LocalAssum(_, ty) => {
        let ty = @kernel.substl(subst.rev(), ty)
        let eta_t = env.eta_expand(evars?, inst[i], ty)
        eta_inst[i] = eta_t
        subst.push(eta_t)
        i = i + 1
      }
      LocalDef(_, bd, _) => subst.push(bd)
    }
  }
  guard inst.length() == i else { abort("eta_expand_instantiation") }
  eta_inst
}

///|
/// Termops.prod_applist: [prod_applist(forall (x1:B1;...;xn:Bn), B, [a1...an])]
/// is [B[a1...an]].
pub fn prod_applist(
  sigma : EvarMap,
  c : @kernel.Constr,
  l : Array[@kernel.Constr],
) -> @kernel.Constr {
  let subst : Array[@kernel.Constr] = []
  let mut c = c
  let mut i = 0
  while true {
    if i == l.length() {
      break
    }
    match kind(sigma, c) {
      Prod(_, _, b) => {
        subst.push(l[i])
        i = i + 1
        c = b
      }
      _ => abort("Anomaly: Not enough prod's.")
    }
  }
  Vars::substl(subst.rev(), c)
}

///|
/// Termops.prod_applist_decls: [n] counts both let-ins and products, the
/// arguments only the products.
pub fn prod_applist_decls(
  sigma : EvarMap,
  n : Int,
  c : @kernel.Constr,
  l : Array[@kernel.Constr],
) -> @kernel.Constr {
  // subst is kept most recent first, as the OCaml list.
  let mut subst : @list.List[@kernel.Constr] = @list.List([])
  let mut c = c
  let mut n = n
  let mut i = 0
  while true {
    if n == 0 {
      if i == l.length() {
        return Vars::substl(subst.to_array(), c)
      } else {
        abort("Anomaly: Not enough arguments.")
      }
    }
    match kind(sigma, c) {
      Prod(_, _, b) if i < l.length() => {
        subst = subst.prepend(l[i])
        i = i + 1
        n = n - 1
        c = b
      }
      LetIn(_, b, _, body) => {
        subst = subst.prepend(Vars::substl(subst.to_array(), b))
        n = n - 1
        c = body
      }
      _ => abort("Anomaly: Not enough prod/let's.")
    }
  }
  c
}

///|
/// Termops.env_rel_context_chop: extracts the [k] top declarations of the
/// rel context of [env] (let-ins included).
pub fn env_rel_context_chop(
  k : Int,
  env : @kernel.Env,
) -> (@kernel.Env, @kernel.RelContext) {
  let rels = rel_context(env)
  if k < 0 || k > rels.length() {
    abort("List.chop")
  }
  let ctx1 = rels.firstn(k)
  let ctx2 = rels.skipn(k)
  (
    push_rel_context(
      ctx2,
      env.reset_with_named_context(env.named_context_val()),
    ),
    ctx1,
  )
}

///|
/// Termops.process_rel_context
pub fn process_rel_context(
  f : (@kernel.RelDecl, @kernel.Env) -> @kernel.Env,
  env : @kernel.Env,
) -> @kernel.Env {
  let sign = env.named_context_val()
  let rels = rel_context(env)
  let env0 = env.reset_with_named_context(sign)
  rel_fold_outside(f, rels, init=env0)
}

///|
/// Termops.assums_of_rel_context: the assumptions of a context, outermost
/// first.
pub fn assums_of_rel_context(
  sign : @kernel.RelContext,
) -> @list.List[(@kernel.BinderAnnot, @kernel.Constr)] {
  rel_fold_outside(
    (decl, l) => match decl {
      LocalDef(_) => l
      LocalAssum(na, t) => l.prepend((na, t))
    },
    sign,
    init=@list.List([]),
  )
}

///|
/// Termops.map_rel_context_in_env
pub fn map_rel_context_in_env(
  f : (@kernel.Env, @kernel.Constr) -> @kernel.Constr,
  env : @kernel.Env,
  sign : @kernel.RelContext,
) -> @kernel.RelContext {
  let mut env = env
  let mut acc : @list.List[@kernel.RelDecl] = @list.List([])
  for d in sign.oldest_first() {
    let env0 = env
    acc = acc.prepend(d.map(c => f(env0, c)))
    env = env.push_rel(d)
  }
  { decls: acc }
}

///|
/// Termops.fold_named_context_both_sides:
/// [f (... (f (f init an [an-1..a1]) an-1 [an-2..a1]) ...) a1 []].
pub fn[A] fold_named_context_both_sides(
  f : (A, @kernel.NamedDecl, @list.List[@kernel.NamedDecl]) -> A,
  l : @list.List[@kernel.NamedDecl],
  init~ : A,
) -> A {
  // List.fold_right_and_left
  let arr = l.to_array()
  let mut acc = init
  for i = arr.length() - 1; i >= 0; i = i - 1 {
    acc = f(acc, arr[i], @list.List(arr[0:i].to_owned()).rev())
  }
  acc
}

///|
/// Termops.mem_named_context_val
pub fn mem_named_context_val(id : String, ctxt : @kernel.NamedContextVal) -> Bool {
  ctxt.env_named_map.contains(id)
}

///|
/// Termops.clear_named_body: turns the local definition [id] into an
/// assumption.
pub fn clear_named_body(id : String, env : @kernel.Env) -> @kernel.Env {
  env.fold_named_context(
    (_, status, d, env) => match d {
      NLocalDef(id2, r, _, t) if id == id2 =>
        env.push_named(status, NLocalAssum(id2, r, t))
      d => env.push_named(status, d)
    },
    init=env.reset_context(),
  )
}

///|
/// Termops.global_vars_set: the section variables [c] depends on.
pub fn global_vars_set(
  env : @kernel.Env,
  sigma : EvarMap,
  constr : @kernel.Constr,
) -> @sorted_set.SortedSet[String] {
  fn filtrec(
    acc : @sorted_set.SortedSet[String],
    c : @kernel.Constr,
  ) -> @sorted_set.SortedSet[String] {
    match dest_ref_opt(sigma, c) {
      Some((gr, _)) => env.vars_of_global(gr).union(acc)
      None => fold_e(sigma, filtrec, acc, c)
    }
  }

  filtrec(@sorted_set.SortedSet::empty(), constr)
}

///|
/// Termops.global_vars_set_of_decl
pub fn global_vars_set_of_decl(
  env : @kernel.Env,
  sigma : EvarMap,
  d : @kernel.NamedDecl,
) -> @sorted_set.SortedSet[String] {
  match d {
    NLocalAssum(_, _, t) => global_vars_set(env, sigma, t)
    NLocalDef(_, _, c, t) =>
      global_vars_set(env, sigma, t).union(global_vars_set(env, sigma, c))
  }
}

///|
/// Termops.dependency_closure: an ordered list of hypotheses of [sign],
/// closed by dependencies, containing [hyps].
pub fn dependency_closure(
  env : @kernel.Env,
  sigma : EvarMap,
  sign : @list.List[@kernel.NamedDecl],
  hyps : @sorted_set.SortedSet[String],
) -> Array[String] {
  if hyps.is_empty() {
    return []
  }
  let mut hs = hyps
  let lh : Array[String] = []
  for d in sign {
    let x = d.id()
    if hs.contains(x) {
      hs = global_vars_set_of_decl(env, sigma, d).union(hs.remove(x))
      lh.push(x)
    }
  }
  lh
}

///|
/// Termops.global_app_of_constr
pub fn global_app_of_constr(
  env : @kernel.Env,
  sigma : EvarMap,
  c : @kernel.Constr,
) -> ((@kernel.GlobRef, @kernel.Instance), @kernel.Constr?) raise @library.NotFound {
  match kind(sigma, c) {
    Const(c, u) => ((ConstRef(c), u), None)
    Ind(i, u) => ((IndRef(i), u), None)
    Construct(c, u) => ((ConstructRef(c), u), None)
    Var(id) => ((VarRef(id), EInstance::empty()), None)
    Proj(p, _, c) =>
      (
        (ConstRef(env.projection_repr_constant(p.repr)), EInstance::empty()),
        Some(c),
      )
    _ => raise @library.NotFound
  }
}

// Terms as a datatype ---------------------------------------------------------------

///|
/// Namespace for [Termops.ConstrData]: terms as a concrete data type
/// (comparison modulo casts, ignoring universes and binder names).
pub(all) struct ConstrData {}

///|
fn compare_lex(l : Array[() -> Int]) -> Int {
  for f in l {
    let c = f()
    if c != 0 {
      return c
    }
  }
  0
}

///|
fn[A] carray_compare(f : (A, A) -> Int, a1 : Array[A], a2 : Array[A]) -> Int {
  if physical_equal(a1, a2) {
    return 0
  }
  let c = a1.length().compare(a2.length())
  if c != 0 {
    return c
  }
  // CArray.compare compares from the last element down
  for i = a1.length() - 1; i >= 0; i = i - 1 {
    let c = f(a1[i], a2[i])
    if c != 0 {
      return c
    }
  }
  0
}

///|
fn constr_tag(c : @kernel.Constr) -> Int {
  match c {
    Rel(_) => 0
    Var(_) => 1
    Meta(_) => 2
    Evar(_) => 3
    Sort(_) => 4
    Prod(_) => 5
    Lambda(_) => 6
    LetIn(_) => 7
    App(_) => 8
    Const(_) => 9
    Ind(_) => 10
    Construct(_) => 11
    Case(_) => 12
    Fix(_) => 13
    CoFix(_) => 14
    Proj(_) => 15
    Int(_) => 16
    Float(_) => 17
    String(_) => 18
    Array(_) => 19
    Cast(_) => 20
  }
}

///|
/// ConstrData.compare
pub fn ConstrData::compare(t1 : @kernel.Constr, t2 : @kernel.Constr) -> Int {
  let f = ConstrData::compare
  match (t1, t2) {
    (Cast(c1, _, _), _) => f(c1, t2)
    (_, Cast(c2, _, _)) => f(t1, c2)
    // Why this special case?
    (App(Cast(c1, _, _), l1), _) => f(@kernel.mk_app(c1, l1), t2)
    (_, App(Cast(c2, _, _), l2)) => f(t1, @kernel.mk_app(c2, l2))
    (Rel(n1), Rel(n2)) => n1.compare(n2)
    (Var(id1), Var(id2)) => id1.compare(id2)
    (Meta(m1), Meta(m2)) => m1.compare(m2)
    (Evar(e1, l1), Evar(e2, l2)) =>
      compare_lex([
        () => e1.compare(e2),
        () => {
          // SList.compare: lexicographic on the option lists
          let a1 = l1.to_array()
          let a2 = l2.to_array()
          let n = if a1.length() < a2.length() { a1.length() } else { a2.length() }
          for i in 0..<n {
            let c = match (a1[i], a2[i]) {
              (None, None) => 0
              (None, Some(_)) => -1
              (Some(_), None) => 1
              (Some(x), Some(y)) => f(x, y)
            }
            if c != 0 {
              return c
            }
          }
          a1.length().compare(a2.length())
        },
      ])
    (Sort(s1), Sort(s2)) => Compare::compare(s1, s2)
    (Prod(_, t1, c1), Prod(_, t2, c2)) | (Lambda(_, t1, c1), Lambda(_, t2, c2)) =>
      compare_lex([() => f(t1, t2), () => f(c1, c2)])
    (LetIn(_, b1, t1, c1), LetIn(_, b2, t2, c2)) =>
      compare_lex([() => f(b1, b2), () => f(t1, t2), () => f(c1, c2)])
    (App(c1, l1), App(c2, l2)) =>
      compare_lex([() => f(c1, c2), () => carray_compare(f, l1, l2)])
    (Const(c1, _), Const(c2, _)) => Compare::compare(c1, c2)
    (Ind(i1, _), Ind(i2, _)) => Compare::compare(i1, i2)
    (Construct(c1, _), Construct(c2, _)) => Compare::compare(c1, c2)
    (Case(_, _, pms1, p1, iv1, c1, bl1), Case(_, _, pms2, p2, iv2, c2, bl2)) =>
      compare_lex([
        () => carray_compare(f, pms1, pms2),
        () => f(p1.body, p2.body),
        () => match (iv1, iv2) {
          (NoInvert, NoInvert) => 0
          (NoInvert, CaseInvert(_)) => -1
          (CaseInvert(_), NoInvert) => 1
          (CaseInvert(i1), CaseInvert(i2)) => carray_compare(f, i1, i2)
        },
        () => f(c1, c2),
        () => carray_compare(
          (b1 : @kernel.CaseBranch, b2 : @kernel.CaseBranch) => f(b1.body, b2.body),
          bl1,
          bl2,
        ),
      ])
    (Fix(f1), Fix(f2)) =>
      compare_lex([
        () => carray_compare((a : Int, b : Int) => a.compare(b), f1.recindxs, f2.recindxs),
        () => f1.index.compare(f2.index),
        () => carray_compare(f, f1.decl.types, f2.decl.types),
        () => carray_compare(f, f1.decl.bodies, f2.decl.bodies),
      ])
    (CoFix(f1), CoFix(f2)) =>
      compare_lex([
        () => f1.index.compare(f2.index),
        () => carray_compare(f, f1.decl.types, f2.decl.types),
        () => carray_compare(f, f1.decl.bodies, f2.decl.bodies),
      ])
    (Proj(p1, _, c1), Proj(p2, _, c2)) =>
      compare_lex([() => Compare::compare(p1, p2), () => f(c1, c2)])
    (Int(i1), Int(i2)) => @kernel.uint63_compare(i1, i2)
    (Float(f1), Float(f2)) => @kernel.float64_total_compare(f1, f2)
    (String(s1), String(s2)) => @kernel.pstring_compare(s1, s2)
    (Array(_, t1, def1, ty1), Array(_, t2, def2, ty2)) =>
      compare_lex([
        () => carray_compare(f, t1, t2),
        () => f(def1, def2),
        () => f(ty1, ty2),
      ])
    _ => constr_tag(t1).compare(constr_tag(t2))
  }
}

///|
/// ConstrData.equal
pub fn ConstrData::equal(m : @kernel.Constr, n : @kernel.Constr) -> Bool {
  ConstrData::compare(m, n) == 0
}

///|
fn hcombine(x : Int, y : Int) -> Int {
  x * 65599 + y
}

///|
fn hcombinesmall(x : Int, y : Int) -> Int {
  x * 7 + y
}

///|
fn hash_term_array(t : Array[@kernel.Constr]) -> Int {
  let mut acc = 0
  for x in t {
    acc = hcombine(acc, ConstrData::hash(x))
  }
  acc
}

///|
/// ConstrData.hash: a hash compatible with [ConstrData::equal] (casts are
/// ignored, as are binder names and universe instances of the cases).
pub fn ConstrData::hash(t : @kernel.Constr) -> Int {
  match t {
    Var(i) => hcombinesmall(1, Hash::hash(i))
    Sort(s) => hcombinesmall(2, Hash::hash(s))
    Cast(c, _, _) => ConstrData::hash(c)
    Prod(_, t, c) => hcombinesmall(4, hcombine(ConstrData::hash(t), ConstrData::hash(c)))
    Lambda(_, t, c) =>
      hcombinesmall(5, hcombine(ConstrData::hash(t), ConstrData::hash(c)))
    LetIn(_, b, t, c) =>
      hcombinesmall(
        6,
        hcombine(
          ConstrData::hash(b),
          hcombine(ConstrData::hash(t), ConstrData::hash(c)),
        ),
      )
    App(Cast(c, _, _), l) => ConstrData::hash(@kernel.mk_app(c, l))
    App(c, l) => hcombinesmall(7, hcombine(hash_term_array(l), ConstrData::hash(c)))
    Evar(e, l) =>
      hcombinesmall(
        8,
        hcombine(
          e,
          l.skip_fold(init=0, (acc, t) => hcombine(ConstrData::hash(t), acc)),
        ),
      )
    Const(c, _) => hcombinesmall(9, Hash::hash(c))
    Ind(ind, _) => hcombinesmall(10, Hash::hash(ind))
    Construct(c, _) => hcombinesmall(11, Hash::hash(c))
    Case(_, _, pms, p, iv, c, bl) => {
      let hiv = match iv {
        NoInvert => 0
        CaseInvert(indices) => hcombinesmall(1, hash_term_array(indices))
      }
      let mut hbl = 0
      for b in bl {
        hbl = hcombine(hbl, ConstrData::hash(b.body))
      }
      hcombinesmall(
        12,
        hcombine(
          ConstrData::hash(c),
          hcombine(
            hiv,
            hcombine(
              hash_term_array(pms),
              hcombine(ConstrData::hash(p.body), hbl),
            ),
          ),
        ),
      )
    }
    Fix(f) =>
      hcombinesmall(
        13,
        hcombine(hash_term_array(f.decl.bodies), hash_term_array(f.decl.types)),
      )
    CoFix(f) =>
      hcombinesmall(
        14,
        hcombine(hash_term_array(f.decl.bodies), hash_term_array(f.decl.types)),
      )
    Meta(n) => hcombinesmall(15, n)
    Rel(n) => hcombinesmall(16, n)
    Proj(p, _, c) => hcombinesmall(17, hcombine(Hash::hash(p), ConstrData::hash(c)))
    Int(i) => hcombinesmall(18, @kernel.uint63_hash(i))
    Float(f) => hcombinesmall(19, @kernel.float64_hash(f))
    String(s) => hcombinesmall(20, @kernel.pstring_hash(s))
    Array(_, t, def, ty) =>
      hcombinesmall(
        21,
        hcombine(
          hash_term_array(t),
          hcombine(ConstrData::hash(def), ConstrData::hash(ty)),
        ),
      )
  }
}
