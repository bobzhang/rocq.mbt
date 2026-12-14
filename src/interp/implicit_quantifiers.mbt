// Port of interp/implicit_quantifiers.ml: generalizable variables and the
// inference of implicitly quantified variables.
//
// Deviations:
// * [free_vars_of_constr_expr c ?bound l] is named
//   [implicit_quantifiers_free_vars_of_constr_expr(c, l, bound?)]
//   ([Constrexpr_ops.free_vars_of_constr_expr] has the OCaml name in this
//   package); the optional argument comes last. It is in
//   implicit_quantifiers_part2.mbt together with [implicit_application]
//   (they use [Constrexpr_ops.fold_constr_expr_with_binders], see
//   constrexpr_ops_part2.mbt).
// * [declare_generalizable ~local] has the labelled argument [local_~]
//   ([local] is reserved).
// * [Id.Pred.t] is [@library.StringPred]; the summary [generalizable-ident]
//   and the libobject [GENERALIZED-IDENT] are registered at initialisation.
// * [Not_found] of [Nametab.locate_extended] / [Nametab.locate] is
//   [@library.NotFound] (other errors, e.g. warnings turned into errors,
//   propagate); [destClassAppExpl] returns an [Option] ([None] for
//   [Not_found]); [Environ.lookup_named] is the [Option]-returning
//   [Env::lookup_named].
// * [Namegen.next_ident_away_from] takes a non-raising predicate in
//   src/engine while [make_fresh]'s predicate ([is_freevar], which looks
//   up the Nametab) may raise: [iq_next_ident_away_from] is the same
//   algorithm ([mangle_id] then [increment_subscript] while bad) with a
//   [raise?] predicate.
// * [Impargs.manual_implicits] is written out as
//   [@list.List[@lib.CAst[(@kernel.Name, Bool)?]]] (= [ManualImplicits]).

///|
let iq_generalizable_table : Ref[@library.StringPred] = @library.Summary::ref_(
  name="generalizable-ident",
  @library.StringPred::empty(),
)

///|
fn iq_declare_generalizable_ident(
  table : @library.StringPred,
  lid : @lib.CAst[String],
) -> @library.StringPred raise @lib.UserError {
  let { loc, v: id } = lid
  if id != @engine.root_of_id(id) {
    @lib.user_err(
      loc?,
      @lib.str(id) +
      @lib.str(
        " is not declarable as generalizable identifier: it must have no trailing digits, quote, or _.",
      ),
    )
  }
  if table.mem(id) {
    @lib.user_err(
      loc?,
      @lib.str(id) +
      @lib.str(" is already declared as a generalizable identifier."),
    )
  } else {
    table.add(id)
  }
}

///|
fn iq_add_generalizable(
  gen : @list.List[@lib.CAst[String]]?,
  table : @library.StringPred,
) -> @library.StringPred raise @lib.UserError {
  match gen {
    None => @library.StringPred::empty()
    Some(Empty) => @library.StringPred::empty().complement()
    Some(l) =>
      l.fold(init=table, (table, lid) => iq_declare_generalizable_ident(
        table, lid,
      ))
  }
}

///|
fn iq_cache_generalizable_type(
  o : (Bool, @list.List[@lib.CAst[String]]?),
) -> Unit raise @lib.UserError {
  let (_, cmd) = o
  iq_generalizable_table.val = iq_add_generalizable(
    cmd,
    iq_generalizable_table.val,
  )
}

///|
fn iq_load_generalizable_type(
  _i : Int,
  o : (Bool, @list.List[@lib.CAst[String]]?),
) -> Unit raise @lib.UserError {
  let (_, cmd) = o
  iq_generalizable_table.val = iq_add_generalizable(
    cmd,
    iq_generalizable_table.val,
  )
}

///|
let iq_in_generalizable : ((Bool, @list.List[@lib.CAst[String]]?)) -> @clib.Dyn = @library.declare_object({
  ..@library.default_object("GENERALIZED-IDENT"),
  load_function: (i, o) => iq_load_generalizable_type(i, o),
  cache_function: o => iq_cache_generalizable_type(o),
  classify_function: o => if o.0 { Dispose } else { Keep },
})

///|
/// [declare_generalizable ~local gen]
pub fn declare_generalizable(
  local_~ : Bool,
  gen : @list.List[@lib.CAst[String]]?,
) -> Unit raise {
  @library.Lib::add_leaf(iq_in_generalizable((local_, gen)))
}

///|
fn iq_find_generalizable_ident(id : String) -> Bool {
  iq_generalizable_table.val.mem(@engine.root_of_id(id))
}

///|
fn iq_is_global(id : String) -> Bool raise {
  try {
    ignore(@library.Nametab::locate_extended(@library.qualid_of_ident(id)))
    true
  } catch {
    @library.NotFound => false
    e => raise e
  }
}

///|
fn iq_is_named(id : String, env : @kernel.Env) -> Bool {
  env.lookup_named(id) is Some(_)
}

///|
fn iq_is_freevar(
  ids : @sorted_set.SortedSet[String],
  env : @kernel.Env,
  x : String,
) -> Bool raise {
  !(ids.contains(x) || iq_is_named(x, env) || iq_is_global(x))
}

// Auxiliary functions for the inference of implicitly quantified variables.

///|
fn[T] iq_ungeneralizable(loc : @lib.Loc?, id : String) -> T raise @lib.UserError {
  @lib.user_err(
    loc?,
    @lib.str("Unbound and ungeneralizable variable ") +
    @lib.str(id) +
    @lib.str("."),
  )
}

///|
fn iq_generalizable_vars(
  bound : @sorted_set.SortedSet[String],
  vs : @list.List[@lib.CAst[String]],
  c : @pretyping.GlobConstr,
) -> @list.List[@lib.CAst[String]] raise {
  match c.get() {
    GVar(id) => {
      let loc = c.loc
      if iq_is_freevar(bound, @library.Global::env(), id) {
        if vs.any(x => x.v == id) {
          vs
        } else {
          vs.prepend(@lib.CAst::make(loc?, id))
        }
      } else {
        vs
      }
    }
    _ => {
      let g : (String, @sorted_set.SortedSet[String]) -> @sorted_set.SortedSet[
          String,
        ] raise = (id, s) => s.insert(id)
      @pretyping.fold_glob_constr_with_binders(
        g,
        (bound, vs, c) => iq_generalizable_vars(bound, vs, c),
        bound,
        vs,
        c,
      )
    }
  }
}

///|
/// [generalizable_vars_of_glob_constr ?bound ?allowed rt]: the
/// generalizable free ids in left-to-right order with the location of
/// their first occurrence.
pub fn generalizable_vars_of_glob_constr(
  bound? : @sorted_set.SortedSet[String] = @sorted_set.SortedSet::empty(),
  allowed? : @sorted_set.SortedSet[String] = @sorted_set.SortedSet::empty(),
  rt : @pretyping.GlobConstr,
) -> @list.List[@lib.CAst[String]] raise {
  let vars = iq_generalizable_vars(bound, @list.List([]), rt).rev()
  vars.each(lid => if !(allowed.contains(lid.v) ||
    iq_find_generalizable_ident(lid.v)) {
    iq_ungeneralizable(lid.loc, lid.v)
  })
  vars
}

///|
/// [Namegen.next_ident_away_from] with a predicate that may raise.
fn iq_next_ident_away_from(
  id : String,
  bad : (String) -> Bool raise?,
) -> String raise? {
  let mut id = @engine.mangle_id(id)
  while bad(id) {
    id = @engine.increment_subscript(id)
  }
  id
}

///|
/// [make_fresh ids env x]
pub fn make_fresh(
  ids : @sorted_set.SortedSet[String],
  env : @kernel.Env,
  x : String,
) -> String raise {
  iq_next_ident_away_from(x, x => !iq_is_freevar(ids, env, x))
}

///|
fn iq_next_name_away_from(
  na : @kernel.Name,
  avoid : @sorted_set.SortedSet[String],
) -> String raise {
  match na {
    Anonymous => make_fresh(avoid, @library.Global::env(), "anon")
    Name(id) => make_fresh(avoid, @library.Global::env(), id)
  }
}

///|
fn iq_is_class_arg(env : @kernel.Env, c : @kernel.Constr) -> Bool {
  match c {
    Prod(_, _, c) | Cast(c, _, _) | LetIn(_, _, _, c) => iq_is_class_arg(env, c)
    _ => {
      let (c, _) = @kernel.decompose_app(c)
      // [destRef]
      let r : @kernel.GlobRef? = match c {
        Var(id) => Some(VarRef(id))
        Const(kn, _) => Some(ConstRef(kn))
        Ind(ind, _) => Some(IndRef(ind))
        Construct(cstr, _) => Some(ConstructRef(cstr))
        _ => None
      }
      match r {
        None => false
        Some(r) => @pretyping.is_class(env, r)
      }
    }
  }
}

///|
fn iq_combine_params_aux(
  env : @kernel.Env,
  named : @list.List[(String, ConstrExpr)],
  ids : @list.List[ConstrExpr],
  avoid : @sorted_set.SortedSet[String],
  app : @list.List[(ConstrExpr, @lib.CAst[Explicitation]?)],
  need : @list.List[@kernel.RelDecl],
) -> (@list.List[ConstrExpr], @sorted_set.SortedSet[String]) raise {
  match need {
    Empty =>
      match app {
        Empty => (ids.rev(), avoid)
        More((x, _), tail=_) =>
          @lib.user_err(
            loc?=constr_loc(x),
            @lib.str("Typeclass does not expect more arguments"),
          )
      }
    More(LocalDef(_), tail=need) =>
      iq_combine_params_aux(env, named, ids, avoid, app, need)
    More(LocalAssum({ name: Name(id), .. }, _), tail=need) if named.lookup(id)
      is Some(t) => iq_combine_params_aux(env, named, ids.prepend(t), avoid, app, need)
    More(decl, tail=need) =>
      match (app, iq_is_class_arg(env, decl.get_type())) {
        (More((x, _), tail=app), false) =>
          iq_combine_params_aux(env, named, ids.prepend(x), avoid, app, need)
        (Empty, false) | (_, true) => {
          let id2 = iq_next_name_away_from(decl.name(), avoid)
          let t2 : ConstrExpr = @lib.CAst::make(
            CRef(@library.qualid_of_ident(id2), None),
          )
          iq_combine_params_aux(
            env,
            named,
            ids.prepend(t2),
            avoid.insert(id2),
            app,
            need,
          )
        }
      }
  }
}

///|
/// [combine_params env avoid applied needed]
fn iq_combine_params(
  env : @kernel.Env,
  avoid : @sorted_set.SortedSet[String],
  applied : @list.List[(ConstrExpr, @lib.CAst[Explicitation]?)],
  needed : @list.List[@kernel.RelDecl],
) -> (@list.List[ConstrExpr], @sorted_set.SortedSet[String]) raise {
  // [List.partition]
  let named = []
  let rest = []
  for x in applied {
    match x {
      (t, Some({ loc, v: ExplByName(id) })) => {
        let is_id = (decl : @kernel.RelDecl) => @kernel.Name::Name(id) ==
          decl.name()
        if !needed.any(is_id) {
          @lib.user_err(loc?, @lib.str("Wrong argument name: ") + @lib.str(id))
        }
        named.push((id, t))
      }
      _ => rest.push(x)
    }
  }
  iq_combine_params_aux(
    env,
    @list.List(named),
    @list.List([]),
    avoid,
    @list.List(rest),
    needed,
  )
}

///|
/// [destClassAppExpl]: [None] for OCaml's [Not_found].
fn iq_dest_class_app_expl(
  cl : ConstrExpr,
) -> @lib.CAst[
  (
    @library.Qualid,
    @list.List[(ConstrExpr, @lib.CAst[Explicitation]?)],
    InstanceExpr?,
  ),
]? {
  let loc = cl.loc
  match cl.v {
    CApp({ v: CRef(ref_, inst), .. }, l) =>
      Some(@lib.CAst::make(loc?, (ref_, l, inst)))
    CRef(ref_, inst) => Some(@lib.CAst::make(loc?, (ref_, @list.List([]), inst)))
    _ => None
  }
}

///|
let iq_warn_ignoring_implicit_status : @lib.WarnMsg[@kernel.Name] = @lib.CWarnings::create(
  name="ignoring-implicit-status",
  category=@lib.CoreCategories::implicits(),
  (na : @kernel.Name) => @lib.strbrk("Ignoring implicit status of product binder ") +
    @lib.str(na.to_string()) +
    @lib.strbrk(" and following binders"),
)

///|
fn iq_add_impl(
  loc : @lib.Loc?,
  na : @kernel.Name,
  bk : @pretyping.BindingKind,
  l : @list.List[@lib.CAst[(@kernel.Name, Bool)?]],
) -> @list.List[@lib.CAst[(@kernel.Name, Bool)?]] {
  match bk {
    NonMaxImplicit => l.prepend(@lib.CAst::make(loc?, Some((na, false))))
    MaxImplicit => l.prepend(@lib.CAst::make(loc?, Some((na, true))))
    Explicit => l.prepend(@lib.CAst::make(loc?, None))
  }
}

///|
fn iq_implicits_of_glob_constr_aux(
  with_products : Bool,
  c : @pretyping.GlobConstr,
) -> @list.List[@lib.CAst[(@kernel.Name, Bool)?]] raise {
  match c.get() {
    GProd(na, _, bk, _, b) =>
      if with_products {
        iq_add_impl(None, na, bk, iq_implicits_of_glob_constr_aux(with_products, b))
      } else {
        match bk {
          NonMaxImplicit | MaxImplicit =>
            iq_warn_ignoring_implicit_status.warn(na, loc?=c.loc)
          Explicit => ()
        }
        @list.List([])
      }
    GLambda(na, _, bk, t, b) =>
      iq_add_impl(
        t.loc,
        na,
        bk,
        iq_implicits_of_glob_constr_aux(with_products, b),
      )
    GLetIn(_, _, _, _, c) => iq_implicits_of_glob_constr_aux(with_products, c)
    GRec(fix_kind, _, args, _, bds) => {
      let nb = match fix_kind {
        GFix(_, n) => n
        GCoFix(n) => n
      }
      args[nb]
      .rev()
      .fold(
        init=iq_implicits_of_glob_constr_aux(with_products, bds[nb]),
        (l, d) => {
          let (na, _, bk, t, _) = d
          match t {
            Some(_) => l
            None => iq_add_impl(c.loc, na, bk, l)
          }
        },
      )
    }
    _ => @list.List([])
  }
}

///|
/// [implicits_of_glob_constr ?with_products l]
pub fn implicits_of_glob_constr(
  with_products? : Bool = true,
  l : @pretyping.GlobConstr,
) -> @list.List[@lib.CAst[(@kernel.Name, Bool)?]] raise {
  iq_implicits_of_glob_constr_aux(with_products, l)
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(iq_generalizable_table)
  @clib.keep_alive(iq_in_generalizable)
  @clib.keep_alive(iq_warn_ignoring_implicit_status)
}
