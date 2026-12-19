// Port of plugins/ltac2_ltac1/tac2core_ltac1.ml: Ltac1 in Ltac2 (the FFI
// primitives of Ltac2.Ltac1, the ML objects of the [ltac1:(...)] and
// [ltac1val:(...)] quotations) and Ltac2 in Ltac1 (the [ltac2:(...)] and
// [ltac2val:(...)] quotations of Ltac1, the [ltac2:Ltac1.lambda] argument
// and the [ltac2_eval] ML tactic).
//
// Deviations:
// * [ltac2_ltac1_plugin] is the package-level constant of
//   ltac2_ltac1_plugin.mbt; [pname], [define], [return], [gtypref],
//   [core_prefix], [ltac1_core], [t_ltac1], [ltac1_lambda], [make0],
//   [pr_ltac2in1_ids], [typ_ltac2], [cast_typ] and [ltac2_eval] are private
//   ([t2core1_]); [ltac1] is [Tac2quote_ltac1.ltac1] (same package).
// * [Id.of_string_soft] is the identity on the valid identifiers ["t"] and
//   ["lambda"].
// * The [let () = ...] blocks are the functions [init_tac2core_ltac1_1] to
//   [init_tac2core_ltac1_5] (consecutive blocks grouped), and the
//   registering top-level [let]s ([wit_ltac2_val], [wit_ltac2in1],
//   [wit_ltac2in1_val], [typ_ltac2], [ltac2_eval]) are kept alive, both in
//   source order, by init_order.mbt.
// * [List.fold_left2] on lists of different lengths raises
//   [Invalid_argument "List.fold_left2"] (unreachable: Ltac2 closures are
//   applied to as many arguments as their arity); [Id.Map.get] of a missing
//   variable, [assert false] and the impossible [Val.eq] failures of
//   [cast_typ] abort; [Empty.abort] is [@pretyping.Empty::abort].
// * [List.fold_right] over the arguments of [ltac1_apply] (numbering the
//   last argument [x0]) and over the bound identifiers of [ltac2val] is a
//   fold over the reversed list.

///|
/// [pname ?plugin s]
fn t2core1_pname(
  plugin~ : String = ltac2_ltac1_plugin,
  s : String,
) -> @ltac2.MlTacticName {
  { mltac_plugin: plugin, mltac_tactic: s, }
}

///|
/// [define ?plugin s]
fn[F] t2core1_define(
  plugin? : String,
  s : String,
  spec : @ltac2.Spec[F],
  f : F,
) -> Unit {
  @ltac2.define(t2core1_pname(plugin?, s), spec, f)
}

///|
/// [return x]
fn[A] t2core1_return(x : A) -> @engine.Tactic[A] {
  @engine.tcl_unit(x)
}

///|
/// [List.fold_left2 f acc l1 l2]
fn[A, B, C] t2core1_fold_left2(
  f : (A, B, C) -> A,
  acc : A,
  l1 : @list.List[B],
  l2 : @list.List[C],
) -> A raise {
  match (l1, l2) {
    (Empty, Empty) => acc
    (More(x, tail=r1), More(y, tail=r2)) =>
      t2core1_fold_left2(f, f(acc, x, y), r1, r2)
    _ => raise @clib.InvalidArgument("List.fold_left2")
  }
}

// Ltac1 in Ltac2 -------------------------------------------------------------

///|
/// [ltac1_ref], [ltac1_run], [ltac1_apply] and the conversions between
/// Ltac1 and Ltac2 values ([let () = define ...] blocks, in source order).
fn init_tac2core_ltac1_1() -> Unit {
  t2core1_define(
    "ltac1_ref",
    @ltac2.arrow(@ltac2.list(@ltac2.ident), @ltac2.ret(ltac1)),
    ids => {
      let r = match ids.rev() {
        Empty => raise @library.NotFound
        More(id, tail=rpath) => {
          let path = @kernel.DirPath::make(rpath.rev().to_array())
          let fp = @library.make_path(path, id)
          if @ltac.exists_tactic(fp) {
            match
              @ltac.locate_extended_all_tactic(@library.qualid_of_path(fp)) {
              More(kn, ..) => kn
              Empty => raise Failure("hd")
            }
          } else {
            raise @library.NotFound
          }
        }
      }
      @ltac.Value::of_closure(@ltac.default_ist(), @ltac.interp_ltac(r))
    },
  )
  t2core1_define("ltac1_run", @ltac2.arrow(ltac1, @ltac2.tac(@ltac2.unit)), v => {
    @ltac.tactic_of_val(@ltac.default_ist(), v)
  })
  t2core1_define(
    "ltac1_apply",
    @ltac2.arrow(
      ltac1,
      @ltac2.arrow(
        @ltac2.list(ltac1),
        @ltac2.arrow(@ltac2.closure, @ltac2.tac(@ltac2.unit)),
      ),
    ),
    f => {
      args => {
        k => {
          let k = (ret : @pretyping.Val) => {
            @engine.tcl_ignore(
              @ltac2.apply(k, @list.List([@ltac2.repr_of(ltac1, ret)])),
            )
          }
          let fold = (
            arg : @pretyping.Val,
            acc : (
              Int32,
              @list.List[@ltac.GlobTacticArg],
              @sorted_map.SortedMap[String, @pretyping.Val],
            ),
          ) => {
            let (i, vars, lfun) = acc
            let id = "x" + i.to_string()
            let x : @ltac.GlobTacticArg = Reference(ArgVar(@lib.CAst::make(id)))
            (i + 1, vars.prepend(x), lfun.insert(id, arg))
          }
          let mut acc = (0, @list.List::new(), @sorted_map.SortedMap::empty())
          for arg in args.rev() {
            acc = fold(arg, acc)
          }
          let (_, args, lfun) = acc
          let lfun = lfun.insert("F", f)
          let ist = { ..@ltac.default_ist(), lfun, }
          let tac : @ltac.GlobTacticExpr = @lib.CAst::make(
            TacArg(
              TacCall(@lib.CAst::make((ArgVar(@lib.CAst::make("F")), args))),
            ),
          )
          @ltac.val_interp(ist, tac, k)
        }
      }
    },
  )
  t2core1_define("ltac1_of_int", @ltac2.arrow(@ltac2.int, @ltac2.ret(ltac1)), n => {
    @ltac.Value::of_int(n)
  })
  t2core1_define(
    "ltac1_to_int",
    @ltac2.arrow(ltac1, @ltac2.ret(@ltac2.option(@ltac2.int))),
    v => @ltac.Value::to_int(v),
  )
  t2core1_define(
    "ltac1_of_constr",
    @ltac2.arrow(@ltac2.constr, @ltac2.ret(ltac1)),
    c => @ltac.Value::of_constr(c),
  )
  t2core1_define(
    "ltac1_to_constr",
    @ltac2.arrow(ltac1, @ltac2.ret(@ltac2.option(@ltac2.constr))),
    v => @ltac.Value::to_constr(v),
  )
  t2core1_define(
    "ltac1_of_preterm",
    @ltac2.arrow(@ltac2.preterm, @ltac2.ret(ltac1)),
    c => @ltac.Value::of_uconstr(c),
  )
  t2core1_define(
    "ltac1_to_preterm",
    @ltac2.arrow(ltac1, @ltac2.ret(@ltac2.option(@ltac2.preterm))),
    v => @ltac.Value::to_uconstr(v),
  )
  t2core1_define(
    "ltac1_of_ident",
    @ltac2.arrow(@ltac2.ident, @ltac2.ret(ltac1)),
    id => @ltac.Value::of_ident(id),
  )
  t2core1_define(
    "ltac1_to_ident",
    @ltac2.arrow(ltac1, @ltac2.ret(@ltac2.option(@ltac2.ident))),
    v => @ltac.Value::to_ident(v),
  )
  t2core1_define(
    "ltac1_of_list",
    @ltac2.arrow(@ltac2.list(ltac1), @ltac2.ret(ltac1)),
    l => {
      @pretyping.Geninterp::val_inject(
        @pretyping.Geninterp::val_base(@pretyping.Geninterp::val_typ_list()),
        l,
      )
    },
  )
  t2core1_define(
    "ltac1_to_list",
    @ltac2.arrow(ltac1, @ltac2.ret(@ltac2.option(@ltac2.list(ltac1)))),
    v => @ltac.Value::to_list(v),
  )
  t2core1_define(
    "ltac1_tag_name",
    @ltac2.arrow(ltac1, @ltac2.ret(@ltac2.string)),
    v => v.typ_repr(),
  )
}

///|
/// [gtypref kn]
fn[A] t2core1_gtypref(kn : @kernel.KerName) -> @ltac2.GlbTypexpr[A] {
  GTypRef(Other(kn), @list.List::new())
}

///|
/// [core_prefix path n]
fn t2core1_core_prefix(path : @kernel.ModPath, n : String) -> @kernel.KerName {
  @kernel.KerName::make(path, n)
}

///|
/// [ltac1_core n]
fn t2core1_ltac1_core(n : String) -> @kernel.KerName {
  t2core1_core_prefix(@ltac2.ltac1_prefix, n)
}

///|
/// [t_ltac1]
let t2core1_t_ltac1 : @kernel.KerName = t2core1_ltac1_core("t")

///|
/// [ltac1_lambda]
let t2core1_ltac1_lambda : @kernel.KerName = t2core1_ltac1_core("lambda")

///|
/// The [intern] of the ML objects of [wit_ltac1] and [wit_ltac1val]; [ret]
/// is the type of the quotation once applied to its bound identifiers.
fn t2core1_intern_ltac1(
  ret : @kernel.KerName,
  ist : @interp.GlobSign,
  x : (@list.List[@lib.CAst[String]], @ltac.RawTacticExpr),
) -> (
  @ltac2.OrGlbTacexpr[(@list.List[String], @ltac.GlobTacticExpr)],
  @ltac2.GlbTypexpr[Int32],
) raise {
  let (ids, tac) = x
  let ids = ids.map(id => id.v)
  // Prevent inner calls to Ltac2 values
  let extra = @ltac2.drop_ltac2_env(ist.extra)
  let ltacvars = ids.rev().fold(init=ist.ltacvars, (s, id) => s.insert(id))
  let ist = { ..ist, extra, ltacvars, }
  let (_, tac) = @interp.intern(@ltac.wit_tactic)(ist, tac)
  let ty = ids.fold(init=t2core1_gtypref(ret), (ty, _) => {
    GTypArrow(t2core1_gtypref(t2core1_t_ltac1), ty)
  })
  (GlbVal((ids, tac)), ty)
}

///|
/// The Ltac1 environment binding the identifiers of a quotation to the
/// Ltac2 arguments of its closure.
fn t2core1_ltac1_ist(
  ids : @list.List[String],
  args : @list.List[@ltac2.Valexpr],
) -> @ltac.InterpSign raise {
  let add = (
    lfun : @sorted_map.SortedMap[String, @pretyping.Val],
    id : String,
    v : @ltac2.Valexpr,
  ) => {
    let v = @ltac2.repr_to(ltac1, v)
    lfun.insert(id, v)
  }
  let lfun = t2core1_fold_left2(add, @sorted_map.SortedMap::empty(), ids, args)
  let ist : @ltac2.Environment = { env_ist: @sorted_map.SortedMap::empty(), }
  let lfun = @ltac2.set_env(ist, lfun)
  let ist = @ltac.default_ist()
  { ..ist, lfun, }
}

///|
/// [ids |- ] prefix of the printers of [ltac1:(...)] (glob level).
fn t2core1_pr_ids_glb(ids : @list.List[String]) -> @lib.Pp {
  if ids.is_empty() {
    @lib.mt()
  } else {
    @lib.pr_sequence(id => @lib.str(id), ids) +
    @lib.spc() +
    @lib.str("|-") +
    @lib.spc()
  }
}

///|
/// [ids |- ] prefix of the raw printers of [ltac1:(...)] and
/// [ltac1val:(...)].
fn t2core1_pr_ids_raw(ids : @list.List[@lib.CAst[String]]) -> @lib.Pp {
  if ids.is_empty() {
    @lib.mt()
  } else {
    @lib.pr_sequence((id : @lib.CAst[String]) => @lib.str(id.v), ids) +
    @lib.spc() +
    @lib.str("|-") +
    @lib.spc()
  }
}

///|
/// The ML objects of the [ltac1:(...)] and [ltac1val:(...)] quotations
/// (two [let () = define_ml_object ...] blocks).
fn init_tac2core_ltac1_2() -> Unit {
  let obj : @ltac2.MlObject[
    (@list.List[@lib.CAst[String]], @ltac.RawTacticExpr),
    (@list.List[String], @ltac.GlobTacticExpr),
  ] = {
    ml_intern: (ist, x) => t2core1_intern_ltac1(@ltac2.refs_t_unit, ist, x),
    ml_subst: (s, x) => {
      let (ids, tac) = x
      (ids, @pretyping.Gensubst::substitute(@ltac.wit_tactic)(s, tac))
    },
    ml_interp: (_, x) => {
      let (ids, tac) = x
      let clos = (args : @list.List[@ltac2.Valexpr]) => {
        let ist = t2core1_ltac1_ist(ids, args)
        let tac : @engine.Tactic[Unit] = @ltac.eval_tactic_ist(ist, tac)
        @engine.tcl_bind(tac, _ => t2core1_return(@ltac2.refs_v_unit))
      }
      let len = ids.length()
      if len == 0 {
        clos(@list.List::new())
      } else {
        t2core1_return(@ltac2.of_closure(@ltac2.abstract_(len, clos)))
      }
    },
    ml_print: (env, _sigma, x) => {
      let (ids, tac) = x
      let ids = t2core1_pr_ids_glb(ids)
      @lib.str("ltac1:(") + ids + @ltac.pr_glob_tactic(env, tac) + @lib.str(")")
    },
    ml_raw_print: (env, sigma, x) => {
      let (ids, tac) = x
      let ids = t2core1_pr_ids_raw(ids)
      @lib.str("ltac1:(") +
      ids +
      @ltac.pr_raw_tactic(env, sigma, tac) +
      @lib.str(")")
    },
  }
  @ltac2.define_ml_object(wit_ltac1, obj)
  let obj : @ltac2.MlObject[
    (@list.List[@lib.CAst[String]], @ltac.RawTacticExpr),
    (@list.List[String], @ltac.GlobTacticExpr),
  ] = {
    ml_intern: (ist, x) => t2core1_intern_ltac1(t2core1_t_ltac1, ist, x),
    ml_subst: (s, x) => {
      let (ids, tac) = x
      (ids, @pretyping.Gensubst::substitute(@ltac.wit_tactic)(s, tac))
    },
    ml_interp: (_, x) => {
      let (ids, tac) = x
      let clos = (args : @list.List[@ltac2.Valexpr]) => {
        let ist = t2core1_ltac1_ist(ids, args)
        t2core1_return(@ltac2.repr_of(ltac1, @ltac.Value::of_closure(ist, tac)))
      }
      let len = ids.length()
      if len == 0 {
        clos(@list.List::new())
      } else {
        t2core1_return(@ltac2.of_closure(@ltac2.abstract_(len, clos)))
      }
    },
    ml_print: (env, _sigma, x) => {
      let (ids, tac) = x
      let ids = if ids.is_empty() {
        @lib.mt()
      } else {
        @lib.pr_sequence(id => @lib.str(id), ids) + @lib.str(" |- ")
      }
      @lib.str("ltac1val:(") +
      ids +
      @ltac.pr_glob_tactic(env, tac) +
      @lib.str(")")
    },
    ml_raw_print: (env, sigma, x) => {
      let (ids, tac) = x
      let ids = t2core1_pr_ids_raw(ids)
      @lib.str("ltac1val:(") +
      ids +
      @ltac.pr_raw_tactic(env, sigma, tac) +
      @lib.str(")")
    },
  }
  @ltac2.define_ml_object(wit_ltac1val, obj)
}

// Ltac2 in Ltac1 -------------------------------------------------------------

///|
/// [make0 name]
fn[R : @clib.VoCodec, G : @clib.VoCodec] t2core1_make0(
  name : String,
) -> @pretyping.GenargType[R, G, @pretyping.Val] {
  let wit = @pretyping.Genarg::make0(name)
  @pretyping.Geninterp::register_val0(
    wit,
    Some(@pretyping.Geninterp::val_any()),
  )
  wit
}

///|
/// [wit_ltac2_val]: embedding Ltac2 closures of type [Ltac1.t -> Ltac1.t]
/// inside Ltac1. There is no relevant data because arguments are passed by
/// conventional names.
pub let wit_ltac2_val : @pretyping.GenargType[
  @pretyping.Empty,
  Unit,
  @pretyping.Val,
] = t2core1_make0("ltac2:Ltac1.lambda")

///|
/// [wit_ltac2in1]: Ltac2 quotations in Ltac1 code.
pub let wit_ltac2in1 : @pretyping.GenargType[
  (@list.List[@lib.CAst[String]], @ltac2.RawTacexpr),
  (@list.List[String], @ltac2.GlbTacexpr),
  @pretyping.Val,
] = t2core1_make0("ltac2in1")

///|
/// [wit_ltac2in1_val]: Ltac2 quotations in Ltac1 returning Ltac1 values.
/// When ids are bound interning turns them into Ltac1.lambda.
pub let wit_ltac2in1_val : @pretyping.GenargType[
  (@list.List[@lib.CAst[String]], @ltac2.RawTacexpr),
  @ltac2.GlbTacexpr,
  @pretyping.Val,
] = t2core1_make0("ltac2in1val")

///|
/// [pr_ltac2in1_ids ids]
fn t2core1_pr_ltac2in1_ids(ids : @list.List[String]) -> @lib.Pp {
  if ids.is_empty() {
    @lib.mt()
  } else {
    @lib.hov(0, @lib.pr_sequence(id => @lib.str(id), ids) + @lib.str(" |- "))
  }
}

///|
/// [Id.Set.of_list ids]
fn t2core1_id_set_of_list(
  ids : @list.List[String],
) -> @sorted_set.SortedSet[String] {
  ids.fold(init=@sorted_set.SortedSet::empty(), (s, id) => s.insert(id))
}

///|
/// [create name wit] (local to the [let () =] block declaring the
/// [ltac2:(...)] and [ltac2val:(...)] quotations; a package-level function
/// since it is used at two witness types)
fn[G, T] t2core1_create_quotation(
  name : String,
  wit : @pretyping.GenargType[
    (@list.List[@lib.CAst[String]], @ltac2.RawTacexpr),
    G,
    T,
  ],
) -> Unit {
  let e = @ltac2.tac2expr_in_env
  let inject : ((@lib.Loc?, (@list.List[@lib.CAst[String]], @ltac2.RawTacexpr))) -> @ltac.RawTacticArg raise = x => {
    let (_loc, v) = x
    TacGeneric(
      Some(name),
      @pretyping.Genarg::in_gen(@pretyping.Genarg::rawwit(wit), v),
    )
  }
  @ltac.create_ltac_quotation(
    plugin=ltac2_ltac1_plugin,
    name,
    inject,
    (e, None),
  )
}

///|
/// The printers, internalisation and substitution functions of
/// [wit_ltac2in1] and [wit_ltac2in1_val], and the [ltac2:(...)] and
/// [ltac2val:(...)] quotations of Ltac1 ([let () = ...] blocks, in source
/// order).
fn init_tac2core_ltac1_3() -> Unit {
  let pr_raw : ((@list.List[@lib.CAst[String]], @ltac2.RawTacexpr)) -> @printing.PrinterResult raise = x => {
    let (ids, e) = x
    @printing.PrinterBasic((_env, _sigma) => {
      let ids = ids.map(v => v.v)
      t2core1_pr_ltac2in1_ids(ids) +
      @ltac2.pr_rawexpr_gen(E5, avoid=t2core1_id_set_of_list(ids), e)
    })
  }
  let pr_glb : ((@list.List[String], @ltac2.GlbTacexpr)) -> @printing.PrinterResult raise = x => {
    let (ids, e) = x
    @printing.PrinterBasic((_env, _sigma) => {
      t2core1_pr_ltac2in1_ids(ids) +
      @ltac2.pr_glbexpr(avoid=t2core1_id_set_of_list(ids), e)
    })
  }
  @printing.register_print0(
    wit_ltac2in1, pr_raw, pr_glb, @printing.generic_val_print,
  )
  let pr_raw : ((@list.List[@lib.CAst[String]], @ltac2.RawTacexpr)) -> @printing.PrinterResult raise = x => {
    let (ids, e) = x
    @printing.PrinterBasic((_env, _sigma) => {
      let ids = ids.map(v => v.v)
      t2core1_pr_ltac2in1_ids(ids) +
      @ltac2.pr_rawexpr_gen(E5, avoid=t2core1_id_set_of_list(ids), e)
    })
  }
  let pr_glb : (@ltac2.GlbTacexpr) -> @printing.PrinterResult raise = e => {
    @printing.PrinterBasic((_env, _sigma) => {
      @ltac2.pr_glbexpr(avoid=@sorted_set.SortedSet::empty(), e)
    })
  }
  @printing.register_print0(
    wit_ltac2in1_val, pr_raw, pr_glb, @printing.generic_val_print,
  )
  // [Genintern.register_intern0 wit_ltac2in1]
  let intern = (
    ist : @interp.GlobSign,
    x : (@list.List[@lib.CAst[String]], @ltac2.RawTacexpr),
  ) => {
    let (ids, tac) = x
    let t_ltac1 = @ltac2.monomorphic(
      GTypRef(Other(t2core1_t_ltac1), @list.List::new()),
    )
    let bnd = ids.map(id => (@kernel.Name::Name(id.v), t_ltac1))
    let tac = @ltac2.genintern_warn_not_unit(ist, bnd, tac)
    (ist, (ids.map(id => id.v), tac))
  }
  @interp.register_intern0(wit_ltac2in1, intern)
  // [Genintern.register_intern0 wit_ltac2in1_val]
  let add_lambda = (id : @lib.CAst[String], tac : @ltac2.RawTacexpr) => {
    let pat : @ltac2.RawPatexpr = @lib.CAst::make(
      loc?=id.loc,
      CPatVar(@kernel.Name::Name(id.v)),
    )
    let loc = tac.loc
    let mk = (v : @ltac2.RawTacexprR) => @lib.CAst::make(loc?, v)
    let lam = mk(CTacFun(@list.List([pat]), tac))
    mk(
      CTacApp(
        mk(CTacRef(AbsKn(TacConstant(t2core1_ltac1_lambda)))),
        @list.List([lam]),
      ),
    )
  }
  let intern = (
    ist : @interp.GlobSign,
    x : (@list.List[@lib.CAst[String]], @ltac2.RawTacexpr),
  ) => {
    let (bnd, tac) = x
    let tac = bnd.rev().fold(init=tac, (tac, id) => add_lambda(id, tac))
    let tac = @ltac2.genintern(
      ist,
      @list.List::new(),
      GTypRef(Other(t2core1_t_ltac1), @list.List::new()),
      tac,
    )
    (ist, tac)
  }
  @interp.register_intern0(wit_ltac2in1_val, intern)
  @pretyping.Gensubst::register_subst0(wit_ltac2in1, (s, x) => {
    let (ids, e) = x
    (ids, @ltac2.subst_expr(s, e))
  })
  @pretyping.Gensubst::register_subst0(wit_ltac2in1_val, (s, e) => {
    @ltac2.subst_expr(s, e)
  })
  t2core1_create_quotation("ltac2", wit_ltac2in1)
  t2core1_create_quotation("ltac2val", wit_ltac2in1_val)
}

///|
/// [typ_ltac2]: Ltac1 runtime representation of Ltac2 closures.
let t2core1_typ_ltac2 : @pretyping.ValTyp[@ltac2.Valexpr] = @pretyping.Geninterp::val_create(
  "ltac2:ltac2_eval",
)

///|
/// [cast_typ tag v]
fn[A] t2core1_cast_typ(tag : @pretyping.ValTyp[A], v : @pretyping.Val) -> A {
  match v.prj(tag) {
    Some(v) => v
    None => abort("Assert_failure: Tac2core_ltac1.cast_typ")
  }
}

///|
/// [Id.Map.get id lfun] ([CMap.get]: [assert false] on a missing key)
fn t2core1_lfun_get(
  id : String,
  lfun : @sorted_map.SortedMap[String, @pretyping.Val],
) -> @pretyping.Val {
  match lfun.get(id) {
    Some(v) => v
    None => abort("Assert_failure: Id.Map.get")
  }
}

///|
/// The printer of [typ_ltac2], the functions of [wit_ltac2_val] and the
/// primitive [ltac1_lambda] ([let () = ...] blocks, in source order).
fn init_tac2core_ltac1_4() -> Unit {
  @printing.register_val_print0(t2core1_typ_ltac2, _ => {
    TopPrinterBasic(() => @lib.str("<ltac2 closure>"))
  })
  // This is a hack similar to Tacentries.ml_val_tactic_extend
  let intern_fun : (@interp.GlobSign, @pretyping.Empty) -> (
    @interp.GlobSign,
    Unit,
  ) raise = (_, e) => {
    let r : (@interp.GlobSign, Unit) = e.abort()
    r
  }
  let subst_fun = (_ : @kernel.Substitution, v : Unit) => v
  @interp.register_intern0(wit_ltac2_val, intern_fun)
  @pretyping.Gensubst::register_subst0(wit_ltac2_val, subst_fun)
  // These are bound names and not relevant
  let tac_id = "F"
  let arg_id = "X"
  let interp_fun = (ist : @ltac.InterpSign, _ : Unit) => {
    let tac = t2core1_cast_typ(
      t2core1_typ_ltac2,
      t2core1_lfun_get(tac_id, ist.lfun),
    )
    let arg = t2core1_lfun_get(arg_id, ist.lfun)
    let tac = @ltac2.to_closure(tac)
    @engine.tcl_bind(
      @ltac2.apply(tac, @list.List([@ltac2.repr_of(ltac1, arg)])),
      ans => {
        let ans = @ltac2.repr_to(ltac1, ans)
        @ltac.ftactic_return(ans)
      },
    )
  }
  @ltac.register_interp0(wit_ltac2_val, interp_fun)
  t2core1_define(
    "ltac1_lambda",
    @ltac2.arrow(@ltac2.valexpr, @ltac2.ret(ltac1)),
    f => {
      let body : @ltac.GlobTacticArg = TacGeneric(
        Some(ltac2_ltac1_plugin),
        @pretyping.Genarg::in_gen(@pretyping.Genarg::glbwit(wit_ltac2_val), ()),
      )
      let clos : @ltac.GlobTacticExpr = @lib.CAst::make(
        TacFun(
          (
            @list.List([@kernel.Name::Name(arg_id)]),
            @lib.CAst::make(TacArg(body)),
          ),
        ),
      )
      let f = @pretyping.Geninterp::val_inject(
        @pretyping.Geninterp::val_base(t2core1_typ_ltac2),
        f,
      )
      let lfun = @sorted_map.SortedMap::singleton(tac_id, f)
      let ist = { ..@ltac.default_ist(), lfun, }
      @ltac.Value::of_closure(ist, clos)
    },
  )
}

///|
/// The initialiser of [ltac2_eval]: registers the ML tactic.
fn t2core1_make_ltac2_eval() -> @ltac.MlTacticEntry {
  let ml_name : @ltac.MlTacticName = {
    mltac_plugin: ltac2_ltac1_plugin,
    mltac_tactic: "ltac2_eval",
  }
  let eval_fun = (args : @list.List[@pretyping.Val], _ist : @ltac.InterpSign) => {
    match args {
      Empty => abort("Assert_failure: Tac2core_ltac1.ltac2_eval")
      More(tac, tail=args) => {
        // By convention the first argument is the tactic being applied, the
        // rest being the arguments it should be fed with
        let tac = t2core1_cast_typ(t2core1_typ_ltac2, tac)
        let tac = @ltac2.to_closure(tac)
        let args = args.map(arg => @ltac2.repr_of(ltac1, arg))
        @engine.tcl_ignore(@ltac2.apply(tac, args))
      }
    }
  }
  @ltac.register_ml_tactic(ml_name, [eval_fun])
  { mltac_name: ml_name, mltac_index: 0, }
}

///|
/// [ltac2_eval]
let t2core1_ltac2_eval : @ltac.MlTacticEntry = t2core1_make_ltac2_eval()

///|
/// The Ltac1 interpretation functions of [wit_ltac2in1] and
/// [wit_ltac2in1_val] ([let () = ...] blocks, in source order).
fn init_tac2core_ltac1_5() -> Unit {
  let interp = (
    ist : @ltac.InterpSign,
    x : (@list.List[String], @ltac2.GlbTacexpr),
  ) => {
    let (ids, tac) = x
    match ids {
      Empty => {
        // Evaluate the Ltac2 quotation eagerly
        let idtac = @ltac.Value::of_closure(
          { ..ist, lfun: @sorted_map.SortedMap::empty(), },
          @lib.CAst::make(TacId(@list.List::new())),
        )
        let ist : @ltac2.Environment = {
          env_ist: @sorted_map.SortedMap::empty(),
        }
        @engine.tcl_bind(@ltac2.interp(ist, tac), _ => {
          let v = idtac
          @ltac.ftactic_return(v)
        })
      }
      More(_) => {
        // Return a closure [@f := {blob} |- fun ids => ltac2_eval(f, ids) ]
        // This name cannot clash with Ltac2 variables which are all lowercase
        let self_id = "F"
        let nas = ids.map(id => @kernel.Name::Name(id))
        let mk_arg = (id : String) => {
          let arg : @ltac.GlobTacticArg = Reference(ArgVar(@lib.CAst::make(id)))
          arg
        }
        let args = ids.map(mk_arg)
        let clos : @ltac.GlobTacticExpr = @lib.CAst::make(
          TacFun(
            (
              nas,
              @lib.CAst::make(
                TacML(t2core1_ltac2_eval, args.prepend(mk_arg(self_id))),
              ),
            ),
          ),
        )
        let self_ = @ltac2.GlbTacexpr::GTacFun(
          ids.map(id => @kernel.Name::Name(id)),
          tac,
        )
        let self_ = @ltac2.interp_value(
          { env_ist: @sorted_map.SortedMap::empty(), },
          self_,
        )
        let self_ = @pretyping.Geninterp::val_inject(
          @pretyping.Geninterp::val_base(t2core1_typ_ltac2),
          self_,
        )
        let ist = {
          ..ist,
          lfun: @sorted_map.SortedMap::singleton(self_id, self_),
        }
        @ltac.ftactic_return(@ltac.Value::of_closure(ist, clos))
      }
    }
  }
  @ltac.register_interp0(wit_ltac2in1, interp)
  let interp = (_ist : @ltac.InterpSign, tac : @ltac2.GlbTacexpr) => {
    let ist : @ltac2.Environment = { env_ist: @sorted_map.SortedMap::empty(), }
    @engine.tcl_bind(@ltac2.interp(ist, tac), v => {
      let v = @ltac2.repr_to(ltac1, v)
      @ltac.ftactic_return(v)
    })
  }
  @ltac.register_interp0(wit_ltac2in1_val, interp)
}
