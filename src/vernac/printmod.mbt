// Port of vernac/printmod.ml (+ printmod.mli): printing of inductive
// definitions ([pr_mutual_inductive_body]), modules ([print_module], the
// output of [Print Module]) and module types ([print_modtype], [Print Module
// Type]).
//
// Deviations:
// - The variant [short] (= [OnlyNames | WithContents]) is the private enum
//   [PmodExtent]; the option reference [short] is [pmod_short].
// - [print_functor fty fatom ...] is generic over the functor body (a module
//   expression or a structure); its [fty] argument is always
//   [print_modtype] upstream, so [pmod_print_functor] calls it directly and
//   takes only [fatom].
// - [Not_found] (from [Nametab.shortest_qualid_of_module]/[_of_modtype],
//   [Util.List.assoc_f], [MPfile] in [print_local_modpath],
//   [Declaremods.Interp.import_module] and [get_typ_expr_alg]) is
//   [@library.NotFound]; handlers look through located errors and re-raise
//   any other error. [assert false] on [MEwith] in [flatten_app] and
//   [print_mod_expr] aborts.
// - OCaml evaluates the operands of [++] right to left: where several
//   operands may raise (or register names), the rightmost one is computed
//   first.
// - Private helpers carry the prefix [pmod_].

///|
/// [Printmod.Tag.definition]
let pmod_tag_definition_name : String = "module.definition"

///|
/// [Printmod.Tag.keyword]
let pmod_tag_keyword_name : String = "module.keyword"

///|
fn pmod_tag_definition(s : @lib.Pp) -> @lib.Pp {
  @lib.tag(pmod_tag_definition_name, s)
}

///|
fn pmod_tag_keyword(s : @lib.Pp) -> @lib.Pp {
  @lib.tag(pmod_tag_keyword_name, s)
}

///|
/// [type short = OnlyNames | WithContents]
priv enum PmodExtent {
  OnlyNames
  WithContents
}

///|
/// [short]: the option "Short Module Printing".
let pmod_short : Ref[Bool] = {
  let r = Ref(false)
  @library.declare_bool_option({
    optstage: Interp,
    optdepr: None,
    optkey: ["Short", "Module", "Printing"],
    optread: () => r.val,
    optwrite: v => r.val = v,
  }) catch {
    e => abort("Printmod: " + @lib.string_of_ppcmds(@lib.CErrors::print(e)))
  }
  r
}

///|
let pmod_fake_top_counter : Ref[Int32] = Ref(0)

///|
/// [mk_fake_top]: each time we have to print a non-globally visible
/// structure, we place its elements in a fake fresh namespace.
fn pmod_mk_fake_top() -> String {
  pmod_fake_top_counter.val += 1
  "FAKETOP" + pmod_fake_top_counter.val.to_string()
}

///|
fn pmod_def(s : String) -> @lib.Pp {
  pmod_tag_definition(@lib.str(s))
}

///|
fn pmod_keyword(s : String) -> @lib.Pp {
  pmod_tag_keyword(@lib.str(s))
}

///|
fn pmod_get_new_id(
  avoid : @sorted_set.SortedSet[String],
  id : String,
) -> String raise {
  @engine.next_ident_away_from(id, id => {
    avoid.contains(id) ||
    ({
      let dir = @library.make_path(@kernel.DirPath::empty(), id)
      @library.Nametab::exists_module(dir) || @library.Nametab::exists_dir(dir)
    })
  })
}

///|
/// [prlist_with_sep sep pr l] with a raising [pr] (applied left to right, as
/// [List.map]).
fn[A] pmod_prlist_with_sep(
  sep : () -> @lib.Pp,
  pr : (A) -> @lib.Pp raise?,
  l : @list.List[A],
) -> @lib.Pp raise? {
  let pps = []
  for x in l {
    pps.push(pr(x))
  }
  @lib.prlist_with_sep(sep, x => x, @list.List(pps))
}

///|
/// [prlist pr l] with a raising [pr].
fn[A] pmod_prlist(
  pr : (A) -> @lib.Pp raise?,
  l : @list.List[A],
) -> @lib.Pp raise? {
  let pps = []
  for x in l {
    pps.push(pr(x))
  }
  @lib.prlist(x => x, @list.List(pps))
}

// ---------------------------------------------------------------------------
// Inductive declarations

///|
fn pmod_print_params(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  params : @kernel.RelContext,
) -> @lib.Pp raise {
  if params.length() == 0 {
    @lib.mt()
  } else {
    @printing.pr_rel_context(env, sigma, params) + @lib.brk(1, 2)
  }
}

///|
fn pmod_print_constructors(
  envpar : @kernel.Env,
  sigma : @engine.EvarMap,
  names : Array[String],
  types : Array[@kernel.Constr],
) -> @lib.Pp raise {
  let pairs = names.mapi((i, n) => (n, types[i]))
  let pc = pmod_prlist_with_sep(
    () => @lib.brk(1, 0) + @lib.str("| "),
    (p : (String, @kernel.Constr)) => {
      let (id, c) = p
      let pc = @printing.pr_lconstr_env(envpar, sigma, c)
      @lib.str(id) + @lib.str(" : ") + pc
    },
    @list.List(pairs),
  )
  @lib.hv(0, @lib.str("  ") + pc)
}

///|
fn pmod_build_ind_type(
  mip : (@kernel.MutualInductiveBody, @kernel.OneInductiveBody),
  u : @kernel.Instance,
) -> @kernel.Constr {
  @kernel.type_of_inductive(mip, u)
}

///|
/// [get_fields]
fn pmod_get_fields(c : @kernel.Constr) -> Array[(String, Bool, @kernel.Constr)] {
  let l : Array[(String, Bool, @kernel.Constr)] = []
  let mut subst : @list.List[@kernel.Constr] = @list.List([])
  let mut c = c
  while true {
    match c {
      Prod(na, t, c1) => {
        let id = match na.name {
          Name(id) => id
          Anonymous => "_"
        }
        l.push((id, true, @kernel.substl(subst.to_array(), t)))
        subst = subst.prepend(@kernel.Constr::Var(id))
        c = c1
      }
      LetIn(na, b, _, c1) => {
        let id = match na.name {
          Name(id) => id
          Anonymous => "_"
        }
        l.push((id, false, @kernel.substl(subst.to_array(), b)))
        subst = subst.prepend(@kernel.Constr::Var(id))
        c = c1
      }
      _ => break
    }
  }
  l
}

///|
fn pmod_print_fields(
  envpar : @kernel.Env,
  sigma : @engine.EvarMap,
  cstrtypes : Array[@kernel.Constr],
) -> @lib.Pp raise {
  let fields = pmod_get_fields(cstrtypes[0])
  @lib.hv(
    2,
    @lib.str("{ ") +
    pmod_prlist_with_sep(
      () => @lib.str(";") + @lib.brk(2, 0),
      (f : (String, Bool, @kernel.Constr)) => {
        let (id, b, c) = f
        let pc = @printing.pr_lconstr_env(envpar, sigma, c)
        @lib.str(id) + @lib.str(if b { " : " } else { " := " }) + pc
      },
      @list.List(fields),
    ),
  ) +
  @lib.str(" }")
}

///|
fn pmod_is_canonical_as(
  env : @kernel.Env,
  ind : @kernel.Inductive,
  indname : String,
  id : String,
) -> Bool {
  // See record.ml
  let canonical_id = canonical_inhabitant_id(
    isclass=@pretyping.is_class(env, IndRef(ind)),
    indname,
  )
  id == canonical_id
}

///|
fn pmod_print_as(
  env : @kernel.Env,
  ind : @kernel.Inductive,
  indname : String,
  na : @kernel.Name,
) -> @lib.Pp {
  match na {
    Anonymous => @lib.mt() // TODO: get the "as" name also for non-primitive records
    Name(id) =>
      if pmod_is_canonical_as(env, ind, indname, id) {
        @lib.mt()
      } else {
        @lib.str(" as ") + @lib.str(id)
      }
  }
}

///|
fn pmod_print_one_inductive(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  mib : @kernel.MutualInductiveBody,
  ind : @kernel.Inductive,
) -> @lib.Pp raise {
  let i = ind.idx
  let u = @kernel.make_abstract_instance(
    @kernel.inductive_polymorphic_context(mib),
  )
  let mip = mib.mind_packets[i]
  let paramdecls = @kernel.inductive_paramdecls(mib, u)
  let (env_params, params) = @engine.make_all_rel_context_name_different(
    env,
    @engine.EvarMap::from_env(env),
    @engine.of_rel_context(paramdecls),
  )
  let nparamdecls = params.length()
  let args = params.instance(0)
  let arity = env.hnf_prod_applist_decls(
    nparamdecls,
    pmod_build_ind_type((mib, mip), u),
    args,
  )
  let cstrtypes = @kernel.type_of_constructors(ind, u, (mib, mip))
  let cstrtypes = cstrtypes.map(c => {
    @kernel.decompose_prod_n_decls(nparamdecls, c).1
  })
  let isrecord : @kernel.Name? = match mip.mind_record {
    NotRecord => None
    FakeRecord => Some(Anonymous)
    PrimRecord(id~, ..) => Some(Name(id))
  }
  if isrecord is Some(_) && cstrtypes.length() != 1 {
    abort("Printmod.print_one_inductive: assertion failed")
  }
  let inst = if @kernel.inductive_is_polymorphic(mib) {
    @printing.pr_universe_instance(sigma, u)
  } else {
    @lib.mt()
  }
  let rest = match isrecord {
    None =>
      @lib.brk(0, 2) +
      pmod_print_constructors(env_params, sigma, mip.mind_consnames, cstrtypes)
    Some(as_clause) => {
      let pas = pmod_print_as(env, ind, mip.mind_typename, as_clause)
      @lib.brk(1, 2) + pmod_print_fields(env_params, sigma, cstrtypes) + pas
    }
  }
  let parity = @printing.pr_lconstr_env(env_params, sigma, arity)
  let pparams = pmod_print_params(env, sigma, params)
  @lib.hov(
    0,
    @lib.str(mip.mind_typename) +
    inst +
    @lib.brk(1, 4) +
    pparams +
    @lib.str(": ") +
    parity +
    @lib.str(" :=") +
    (if isrecord is Some(_) {
      @lib.str(" ") + @lib.str(mip.mind_consnames[0])
    } else {
      @lib.mt()
    }),
  ) +
  rest
}

///|
/// [Printmod.pr_mutual_inductive_body env mind mib udecl]
pub fn pr_mutual_inductive_body(
  env : @kernel.Env,
  mind : @kernel.KerName,
  mib : @kernel.MutualInductiveBody,
  udecl : @engine.UnivNameList?,
) -> @lib.Pp raise {
  let inds = @list.List(
    Array::makei(mib.mind_packets.length(), x => {
      ({ mind, idx: x, } : @kernel.Inductive)
    }),
  )
  let keyword = match mib.mind_finite {
    Finite => "Inductive"
    CoFinite => "CoInductive"
    BiFinite =>
      match mib.mind_packets[0].mind_record {
        NotRecord => "Variant"
        FakeRecord => "Record"
        PrimRecord(..) => "Record"
      }
  }
  let udecl = udecl.map(x => (@kernel.GlobRef::IndRef({ mind, idx: 0, }), x))
  let auctx = @printing.fill_names(
    user_names?=udecl,
    @kernel.inductive_polymorphic_context(mib),
  )
  let sigma = @engine.EvarMap::from_auctx(env, auctx)
  let puniv = @printing.pr_universes(
    sigma,
    variance?=mib.mind_variance,
    mib.mind_universes,
  )
  @lib.hov(
    0,
    pmod_def(keyword) +
    @lib.spc() +
    pmod_prlist_with_sep(
      () => @lib.fnl() + @lib.str("  with "),
      ind => pmod_print_one_inductive(env, sigma, mib, ind),
      inds,
    ) +
    @lib.str(".") +
    puniv,
  )
}

// ---------------------------------------------------------------------------
// Modpaths

///|
fn pmod_print_local_modpath(
  locals : @list.List[(@kernel.MBId, String)],
  mp : @kernel.ModPath,
) -> @lib.Pp raise @library.NotFound {
  match mp {
    MPbound(mbid) =>
      match locals.lookup(mbid) {
        Some(id) => @lib.str(id)
        None => raise @library.NotFound
      }
    MPdot(mp, l) =>
      pmod_print_local_modpath(locals, mp) + @lib.str(".") + @lib.str(l)
    MPfile(_) => raise @library.NotFound
  }
}

///|
fn pmod_print_modpath(
  locals : @list.List[(@kernel.MBId, String)],
  mp : @kernel.ModPath,
) -> @lib.Pp raise @library.NotFound {
  let qid = @library.Nametab::shortest_qualid_of_module(mp) catch {
    @library.NotFound => return pmod_print_local_modpath(locals, mp)
  }
  @library.pr_qualid(qid)
}

///|
fn pmod_print_kn(
  locals : @list.List[(@kernel.MBId, String)],
  kn : @kernel.ModPath,
) -> @lib.Pp raise @library.NotFound {
  let qid = @library.Nametab::shortest_qualid_of_modtype(kn) catch {
    @library.NotFound =>
      return pmod_print_local_modpath(locals, kn) catch {
        @library.NotFound => pmod_print_modpath(locals, kn)
      }
  }
  @library.pr_qualid(qid)
}

///|
fn pmod_nametab_register_dir(obj_mp : @kernel.ModPath) -> Unit raise {
  let id = pmod_mk_fake_top()
  let obj_dir = @library.make_path(@kernel.DirPath::empty(), id)
  @library.Nametab::push_module(Until(1), obj_dir, obj_mp)
}

///|
/// Nota: the [global_reference] we register in the nametab below might
/// differ from internal ones, since we cannot recreate here the canonical
/// part of constant and inductive names, but only the user names. This works
/// nonetheless since we search now [Nametab.the_globrevtab] modulo user
/// name.
fn pmod_nametab_register_body(
  mp : @kernel.ModPath,
  dir : @kernel.DirPath,
  field : (String, @kernel.StructureFieldBody),
) -> Unit raise {
  let push = (id : String, r : @kernel.GlobRef) => {
    @library.Nametab::push(
      Until(1 + dir.ids.length()),
      @library.make_path(dir, id),
      r,
    )
  }
  let (l, body) = field
  match body {
    SFBmodule(_) => () // TODO
    SFBmodtype(_) => () // TODO
    SFBrules(_) => () // TODO?
    SFBconst(_) => push(l, ConstRef(@kernel.KerName::make(mp, l)))
    SFBmind(mib) => {
      let mind = @kernel.KerName::make(mp, l)
      for i, mip in mib.mind_packets {
        push(mip.mind_typename, IndRef({ mind, idx: i, }))
        for j, id in mip.mind_consnames {
          push(id, ConstructRef({ ind: { mind, idx: i, }, idx: j + 1, }))
        }
      }
    }
  }
}

///|
/// [import_module]
/// TODO only import printing-relevant objects (or find a way to print
/// without importing)
fn pmod_import_module(
  export_flag~ : @library.ExportFlag,
  mp : @kernel.ModPath,
) -> Unit raise {
  DeclaremodsInterp::import_module(@library.unfiltered, export_flag~, mp)
}

///|
fn pmod_nametab_register_module_body(
  mp : @kernel.ModPath,
  struc : @kernel.StructureBody,
) -> Unit raise {
  // If [mp] is a globally visible module, we simply import it
  pmod_import_module(export_flag=Import, mp) catch {
    e if @lib.Loc::strip(e) is @library.NotFound => {
      // Otherwise we try to emulate an import by playing with nametab
      pmod_nametab_register_dir(mp)
      for f in struc {
        pmod_nametab_register_body(mp, @kernel.DirPath::empty(), f)
      }
    }
    e => raise e
  }
}

///|
fn pmod_get_typ_expr_alg(
  mtb : @kernel.ModuleTypeBody,
) -> @kernel.ModuleAlgExpr raise @library.NotFound {
  match @kernel.mod_type_alg(mtb) {
    Some(MENoFunctor(me)) => me
    _ => raise @library.NotFound
  }
}

///|
fn pmod_nametab_register_modparam(
  used : @sorted_set.SortedSet[String],
  mbid : @kernel.MBId,
  mtb : @kernel.ModuleTypeBody,
) -> String raise {
  let id = mbid.id
  match @kernel.mod_type(mtb) {
    MoreFunctor(_, _, _) => id // functorial param : nothing to register
    NoFunctor(struc) =>
      // We first try to use the algebraic type expression if any, via a
      // Declaremods function that converts back to module entries
      try {
        process_module_binding(mbid, pmod_get_typ_expr_alg(mtb))
        id
      } catch {
        e if @lib.CErrors::noncritical(e) => {
          // Otherwise, we try to play with the nametab ourselves
          let mp = @kernel.mp_bound(mbid)
          let id = pmod_get_new_id(used, id)
          let dir = @kernel.DirPath::make([id])
          pmod_nametab_register_dir(mp)
          for f in struc {
            pmod_nametab_register_body(mp, dir, f)
          }
          id
        }
        e => raise e
      }
  }
}

///|
fn pmod_print_body(
  is_impl : Bool,
  extent : PmodExtent,
  env : @kernel.Env,
  mp : @kernel.ModPath,
  field : (String, @kernel.StructureFieldBody),
) -> @lib.Pp raise {
  let (l, body) = field
  let name = @lib.str(l)
  let pp = match body {
    SFBmodule(_) => pmod_keyword("Module") + @lib.spc() + name
    SFBmodtype(_) => pmod_keyword("Module Type") + @lib.spc() + name
    SFBrules(_) => pmod_keyword("Rewrite Rule") + @lib.spc() + name // TODO: correct?
    SFBconst(cb) => {
      let auctx = @kernel.constant_polymorphic_context(cb)
      let contents = match extent {
        OnlyNames => @lib.mt()
        WithContents => {
          let auctx = @printing.fill_names(auctx)
          let sigma = @engine.EvarMap::from_auctx(env, auctx)
          let puniv = @printing.pr_abstract_universe_ctx(sigma, auctx)
          let pbody = match cb.const_body {
            Def(l) if is_impl =>
              @lib.spc() +
              @lib.hov(
                2,
                @lib.str(":= ") + @printing.pr_lconstr_env(env, sigma, l),
              )
            _ => @lib.mt()
          }
          let ptyp = @printing.pr_ltype_env(env, sigma, cb.const_type)
          @lib.str(" :") +
          @lib.spc() +
          @lib.hov(0, ptyp) +
          pbody +
          @lib.str(".") +
          puniv
        }
      }
      let kwd = match cb.const_body {
        Def(_) => pmod_def("Definition") + @lib.spc()
        OpaqueDef(_) if is_impl => pmod_def("Theorem") + @lib.spc()
        _ => pmod_def("Parameter") + @lib.spc()
      }
      kwd + name + contents
    }
    SFBmind(mib) =>
      match extent {
        WithContents =>
          pr_mutual_inductive_body(env, @kernel.KerName::make(mp, l), mib, None)
        OnlyNames => {
          let keyword = match mib.mind_finite {
            Finite => pmod_def("Inductive")
            BiFinite => pmod_def("Variant")
            CoFinite => pmod_def("CoInductive")
          }
          keyword + @lib.spc() + name
        }
      }
  }
  @lib.hov(2, pp)
}

///|
fn pmod_print_struct(
  is_impl : Bool,
  extent : PmodExtent,
  env : @kernel.Env,
  mp : @kernel.ModPath,
  struc : @kernel.StructureBody,
) -> @lib.Pp raise {
  pmod_prlist_with_sep(
    @lib.spc,
    f => pmod_print_body(is_impl, extent, env, mp, f),
    @list.List(struc),
  )
}

///|
fn pmod_print_structure(
  is_type : Bool,
  extent : PmodExtent,
  env : @kernel.Env,
  mp : @kernel.ModPath,
  _locals : @list.List[(@kernel.MBId, String)],
  struc : @kernel.StructureBody,
) -> @lib.Pp raise {
  // XXX: when printing signatures we overwrite already defined modules
  let env1 = env.overwrite_structure(mp, struc)
  pmod_nametab_register_module_body(mp, struc)
  let kwd = if is_type { "Sig" } else { "Struct" }
  @lib.hv(
    2,
    pmod_keyword(kwd) +
    @lib.spc() +
    pmod_print_struct(false, extent, env1, mp, struc) +
    @lib.brk(1, -2) +
    pmod_keyword("End"),
  )
}

///|
fn pmod_flatten_app(
  mexpr : @kernel.ModuleAlgExpr,
  l : @list.List[@kernel.ModPath],
) -> @list.List[@kernel.ModPath] {
  match mexpr {
    MEapply(mexpr, arg) => pmod_flatten_app(mexpr, l.prepend(arg))
    MEident(mp) => l.prepend(mp)
    MEwith(_, _) => abort("Printmod.flatten_app: assertion failed")
  }
}

///|
fn pmod_print_typ_expr(
  extent : PmodExtent,
  env : @kernel.Env,
  mp : @kernel.ModPath,
  locals : @list.List[(@kernel.MBId, String)],
  mty : @kernel.ModuleAlgExpr,
) -> @lib.Pp raise {
  match mty {
    MEident(kn) => pmod_print_kn(locals, kn)
    MEapply(_, _) => {
      let lapp = pmod_flatten_app(mty, @list.List([]))
      let (fapp, mapp) = match lapp {
        More(fapp, tail=mapp) => (fapp, mapp)
        Empty => abort("List.hd")
      }
      let pmapp = pmod_prlist_with_sep(
        @lib.spc,
        mp => pmod_print_modpath(locals, mp),
        mapp,
      )
      let pfapp = pmod_print_kn(locals, fapp)
      @lib.hov(3, @lib.str("(") + pfapp + @lib.spc() + pmapp + @lib.str(")"))
    }
    MEwith(me, WithDef(idl, (c, _))) => {
      let s = idl.join(".")
      let body = match extent {
        WithContents => {
          let sigma = @engine.EvarMap::from_env(env)
          let pc = @printing.pr_lconstr_env(env, sigma, c)
          @lib.spc() + @lib.str(":=") + @lib.spc() + pc
        }
        OnlyNames => @lib.mt()
      }
      let pme = pmod_print_typ_expr(extent, env, mp, locals, me)
      @lib.hov(
        2,
        pme +
        @lib.spc() +
        @lib.str("with") +
        @lib.spc() +
        pmod_def("Definition") +
        @lib.spc() +
        @lib.str(s) +
        body,
      )
    }
    MEwith(me, WithMod(idl, mp1)) => {
      let s = idl.join(".")
      let body = match extent {
        WithContents => {
          let pmp = pmod_print_modpath(locals, mp1)
          @lib.spc() + @lib.str(":=") + @lib.spc() + pmp
        }
        OnlyNames => @lib.mt()
      }
      let pme = pmod_print_typ_expr(extent, env, mp, locals, me)
      @lib.hov(
        2,
        pme +
        @lib.spc() +
        @lib.str("with") +
        @lib.spc() +
        pmod_keyword("Module") +
        @lib.spc() +
        @lib.str(s) +
        body,
      )
    }
  }
}

///|
fn pmod_print_mod_expr(
  _env : @kernel.Env,
  _mp : @kernel.ModPath,
  locals : @list.List[(@kernel.MBId, String)],
  me : @kernel.ModuleAlgExpr,
) -> @lib.Pp raise {
  match me {
    MEident(mp) => pmod_print_modpath(locals, mp)
    MEapply(_, _) => {
      let lapp = pmod_flatten_app(me, @list.List([]))
      @lib.hov(
        3,
        @lib.str("(") +
        pmod_prlist_with_sep(
          @lib.spc,
          mp => pmod_print_modpath(locals, mp),
          lapp,
        ) +
        @lib.str(")"),
      )
    }
    MEwith(_, _) => abort("Printmod.print_mod_expr: assertion failed") // No 'with' syntax for modules
  }
}

///|
fn[A] pmod_print_functor(
  fatom : (
    Bool,
    PmodExtent,
    @kernel.Env,
    @kernel.ModPath,
    @list.List[(@kernel.MBId, String)],
    A,
  ) -> @lib.Pp raise,
  is_type : Bool,
  extent : PmodExtent,
  env : @kernel.Env,
  mp : @kernel.ModPath,
  used : Ref[@sorted_set.SortedSet[String]],
  locals : @list.List[(@kernel.MBId, String)],
  f : @kernel.Functorize[@kernel.ModuleTypeBody, A],
) -> @lib.Pp raise {
  match f {
    NoFunctor(me) => fatom(is_type, extent, env, mp, locals, me)
    MoreFunctor(mbid, mtb1, me2) => {
      let id = pmod_nametab_register_modparam(used.val, mbid, mtb1)
      used.val = used.val.insert(id)
      let mp1 = @kernel.mp_bound(mbid)
      let pr_mtb1 = pmod_print_modtype(extent, env, mp1, used, locals, mtb1)
      let env1 = @kernel.add_module_parameter(mbid, mtb1, env)
      let avoid = locals.fold(init=@sorted_set.SortedSet::empty(), (accu, p) => {
        accu.insert(p.1)
      })
      let locals1 = locals.prepend((mbid, pmod_get_new_id(avoid, mbid.id)))
      let kwd = if is_type { "Funsig" } else { "Functor" }
      let prest = pmod_print_functor(
        fatom, is_type, extent, env1, mp, used, locals1, me2,
      )
      @lib.hov(
        2,
        pmod_keyword(kwd) +
        @lib.spc() +
        @lib.str("(") +
        @lib.str(id) +
        @lib.str(":") +
        pr_mtb1 +
        @lib.str(")") +
        @lib.spc() +
        prest,
      )
    }
  }
}

///|
fn pmod_expression_atom(
  is_type : Bool,
  extent : PmodExtent,
  env : @kernel.Env,
  mp : @kernel.ModPath,
  locals : @list.List[(@kernel.MBId, String)],
  me : @kernel.ModuleAlgExpr,
) -> @lib.Pp raise {
  if is_type {
    pmod_print_typ_expr(extent, env, mp, locals, me)
  } else {
    pmod_print_mod_expr(env, mp, locals, me)
  }
}

///|
fn pmod_print_expression(
  is_type : Bool,
  extent : PmodExtent,
  env : @kernel.Env,
  mp : @kernel.ModPath,
  used : Ref[@sorted_set.SortedSet[String]],
  locals : @list.List[(@kernel.MBId, String)],
  me : @kernel.Functorize[@kernel.ModuleTypeBody, @kernel.ModuleAlgExpr],
) -> @lib.Pp raise {
  pmod_print_functor(
    (is_type, extent, env, mp, locals, me) => {
      pmod_expression_atom(is_type, extent, env, mp, locals, me)
    },
    is_type,
    extent,
    env,
    mp,
    used,
    locals,
    me,
  )
}

///|
fn pmod_print_signature(
  is_type : Bool,
  extent : PmodExtent,
  env : @kernel.Env,
  mp : @kernel.ModPath,
  used : Ref[@sorted_set.SortedSet[String]],
  locals : @list.List[(@kernel.MBId, String)],
  sign : @kernel.ModuleSignature,
) -> @lib.Pp raise {
  pmod_print_functor(
    (is_type, extent, env, mp, locals, struc) => {
      pmod_print_structure(is_type, extent, env, mp, locals, struc)
    },
    is_type,
    extent,
    env,
    mp,
    used,
    locals,
    sign,
  )
}

///|
fn pmod_print_modtype(
  extent : PmodExtent,
  env : @kernel.Env,
  mp : @kernel.ModPath,
  used : Ref[@sorted_set.SortedSet[String]],
  locals : @list.List[(@kernel.MBId, String)],
  mtb : @kernel.ModuleTypeBody,
) -> @lib.Pp raise {
  match @kernel.mod_type_alg(mtb) {
    Some(me) => {
      let me = @kernel.annotate_module_expression(me, @kernel.mod_type(mtb))
      pmod_print_expression(true, extent, env, mp, used, locals, me)
    }
    None =>
      pmod_print_signature(
        true,
        extent,
        env,
        mp,
        used,
        locals,
        @kernel.mod_type(mtb),
      )
  }
}

// Since we might play with nametab above, we should reset to prior state
// after the printing

///|
fn pmod_print_expression_protected(
  is_type : Bool,
  extent : PmodExtent,
  env : @kernel.Env,
  mp : @kernel.ModPath,
  me : @kernel.Functorize[@kernel.ModuleTypeBody, @kernel.ModuleAlgExpr],
) -> @lib.Pp raise {
  VernacstateSystem::protect(
    e => {
      pmod_print_expression(
        is_type,
        extent,
        env,
        mp,
        Ref(@sorted_set.SortedSet::empty()),
        @list.List([]),
        e,
      )
    },
    me,
  )
}

///|
fn pmod_print_signature_protected(
  is_type : Bool,
  extent : PmodExtent,
  env : @kernel.Env,
  mp : @kernel.ModPath,
  me : @kernel.ModuleSignature,
) -> @lib.Pp raise {
  VernacstateSystem::protect(
    e => {
      pmod_print_signature(
        is_type,
        extent,
        env,
        mp,
        Ref(@sorted_set.SortedSet::empty()),
        @list.List([]),
        e,
      )
    },
    me,
  )
}

///|
fn pmod_unsafe_print_module(
  extent : PmodExtent,
  env : @kernel.Env,
  mp : @kernel.ModPath,
  with_body : Bool,
  mb : @kernel.ModuleBody,
) -> @lib.Pp raise {
  let name = pmod_print_modpath(@list.List([]), mp)
  let pr_equals = @lib.spc() + @lib.str(":= ")
  let body = match (with_body, @kernel.mod_expr(mb)) {
    (false, _) | (true, Abstract) => @lib.mt()
    (_, Algebraic(me)) => {
      let me = @kernel.annotate_module_expression(me, @kernel.mod_type(mb))
      pr_equals + pmod_print_expression_protected(false, extent, env, mp, me)
    }
    (_, Struct(_, sign)) => {
      let sign = @kernel.annotate_struct_body(sign, @kernel.mod_type(mb))
      pr_equals + pmod_print_signature_protected(false, extent, env, mp, sign)
    }
    (_, FullStruct) =>
      pr_equals +
      pmod_print_signature_protected(
        false,
        extent,
        env,
        mp,
        @kernel.mod_type(mb),
      )
  }
  let modtype = match (@kernel.mod_expr(mb), @kernel.mod_type_alg(mb)) {
    (FullStruct, _) => @lib.mt()
    (_, Some(ty)) => {
      let ty = @kernel.annotate_module_expression(ty, @kernel.mod_type(mb))
      @lib.brk(1, 1) +
      @lib.str(": ") +
      pmod_print_expression_protected(true, extent, env, mp, ty)
    }
    (_, _) =>
      @lib.brk(1, 1) +
      @lib.str(": ") +
      pmod_print_signature_protected(
        true,
        extent,
        env,
        mp,
        @kernel.mod_type(mb),
      )
  }
  @lib.hv(0, pmod_keyword("Module") + @lib.spc() + name + modtype + body)
}

///|
let pmod_warn_module_printing_fallback : @lib.WarnMsg[Unit] = @lib.CWarnings::create(
  name="module-printing-fallback",
  category=@lib.CoreCategories::vernacular(),
  _ => @lib.str("Could not print module contents; printing field names only."),
)

///|
fn pmod_print_with_fallback(
  printer : (PmodExtent) -> @lib.Pp raise,
) -> @lib.Pp raise {
  if pmod_short.val {
    printer(OnlyNames)
  } else {
    printer(WithContents) catch {
      e if @lib.CErrors::noncritical(e) => {
        let result = printer(OnlyNames)
        pmod_warn_module_printing_fallback.warn(())
        result
      }
      e => raise e
    }
  }
}

///|
/// [Printmod.print_module ~with_body mp]: the output of [Print Module mp].
pub fn print_module(with_body~ : Bool, mp : @kernel.ModPath) -> @lib.Pp raise {
  let me = @library.Global::lookup_module(mp)
  pmod_print_with_fallback(extent => {
    pmod_unsafe_print_module(extent, @library.Global::env(), mp, with_body, me)
  })
}

///|
/// [Printmod.print_modtype kn]: the output of [Print Module Type kn].
pub fn print_modtype(kn : @kernel.ModPath) -> @lib.Pp raise {
  let mtb = @library.Global::lookup_modtype(kn)
  let name = pmod_print_kn(@list.List([]), kn)
  @lib.hv(
    1,
    pmod_keyword("Module Type") +
    @lib.spc() +
    name +
    @lib.str(" =") +
    @lib.spc() +
    pmod_print_with_fallback(extent => {
      pmod_print_signature_protected(
        true,
        extent,
        @library.Global::env(),
        kn,
        @kernel.mod_type(mtb),
      )
    }),
  )
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(pmod_short)
  @clib.keep_alive(pmod_warn_module_printing_fallback)
}
