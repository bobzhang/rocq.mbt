// Port of vernac/prettyp.ml (+ prettyp.mli), part 1: the printers of
// [Print], [About] and [Print Implicit] for global references (types,
// implicit arguments, opacity, arguments status, ...), constants,
// inductives, section variables, abbreviations, judgments and the library
// contents ([Print All], [Print Section], [Inspect]). Part 2
// (prettyp_part2.mbt) contains the locatable objects, [print_name],
// [print_notation], [print_about], coercions, canonical projections, type
// classes and [Locate].
//
// Deviations:
// - Lists of informations ([Pp.t list]) are [Array[@lib.Pp]]s.
// - OCaml evaluates the operands of [++] and [@] and the arguments of
//   constructors right to left: where several of them may raise (or have
//   effects), the rightmost one is computed first.
// - [Not_found] (from [Environ.lookup_named], [Nametab],
//   [Arguments_renaming.arguments_names], [Structures.Structure.find_*],
//   [Coercionops], ...) is [@library.NotFound], or an [Option] where it
//   cannot escape; handlers look through located errors and re-raise any
//   other error. [assert false], [Option.get] on [None] and [List.hd []]
//   (an uncaught [Failure "hd"] in [print_notation_grammar]) are [abort],
//   [abort] and [raise Failure("hd")].
// - [UVars.Instance.pr] is not exported by src/printing; it is ported
//   privately ([ppr_instance_pr]).
// - [Libobject.Dyn.Map] handlers of [print_library_leaf] /
//   [print_full_pure_atomic] are projections of the atomic object on the
//   tags [Declare.Internal.objVariable] ([DeclareInternal::obj_variable]),
//   [Declare.Internal.Constant.tag] ([DeclareInternal::constant_tag]) and
//   [DeclareInd.Internal.objInductive] ([DeclareIndInternal::obj_inductive]),
//   tried in the same order.
// - Kernel names have no user/canonical pair (see PORTING.md, Kernel):
//   [QGlobRef.canonize] is the identity, so [canonical_info] and
//   [display_alias] always print nothing (their code is kept).
// - Private helpers carry the prefix [ppr_].

///|
/// [print_closed_sections]
pub let print_closed_sections : Ref[Bool] = Ref(false)

///|
fn ppr_pr_infos_list(l : Array[@lib.Pp]) -> @lib.Pp {
  @lib.v(0, @lib.prlist_with_sep(@lib.cut, x => x, @list.List(l)))
}

///|
fn ppr_with_line_skip(l : Array[@lib.Pp]) -> @lib.Pp {
  if l.is_empty() {
    @lib.mt()
  } else {
    @lib.fnl() + @lib.fnl() + ppr_pr_infos_list(l)
  }
}

///|
/// [blankline]: add a blank sentence in the list of infos
fn ppr_blankline() -> @lib.Pp {
  @lib.mt()
}

///|
fn ppr_add_colon(prefix : @lib.Pp) -> @lib.Pp {
  if @lib.ismt(prefix) {
    @lib.mt()
  } else {
    prefix + @lib.str(": ")
  }
}

///|
fn ppr_int_or_no(n : Int32) -> @lib.Pp {
  if n == 0 {
    @lib.str("no")
  } else {
    @lib.int(n)
  }
}

///|
/// [l1 @ l2 @ ...] on arrays.
fn ppr_concat(ls : Array[Array[@lib.Pp]]) -> Array[@lib.Pp] {
  let res = []
  for l in ls {
    res.append(l)
  }
  res
}

// ---------------------------------------------------------------------------
// Basic printing

///|
fn ppr_print_basename(cst : @kernel.KerName) -> @lib.Pp raise {
  @printing.pr_global(ConstRef(cst))
}

///|
fn ppr_type_of_global_for_print(
  env : @kernel.Env,
  r : @kernel.GlobRef,
) -> (@kernel.Constr, @kernel.AbstractContext) raise {
  if !env.is_template_polymorphic(r) {
    @kernel.type_of_global_in_context(env, r)
  } else {
    match r {
      ConstRef(_) | VarRef(_) =>
        abort("Prettyp.type_of_global_for_print: assertion failed")
      IndRef(ind) => {
        let (mib, mip) = @kernel.lookup_mind_specif(env, ind)
        let ty = mip.mind_user_arity
        (ty, ppr_template_of(mib).template_context)
      }
      ConstructRef({ ind, idx: ctor, }) => {
        let (mib, mip) = @kernel.lookup_mind_specif(env, ind)
        let ty = mip.mind_user_lc[ctor - 1]
        (ty, ppr_template_of(mib).template_context)
      }
    }
  }
}

///|
/// [Option.get mib.mind_template]
fn ppr_template_of(
  mib : @kernel.MutualInductiveBody,
) -> @kernel.TemplateUniverses {
  match mib.mind_template {
    Some(t) => t
    None => abort("Option.get")
  }
}

///|
fn ppr_print_ref(
  env : @kernel.Env,
  reduce : Bool,
  r : @kernel.GlobRef,
  udecl : @engine.UnivNameList?,
) -> @lib.Pp raise {
  let (typ, univs) = ppr_type_of_global_for_print(env, r)
  let inst = @kernel.make_abstract_instance(univs)
  let udecl = udecl.map(x => (r, x))
  let sigma = @engine.EvarMap::from_auctx(
    of_template=env.is_template_polymorphic(r),
    env,
    @printing.fill_names(user_names?=udecl, univs),
  )
  let typ = if reduce {
    let (ctx, ccl) = @pretyping.whd_decompose_prod_decls(env, sigma, typ)
    @engine.to_constr(sigma, @kernel.it_mk_prod_or_letin(ccl, ctx))
  } else {
    typ
  }
  let typ = @pretyping.rename_type(env, typ, r)
  let impargs = @interp.select_stronger_impargs(@interp.implicits_of_global(r))
  let impargs = impargs.map(@interp.binding_kind_of_status)
  let variance = match r {
    VarRef(_) | ConstRef(_) => None
    IndRef({ mind: ind, .. }) | ConstructRef({ ind: { mind: ind, .. }, .. }) => {
      let mind = env.lookup_mind(ind)
      mind.mind_variance
    }
  }
  let inst = if env.is_polymorphic(r) {
    @printing.pr_universe_instance(sigma, inst)
  } else {
    @lib.mt()
  }
  // We deliberately don't print private univs in About.
  let puniv = @printing.pr_abstract_universe_ctx(sigma, variance?, univs)
  let ptyp = @printing.pr_ltype_env(env, sigma, impargs~, typ)
  let pgr = @printing.pr_global(r)
  @lib.hov(0, pgr + inst + @lib.str(" :") + @lib.spc() + ptyp + puniv)
}

// ---------------------------------------------------------------------------
// Command [Print Implicit], somehow subsumed by [About]

///|
fn ppr_pr_impl_name(imp : @interp.ImplicitStatusInfo?) -> @lib.Pp {
  @lib.str(@interp.name_of_implicit(imp))
}

///|
fn ppr_print_impargs_by_name(
  max : Bool,
  impls : Array[@interp.ImplicitStatusInfo?],
) -> Array[@lib.Pp] {
  if impls.is_empty() {
    []
  } else {
    let n = impls.length()
    [
      @lib.hov(
        0,
        @lib.str(@clib.CString::plural(n, "Argument")) +
        @lib.spc() +
        @lib.prlist_with_sep(@lib.pr_comma, ppr_pr_impl_name, @list.List(impls)) +
        @lib.spc() +
        @lib.str(@clib.CString::conjugate_verb_to_be(n)) +
        @lib.str(" implicit") +
        (if max { @lib.strbrk(" and maximally inserted") } else { @lib.mt() }),
      ),
    ]
  }
}

///|
fn ppr_print_one_impargs_list(
  l : @list.List[@interp.ImplicitStatusInfo?],
) -> Array[@lib.Pp] {
  let imps = l.filter(@interp.is_status_implicit).to_array()
  let maximps = imps.filter(@interp.maximal_insertion_of)
  // FIXME
  let nonmaximps = imps.filter(x => !maximps.contains(x))
  let r = ppr_print_impargs_by_name(true, maximps)
  ppr_print_impargs_by_name(false, nonmaximps) + r
}

///|
fn ppr_print_impargs_list(
  prefix : @lib.Pp,
  l : @list.List[
    (@interp.ImplicitSideCondition, @list.List[@interp.ImplicitStatusInfo?]),
  ],
) -> Array[@lib.Pp] {
  let l = @interp.extract_impargs_data(l)
  let res = []
  for x in l {
    let (cond, imps) = x
    match cond {
      None =>
        for pp in ppr_print_one_impargs_list(imps) {
          res.push(ppr_add_colon(prefix) + pp)
        }
      Some((n1, n2)) => {
        let inner = if imps.any(@interp.is_status_implicit) {
          ppr_print_one_impargs_list(imps)
        } else {
          [@lib.str("No implicit arguments")]
        }
        res.push(
          @lib.v(
            2,
            @lib.prlist_with_sep(
              @lib.cut,
              x => x,
              @list.List([
                (if @lib.ismt(prefix) {
                  @lib.str("When")
                } else {
                  prefix + @lib.str(", when")
                }) +
                @lib.str(" applied to ") +
                (if n1 == n2 {
                  ppr_int_or_no(n2)
                } else if n1 == 0 {
                  @lib.str("no more than ") + @lib.int(n2)
                } else {
                  @lib.int(n1) + @lib.str(" to ") + ppr_int_or_no(n2)
                }) +
                @lib.str(@clib.CString::plural(n2, " argument")) +
                @lib.str(":"),
                @lib.v(
                  0,
                  @lib.prlist_with_sep(@lib.cut, x => x, @list.List(inner)),
                ),
              ]),
            ),
          ),
        )
      }
    }
  }
  res
}

///|
fn ppr_need_expansion(
  env : @kernel.Env,
  impl_l : @list.List[@interp.ImplicitStatusInfo?],
  r : @kernel.GlobRef,
) -> Bool raise {
  let (typ, _) = @kernel.type_of_global_in_context(env, r)
  let ctx = @kernel.decompose_prod_decls(typ).0
  let nprods = ctx.to_array().filter(d => d.is_local_assum()).length()
  !impl_l.is_empty() &&
  impl_l.length() >= nprods &&
  ({
    let lastimpl = impl_l.drop(nprods)
    lastimpl.any(@interp.is_status_implicit)
  })
}

///|
/// [Prettyp.print_impargs env ref]: the output of [Print Implicit ref].
pub fn print_impargs(env : @kernel.Env, r : @kernel.GlobRef) -> @lib.Pp raise {
  let impl_l = @interp.implicits_of_global(r)
  let has_impl = !impl_l.is_empty()
  // Need to reduce since implicits are computed with products flattened
  let rest = if has_impl {
    ppr_print_impargs_list(@lib.mt(), impl_l)
  } else {
    [@lib.str("No implicit arguments")]
  }
  let pref = ppr_print_ref(
    env,
    ppr_need_expansion(env, @interp.select_impargs_size(0, impl_l), r),
    r,
    None,
  )
  ppr_pr_infos_list([pref, ppr_blankline()] + rest)
}

// ---------------------------------------------------------------------------
// Printing reduction behavior

///|
fn ppr_print_reduction_behaviour(r : @kernel.GlobRef) -> Array[@lib.Pp] raise {
  match r {
    ConstRef(r) => {
      let p = @pretyping.ReductionBehaviour::print(r)
      if @lib.ismt(p) {
        []
      } else {
        [p]
      }
    }
    _ => []
  }
}

// ---------------------------------------------------------------------------
// Printing opacity status

///|
priv enum PprOpacity {
  FullyOpaque
  TransparentMaybeOpacified(@kernel.OracleLevel)
}

///|
fn ppr_opacity(
  env : @kernel.Env,
  r : @kernel.GlobRef,
) -> PprOpacity? raise @library.NotFound {
  match r {
    VarRef(v) => {
      let d = match env.lookup_named(v) {
        Some(d) => d
        None => raise @library.NotFound
      }
      if d is NLocalDef(_, _, _, _) {
        Some(
          TransparentMaybeOpacified(env.oracle().get_strategy(EvalVarRef(v))),
        )
      } else {
        None
      }
    }
    ConstRef(cst) => {
      let cb = env.lookup_constant(cst)
      match cb.const_body {
        Undef(_) | Primitive(_) | Symbol(_) => None
        OpaqueDef(_) => Some(FullyOpaque)
        Def(_) =>
          Some(
            TransparentMaybeOpacified(
              env.oracle().get_strategy(EvalConstRef(cst)),
            ),
          )
      }
    }
    _ => None
  }
}

///|
/// [Conv_oracle.is_transparent]
fn ppr_level_is_transparent(lev : @kernel.OracleLevel) -> Bool {
  lev is Level(0)
}

///|
fn ppr_print_opacity(
  env : @kernel.Env,
  r : @kernel.GlobRef,
) -> Array[@lib.Pp] raise {
  match ppr_opacity(env, r) {
    None => []
    Some(s) => {
      let ps = match s {
        FullyOpaque => @lib.str("opaque")
        TransparentMaybeOpacified(Opaque) =>
          @lib.str("opaque but may be made transparent")
        TransparentMaybeOpacified(lev) if ppr_level_is_transparent(lev) =>
          @lib.str("transparent")
        TransparentMaybeOpacified(Level(n)) =>
          @lib.str("transparent (level ") + @lib.int(n) + @lib.str(")")
        TransparentMaybeOpacified(Expand) => @lib.str("transparent (expand)")
      }
      [@printing.pr_global(r) + @lib.str(" is ") + ps]
    }
  }
}

// ---------------------------------------------------------------------------
// Printing coercion status

///|
fn ppr_print_if_is_coercion(r : @kernel.GlobRef) -> Array[@lib.Pp] raise {
  if @pretyping.coercion_exists(r) {
    let i = match @pretyping.coercion_info(r) {
      Some(i) => i
      None => raise @library.NotFound
    }
    let s = if i.coe_reversible { " reversible" } else { "" }
    [
      @printing.pr_global(r) +
      @lib.str(" is a") +
      @lib.str(s) +
      @lib.str(" coercion"),
    ]
  } else {
    []
  }
}

// ---------------------------------------------------------------------------
// Printing polymorphic status

///|
/// [UVars.Instance.pr printer inst] (without variance).
fn ppr_instance_pr(
  printer : @engine.SortPrinter,
  inst : @kernel.Instance,
) -> @lib.Pp {
  let q = inst.quals
  let u = inst.univs
  let pq = if q.is_empty() {
    @lib.mt()
  } else {
    @lib.prvect_with_sep(
      @lib.spc,
      x => @engine.pr_quality(printer.prq, x),
      q[:],
    ) +
    @lib.strbrk(" ; ")
  }
  pq + @lib.prvecti_with_sep(@lib.spc, (_, l) => (printer.pru)(l), u[:])
}

///|
/// XXX TODO print based on the actual binders not from the monomorphic data
fn ppr_template_poly_variables(
  env : @kernel.Env,
  ind : @kernel.Inductive,
) -> @kernel.TemplateUniverses {
  let (mib, _) = @kernel.lookup_mind_specif(env, ind)
  match mib.mind_template {
    None => abort("Prettyp.template_poly_variables: assertion failed")
    Some(templ) => templ
  }
}

///|
fn ppr_get_template_poly_variables(
  env : @kernel.Env,
  r : @kernel.GlobRef,
) -> @kernel.TemplateUniverses {
  match r {
    IndRef(ind) | ConstructRef({ ind, .. }) =>
      ppr_template_poly_variables(env, ind)
    VarRef(_) | ConstRef(_) =>
      abort("Prettyp.get_template_poly_variables: assertion failed")
  }
}

///|
fn ppr_pr_template_variables(env : @kernel.Env, r : @kernel.GlobRef) -> @lib.Pp {
  let templ = ppr_get_template_poly_variables(env, r)
  @lib.str("default instance:") +
  @lib.spc() +
  @lib.str("{") +
  ppr_instance_pr(
    @engine.sort_printer_of_binders(@engine.empty_binders),
    templ.template_defaults,
  ) +
  @lib.str("}")
}

///|
fn ppr_print_polymorphism(
  env : @kernel.Env,
  r : @kernel.GlobRef,
) -> @lib.Pp raise {
  let poly = env.is_polymorphic(r)
  let template_poly = env.is_template_polymorphic(r)
  let st = if poly {
    @lib.str("universe polymorphic")
  } else if template_poly {
    @lib.str("template universe polymorphic") +
    (if @pretyping.print_universes.val {
      @lib.spc() + @lib.surround(ppr_pr_template_variables(env, r))
    } else {
      @lib.mt()
    })
  } else {
    @lib.str("not universe polymorphic")
  }
  @lib.hov(2, @printing.pr_global(r) + @lib.str(" is ") + st)
}

///|
fn ppr_print_squash(
  env : @kernel.Env,
  r : @kernel.GlobRef,
  udecl : @engine.UnivNameList?,
) -> Array[@lib.Pp] raise {
  match r {
    IndRef(ind) => {
      let (_, mip) = @kernel.lookup_mind_specif(env, ind)
      match mip.mind_squashed {
        None => []
        Some(squash) => {
          let univs = env.universes_of_global(r)
          let udecl = udecl.map(x => (r, x))
          let sigma = @engine.EvarMap::from_auctx(
            env,
            @printing.fill_names(user_names?=udecl, univs),
          )
          let inst = if univs.size().0 == 0 {
            @lib.mt()
          } else {
            @printing.pr_universe_instance(
              sigma,
              @kernel.make_abstract_instance(univs),
            )
          }
          let inds = mip.mind_sort
          let target = match inds {
            SProp => @lib.str("SProp")
            Prop => @lib.str("SProp or Prop")
            Set => @lib.str("SProp, Prop or Set")
            Type(_) => @lib.str("not in a variable sort quality")
            GSort(q, _) =>
              @lib.str("in sort quality ") + @engine.pr_evd_qglobal(sigma, q)
            VSort(q, _) =>
              @lib.str("in sort quality ") + @engine.pr_evd_qvar(sigma, q)
          }
          let unless = match squash {
            AlwaysSquashed => @lib.str(".")
            SometimesSquashed(qs) => {
              let qpr = (q : @kernel.Quality) => {
                @engine.pr_quality(sigma.quality_printer(), q)
              }
              let target = match inds {
                SProp | Prop | Set => target
                Type(_) => @lib.str("instantiated to constant qualities")
                VSort(_, _) | GSort(_, _) => {
                  let q = inds.quality()
                  let ppq = qpr(q)
                  @lib.str("equal to the instantiation of ") +
                  ppq +
                  @lib.pr_comma() +
                  @lib.str("or to qualities smaller") +
                  @lib.spc() +
                  @lib.str("(SProp <= Prop <= Type, and all variables <= Type)") +
                  @lib.spc() +
                  @lib.str("than the instantiation of ") +
                  ppq
                }
              }
              let qs = qs.to_array()
              let (quality_s, is_s) = if qs.length() == 1 {
                ("quality", "is")
              } else {
                ("qualities", "are")
              }
              // this reads kinda weird when qs is singleton of a constant
              // quality, we get eg "quality Prop is equal to the
              // instantiation of q"
              @lib.pr_comma() +
              @lib.hov(
                0,
                @lib.str("unless instantiated such that the ") +
                @lib.str(quality_s) +
                @lib.str(" ") +
                @lib.pr_enum(qpr, @list.List(qs)) +
                @lib.spc() +
                @lib.str(is_s) +
                @lib.str(" ") +
                target +
                @lib.str("."),
              )
            }
          }
          [
            @lib.hv(
              2,
              @lib.hov(1, @printing.pr_global(r) + inst) +
              @lib.str(
                " may only be eliminated to produce values whose type is ",
              ) +
              target +
              unless,
            ),
          ]
        }
      }
    }
    _ => []
  }
}

///|
fn ppr_print_prop_but_default_dep_elim(
  r : @kernel.GlobRef,
) -> Array[@lib.Pp] raise {
  match r {
    IndRef(ind) =>
      if @tactics.is_prop_but_default_dependent_elim(ind) {
        [
          @printing.pr_global(r) +
          @lib.str(
            " is in Prop but its eliminators are declared dependent by default",
          ),
        ]
      } else {
        []
      }
    _ => []
  }
}

// ---------------------------------------------------------------------------
// Print projection status

///|
fn ppr_print_projection(
  env : @kernel.Env,
  r : @kernel.GlobRef,
) -> Array[@lib.Pp] raise {
  match r {
    ConstRef(cst) =>
      match @pretyping.PrimitiveProjections::find_opt(cst) {
        Some(p) => {
          let pind = @printing.pr_global(IndRef(p.ind))
          [
            @printing.pr_global(r) +
            @lib.str(" is a primitive projection of ") +
            pind,
          ]
        }
        None =>
          match @pretyping.Structure::find_from_projection(env, cst) {
            // [Not_found] (of [pr_global] too) is caught, as upstream
            Some(s) =>
              try {
                let ind = s.name
                let pind = @printing.pr_global(IndRef(ind))
                [
                  @printing.pr_global(r) +
                  @lib.str(" is a projection of ") +
                  pind,
                ]
              } catch {
                @library.NotFound => []
              }
            None => []
          }
      }
    _ => []
  }
}

// ---------------------------------------------------------------------------
// Printing type-in-type status

///|
fn ppr_print_type_in_type(
  env : @kernel.Env,
  r : @kernel.GlobRef,
) -> Array[@lib.Pp] raise {
  let unsafe_ = env.is_type_in_type(r)
  if unsafe_ {
    [
      @printing.pr_global(r) +
      @lib.str(" relies on an unsafe universe hierarchy"),
    ]
  } else {
    []
  }
}

// ---------------------------------------------------------------------------
// Printing primitive projection status

///|
fn ppr_print_primitive_record(
  recflag : @kernel.RecursivityKind,
  mipv : Array[@kernel.OneInductiveBody],
) -> Array[@lib.Pp] {
  let res = []
  for mip in mipv {
    match mip.mind_record {
      PrimRecord(has_eta~, ..) => {
        let eta = match recflag {
          CoFinite | Finite => @lib.str(" without eta conversion")
          BiFinite =>
            match has_eta {
              NoEta => @lib.str(" without eta conversion")
              MaybeEta =>
                @lib.str(" with eta conversion depending on sort instantiation")
              AlwaysEta => @lib.str(" with eta conversion")
            }
        }
        res.push(
          @lib.str(mip.mind_typename) +
          @lib.str(" has primitive projections") +
          eta +
          @lib.str("."),
        )
      }
      FakeRecord | NotRecord => ()
    }
  }
  res
}

///|
fn ppr_print_primitive(
  env : @kernel.Env,
  r : @kernel.GlobRef,
) -> Array[@lib.Pp] {
  match r {
    IndRef(ind) => {
      let mib = env.lookup_mind(ind.mind)
      ppr_print_primitive_record(mib.mind_finite, mib.mind_packets)
    }
    _ => []
  }
}

// ---------------------------------------------------------------------------
// Printing arguments status (scopes, implicit, names)

///|
fn ppr_needs_extra_scopes(
  env : @kernel.Env,
  r : @kernel.GlobRef,
  scopes : @list.List[@list.List[@interp.ScopeDelimiter]],
) -> Bool raise {
  let (ty, _ctx) = @kernel.type_of_global_in_context(env, r)
  let mut env = env
  let mut t = ty
  let mut scopes = scopes
  while true {
    match scopes {
      Empty => return false
      More(_, tail=rest) => {
        scopes = rest
        match env.whd_all(t) {
          Prod(na, dom, codom) => {
            env = env.push_rel(LocalAssum(na, dom))
            t = codom
          }
          _ => return true
        }
      }
    }
  }
  false
}

///|
fn ppr_implicit_kind_of_status(
  imp : @interp.ImplicitStatusInfo?,
) -> (@kernel.Name, @pretyping.BindingKind) {
  match imp {
    None => (Anonymous, Explicit)
    Some(imp) =>
      (imp.impl_pos.0, if imp.impl_max { MaxImplicit } else { NonMaxImplicit })
  }
}

///|
fn ppr_extra_implicit_kind_of_status(
  imp : @interp.ImplicitStatusInfo?,
) -> (@kernel.Name, @pretyping.BindingKind) {
  let (_, imp) = ppr_implicit_kind_of_status(imp)
  (Anonymous, imp)
}

///|
fn ppr_dummy() -> VernacOneArgumentStatus {
  {
    implicit_status: Explicit,
    name: Anonymous,
    recarg_like: false,
    notation_scope: @list.List([]),
  }
}

///|
fn ppr_is_dummy(a : VernacArgumentStatus) -> Bool {
  match a {
    RealArg({ implicit_status, name, recarg_like, notation_scope, }) =>
      name == Anonymous &&
      !recarg_like &&
      notation_scope.is_empty() &&
      implicit_status == Explicit
    _ => false
  }
}

///|
fn[A] ppr_tl(l : @list.List[A]) -> @list.List[A] {
  match l {
    Empty => @list.List([])
    More(_, tail~) => tail
  }
}

///|
fn ppr_main_implicits(
  i : Int32,
  renames : @list.List[@kernel.Name],
  recargs : @list.List[Int32],
  scopes : @list.List[@list.List[@interp.ScopeDelimiter]],
  impls : @list.List[@interp.ImplicitStatusInfo?],
) -> @list.List[VernacOneArgumentStatus] {
  if renames.is_empty() &&
    recargs.is_empty() &&
    scopes.is_empty() &&
    impls.is_empty() {
    @list.List([])
  } else {
    let (recarg_like, recargs) = match recargs {
      More(j, tail=recargs) if i == j => (true, recargs)
      _ => (false, recargs)
    }
    let (name, implicit_status) = match (renames, impls) {
      (_, More(Some(_) as i, ..)) => ppr_implicit_kind_of_status(i)
      (More(name, ..), _) => (name, @pretyping.BindingKind::Explicit)
      (Empty, More(None, ..) | Empty) => (Anonymous, Explicit)
    }
    let notation_scope = match scopes {
      More(scope, ..) => scope.map(s => @lib.CAst::make(s))
      Empty => @list.List([])
    }
    let status : VernacOneArgumentStatus = {
      implicit_status,
      name,
      recarg_like,
      notation_scope,
    }
    // recargs is special -> tl handled above
    let rest = ppr_main_implicits(
      i + 1,
      ppr_tl(renames),
      recargs,
      ppr_tl(scopes),
      ppr_tl(impls),
    )
    rest.prepend(status)
  }
}

///|
fn ppr_insert_fake_args(
  volatile_ : Int32?,
  bidi : Int32?,
  impls : @list.List[VernacOneArgumentStatus],
) -> @list.List[VernacArgumentStatus] {
  match (volatile_, bidi) {
    (Some(0), _) => ppr_insert_fake_args(None, bidi, impls).prepend(VolatileArg)
    (_, Some(0)) =>
      ppr_insert_fake_args(volatile_, None, impls).prepend(BidiArg)
    (None, None) => impls.map(a => RealArg(a))
    (_, _) => {
      let (hd, tl) = match impls {
        More(impl_, tail=impls) => (impl_, impls)
        Empty => (ppr_dummy(), @list.List([]))
      }
      let f = (x : Int32?) => x.map(n => n - 1)
      ppr_insert_fake_args(f(volatile_), f(bidi), tl).prepend(RealArg(hd))
    }
  }
}

///|
fn ppr_print_arguments(
  env : @kernel.Env,
  r : @kernel.GlobRef,
) -> Array[@lib.Pp] raise {
  let qid = @library.Nametab::shortest_qualid_of_global(
    @sorted_set.SortedSet::empty(),
    r,
  )
  let (flags, recargs, nargs_for_red) : (
    @list.List[ArgumentsModifier],
    @list.List[Int32],
    Int32?,
  ) = match r {
    ConstRef(r) =>
      match @pretyping.ReductionBehaviour::get(r) {
        None => (@list.List([]), @list.List([]), None)
        Some(NeverUnfold) =>
          (@list.List([SimplNeverUnfold]), @list.List([]), None)
        Some(UnfoldWhen({ nargs, recargs, })) =>
          (@list.List([]), recargs, nargs)
        Some(UnfoldWhenNoMatch({ nargs, recargs, })) =>
          (@list.List([SimplDontExposeCase]), recargs, nargs)
      }
    _ => (@list.List([]), @list.List([]), None)
  }
  let (names, not_renamed) = match @pretyping.arguments_names(env, r) {
    Some(names) => (names, false)
    None => {
      let (ty, _) = @kernel.type_of_global_in_context(env, r)
      (
        @interp.compute_implicits_names(env, @engine.EvarMap::from_env(env), ty).map(x => {
            x.0
          },
        ),
        true,
      )
    }
  }
  let scopes = @interp.find_arguments_scope(env, r)
  let flags = if ppr_needs_extra_scopes(env, r, scopes) {
    flags.prepend(ExtraScopes)
  } else {
    flags
  }
  let impls = @interp.extract_impargs_data(@interp.implicits_of_global(r))
  let (impls, moreimpls) = match impls {
    More((_, impls), tail=rest) => (impls, rest)
    Empty => abort("Prettyp.print_arguments: assertion failed")
  }
  let impls = ppr_main_implicits(0, names, recargs, scopes, impls)
  let moreimpls = moreimpls.map(x => x.1.map(ppr_extra_implicit_kind_of_status))
  let bidi = @pretyping.get_bidirectionality_hint(env, r)
  let impls = ppr_insert_fake_args(nargs_for_red, bidi, impls)
  if impls.all(ppr_is_dummy) && moreimpls.is_empty() && flags.is_empty() {
    []
  } else {
    let extra = if not_renamed {
      @lib.mt()
    } else {
      @lib.fnl() +
      @lib.str("  (where some original arguments have been renamed)")
    }
    [
      pr_vernac_expr(
        VernacSynPure(
          VernacArguments(@lib.CAst::make(AN(qid)), impls, moreimpls, flags),
        ),
      ) +
      extra,
    ]
  }
}

// ---------------------------------------------------------------------------
// Printing dependencies in section variables

///|
fn ppr_print_section_deps(
  env : @kernel.Env,
  r : @kernel.GlobRef,
) -> Array[@lib.Pp] raise {
  let hyps = match r {
    VarRef(_) => None
    ConstRef(c) => {
      let bd = env.lookup_constant(c)
      Some(bd.const_hyps)
    }
    IndRef({ mind, .. }) | ConstructRef({ ind: { mind, .. }, .. }) => {
      let mb = env.lookup_mind(mind)
      Some(mb.mind_hyps)
    }
  }
  let hyps = hyps.map(h => h.filter(d => d is NLocalAssum(_, _, _)))
  match hyps {
    None => []
    Some(hyps) if hyps.is_empty() => []
    Some(hyps) => {
      let pgr = @printing.pr_global(r)
      [
        @lib.hov(
          0,
          pgr +
          @lib.str(
            @clib.CString::plural(hyps.length(), " uses section variable"),
          ) +
          @lib.spc() +
          @lib.hv(
            1,
            @lib.prlist_with_sep(
              @lib.spc,
              (d : @kernel.NamedDecl) => @lib.str(d.id()),
              hyps.rev(),
            ),
          ) +
          @lib.str("."),
        ),
      ]
    }
  }
}

// ---------------------------------------------------------------------------
// Printing bidirectionality status

///|
fn ppr_print_bidi_hints(
  env : @kernel.Env,
  gr : @kernel.GlobRef,
) -> Array[@lib.Pp] {
  match @pretyping.get_bidirectionality_hint(env, gr) {
    None => []
    Some(nargs) =>
      [
        @lib.str("Using typing information from context after typing the ") +
        @lib.int(nargs) +
        @lib.str(" first arguments"),
      ]
  }
}

// ---------------------------------------------------------------------------
// Printing basic information about references (common to Print and About)

///|
fn ppr_print_name_infos(
  env : @kernel.Env,
  r : @kernel.GlobRef,
) -> Array[@lib.Pp] raise {
  let type_info_for_implicit = if ppr_need_expansion(
      env,
      @interp.select_impargs_size(0, @interp.implicits_of_global(r)),
      r,
    ) {
    // Need to reduce since implicits are computed with products flattened
    [
      @lib.str("Expanded type for implicit arguments"),
      ppr_print_ref(env, true, r, None),
      ppr_blankline(),
    ]
  } else {
    []
  }
  // right to left, as OCaml evaluates [l1 @ l2 @ ...]
  let p8 = ppr_print_if_is_coercion(r)
  let p7 = ppr_print_section_deps(env, r)
  let p6 = ppr_print_arguments(env, r)
  let p4 = ppr_print_primitive(env, r)
  let p3 = ppr_print_projection(env, r)
  let p2 = ppr_print_prop_but_default_dep_elim(r)
  let p1 = ppr_print_type_in_type(env, r)
  ppr_concat([p1, p2, p3, p4, type_info_for_implicit, p6, p7, p8])
}

// ---------------------------------------------------------------------------
// Printing declarations and judgments (Gallina layer)

///|
fn ppr_print_typed_value_in_env(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  trm_typ : (@kernel.Constr, @kernel.Constr),
) -> @lib.Pp raise {
  let (trm, typ) = trm_typ
  let ptyp = @printing.pr_letype_env(env, sigma, typ)
  @printing.pr_leconstr_env(inctx=true, env, sigma, trm) +
  @lib.fnl() +
  @lib.str("     : ") +
  ptyp
}

// To be improved; the type should be used to provide the types in the
// abstractions. This should be done recursively inside pr_lconstr, so that
// the pretty-print of a proposition (P:(nat->nat)->Prop)(P [u]u) synthesizes
// the type nat of the abstraction on u

///|
fn ppr_print_named_def(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  impargs~ : @list.List[@pretyping.BindingKind],
  name : String,
  body : @kernel.Constr,
  typ : @kernel.Constr,
) -> @lib.Pp raise {
  let pbody = @printing.pr_lconstr_env(inctx=true, env, sigma, body)
  let ptyp = @printing.pr_ltype_env(env, sigma, impargs~, typ)
  let pbody = if body is Cast(_, _, _) { @lib.surround(pbody) } else { pbody }
  @lib.str("*** [") +
  @lib.str(name) +
  @lib.str(" ") +
  @lib.hov(
    0,
    @lib.str(":=") +
    @lib.brk(1, 2) +
    pbody +
    @lib.spc() +
    @lib.str(":") +
    @lib.brk(1, 2) +
    ptyp,
  ) +
  @lib.str("]")
}

///|
fn ppr_print_named_assum(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  impargs~ : @list.List[@pretyping.BindingKind],
  name : String,
  typ : @kernel.Constr,
) -> @lib.Pp raise {
  @lib.str("*** [") +
  @lib.str(name) +
  @lib.str(" : ") +
  @printing.pr_ltype_env(env, sigma, impargs~, typ) +
  @lib.str("]")
}

///|
fn ppr_print_named_decl(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  with_implicit : Bool,
  id : String,
) -> @lib.Pp raise {
  let impargs = if with_implicit {
    @interp.select_stronger_impargs(@interp.implicits_of_global(VarRef(id)))
  } else {
    @list.List([])
  }
  let impargs = impargs.map(@interp.binding_kind_of_status)
  match env.lookup_named(id) {
    None => raise @library.NotFound
    Some(NLocalAssum(id, _, typ)) =>
      ppr_print_named_assum(env, sigma, impargs~, id, typ)
    Some(NLocalDef(id, _, body, typ)) =>
      ppr_print_named_def(env, sigma, impargs~, id, body, typ)
  }
}

///|
/// [Prettyp.assumptions_for_print lna]
pub fn assumptions_for_print(
  lna : @list.List[@kernel.Name],
) -> @list.List[@kernel.Name] {
  lna
  .rev()
  .fold(init=@engine.empty_names_context, (env, na) => @engine.add_name(na, env))
}

// ---------------------------------------------------------------------------

///|
fn ppr_print_inductive_args(
  env : @kernel.Env,
  mind : @kernel.KerName,
  mib : @kernel.MutualInductiveBody,
) -> Array[@lib.Pp] raise {
  // We don't use the PrimRecord field as it misses the projections
  // corresponding to local definition
  let mips : Array[(Array[String], Array[@kernel.KerName])] = []
  let mut not_found = false
  for i, mip in mib.mind_packets {
    match @pretyping.Structure::find_projections(env, { mind, idx: i, }) {
      Some(projs) => {
        let projs = projs.filter_map(x => x).to_array()
        mips.push((mip.mind_consnames, projs))
      }
      None => {
        // Not_found (find_projections)
        not_found = true
        break
      }
    }
  }
  let mips = if not_found {
    mib.mind_packets.map(mip => (mip.mind_consnames, []))
  } else {
    mips
  }
  let res = []
  for i, m in mips {
    let (constructs, projs) = m
    let pprojs = []
    for cst in projs {
      pprojs.append(ppr_print_arguments(env, ConstRef(cst)))
    }
    let pcons = []
    for j, _ in constructs {
      pcons.append(
        ppr_print_arguments(
          env,
          ConstructRef({ ind: { mind, idx: i, }, idx: j + 1, }),
        ),
      )
    }
    let pind = ppr_print_arguments(env, IndRef({ mind, idx: i, }))
    res.append(pind)
    res.append(pcons)
    res.append(pprojs)
  }
  res
}

///|
fn ppr_print_inductive(
  env : @kernel.Env,
  mind : @kernel.KerName,
  udecl : @engine.UnivNameList?,
) -> @lib.Pp raise {
  let mib = env.lookup_mind(mind)
  pr_mutual_inductive_body(env, mind, mib, udecl)
}

///|
fn ppr_print_inductive_with_infos(
  env : @kernel.Env,
  mind : @kernel.KerName,
  udecl : @engine.UnivNameList?,
) -> @lib.Pp raise {
  let mib = env.lookup_mind(mind)
  let mipv = mib.mind_packets
  let args = ppr_print_inductive_args(env, mind, mib)
  let infos = ppr_print_primitive_record(mib.mind_finite, mipv) + args
  let skip = ppr_with_line_skip(infos)
  pr_mutual_inductive_body(env, mind, mib, udecl) + skip
}

///|
fn ppr_print_section_variable_with_infos(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  id : String,
) -> @lib.Pp raise {
  let infos = ppr_with_line_skip(ppr_print_name_infos(env, VarRef(id)))
  ppr_print_named_decl(env, sigma, true, id) + infos
}

///|
fn ppr_print_instance(
  sigma : @engine.EvarMap,
  cb : @kernel.ConstantBody,
) -> @lib.Pp {
  if @kernel.constant_is_polymorphic(cb) {
    let univs = @kernel.constant_polymorphic_context(cb)
    let inst = @kernel.make_abstract_instance(univs)
    @printing.pr_universe_instance(sigma, inst)
  } else {
    @lib.mt()
  }
}

///|
fn ppr_print_constant(
  env : @kernel.Env,
  with_values~ : @library.IndirectAccessor?,
  with_implicit : Bool,
  cst : @kernel.KerName,
  udecl : @engine.UnivNameList?,
) -> @lib.Pp raise {
  let cb = env.lookup_constant(cst)
  let typ = cb.const_type
  let univs = cb.const_universes
  let udecl = udecl.map(x => (@kernel.GlobRef::ConstRef(cst), x))
  let sigma = @engine.EvarMap::from_auctx(
    env,
    @printing.fill_names(
      user_names?=udecl,
      @kernel.constant_polymorphic_context(cb),
    ),
  )
  let impargs = if with_implicit {
    @interp.select_stronger_impargs(@interp.implicits_of_global(ConstRef(cst)))
  } else {
    @list.List([])
  }
  let impargs = impargs.map(@interp.binding_kind_of_status)
  let pptyp = @printing.pr_ltype_env(env, sigma, impargs~, typ)
  let typonly = @lib.str(" :") + @lib.spc() + pptyp
  let sep_body_typ = @lib.fnl() + @lib.str("     : ")
  let withbody = (c : @kernel.Constr) => {
    @lib.str(" =") +
    @lib.spc() +
    @printing.pr_lconstr_env(inctx=true, env, sigma, c) +
    sep_body_typ +
    pptyp
  }
  let (is_axiom, ppdata, priv_) : (Bool, @lib.Pp, @kernel.ContextSet?) = match
    cb.const_body {
    Undef(_) => {
      let prims : Array[@kernel.PrimType] = [
        PT_int63,
        PT_float64,
        PT_string,
        PT_array,
      ]
      let is_prim = (p : @kernel.PrimType) => {
        let test_ = match p {
          PT_int63 => env.is_int63_type(cst)
          PT_float64 => env.is_float64_type(cst)
          PT_string => env.is_string_type(cst)
          PT_array => env.is_array_type(cst)
        }
        if test_ {
          Some(p.to_string())
        } else {
          None
        }
      }
      let mut prim = None
      for p in prims {
        match is_prim(p) {
          Some(s) => {
            prim = Some(s)
            break
          }
          None => ()
        }
      }
      let pp = match prim {
        None => typonly
        Some(prim) =>
          @lib.str(" =") +
          @lib.spc() +
          @lib.str("#") +
          @lib.str(prim) +
          sep_body_typ +
          pptyp
      }
      (true, pp, None)
    }
    Symbol(_) => (true, typonly, None)
    Def(c) => {
      let pp = if with_values is Some(_) { withbody(c) } else { typonly }
      (false, pp, None)
    }
    OpaqueDef(o) =>
      match with_values {
        None => (false, typonly, None)
        Some(access) => {
          let (c, priv_) = @library.Global::force_proof(access, o)
          let priv_ = match priv_ {
            PrivateMonomorphic(_) => None
            PrivatePolymorphic(p) => Some(p)
          }
          (false, withbody(c), priv_)
        }
      }
    Primitive(prim) => {
      let pp = @lib.str(" =") +
        @lib.spc() +
        @lib.str("#") +
        @lib.str(prim.to_string()) +
        sep_body_typ +
        pptyp
      // do we want to print with is_axiom = false?
      (true, pp, None)
    }
  }
  let ppmain = ppr_print_basename(cst) + ppr_print_instance(sigma, cb) + ppdata
  let ppmain = if is_axiom {
    @lib.str("*** [ ") + ppmain + @lib.str(" ]")
  } else {
    ppmain
  }
  @lib.hov(0, ppmain + @printing.pr_universes(sigma, private_?=priv_, univs))
}

///|
fn ppr_print_constant_with_infos(
  env : @kernel.Env,
  access : @library.IndirectAccessor,
  cst : @kernel.KerName,
  udecl : @engine.UnivNameList?,
) -> @lib.Pp raise {
  let infos = ppr_with_line_skip(ppr_print_name_infos(env, ConstRef(cst)))
  ppr_print_constant(env, with_values=Some(access), true, cst, udecl) + infos
}

///|
fn ppr_print_global_reference(
  access : @library.IndirectAccessor,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  gref : @kernel.GlobRef,
  udecl : @engine.UnivNameList?,
) -> @lib.Pp raise {
  match gref {
    ConstRef(cst) =>
      match @pretyping.PrimitiveProjections::find_opt(cst) {
        Some(p) => ppr_print_inductive_with_infos(env, p.ind.mind, udecl)
        None => ppr_print_constant_with_infos(env, access, cst, udecl)
      }
    IndRef({ mind, .. }) => ppr_print_inductive_with_infos(env, mind, udecl)
    ConstructRef({ ind: { mind, .. }, .. }) =>
      ppr_print_inductive_with_infos(env, mind, udecl)
    VarRef(id) => ppr_print_section_variable_with_infos(env, sigma, id)
  }
}

///|
fn ppr_glob_constr_of_abbreviation(
  kn : @kernel.KerName,
) -> (@list.List[String], @lib.DAst[@pretyping.GlobConstrR]) raise {
  let (vars, a) = @interp.Abbreviation::find_interp(kn)
  (vars.map(x => x.0), @interp.glob_constr_of_notation_constr(a))
}

///|
fn ppr_print_abbreviation_body(
  env : @kernel.Env,
  kn : @kernel.KerName,
  vars_c : (@list.List[String], @lib.DAst[@pretyping.GlobConstrR]),
) -> @lib.Pp raise {
  let (vars, c) = vars_c
  let qid = @library.Nametab::shortest_qualid_of_abbreviation(
    @sorted_set.SortedSet::empty(),
    kn,
  )
  let pc = VernacstateSystem::protect(
    _ => {
      // if we disable parsing the abbrev is removed from the nametab, which
      // means some other global may be accessible and printed using its
      // name
      @interp.Abbreviation::toggle(on=false, use_=OnlyPrinting, kn)
      @printing.pr_glob_constr_env(env, @engine.EvarMap::from_env(env), c)
    },
    (),
  )
  @lib.hov(
    2,
    @lib.hov(
      4,
      @lib.str("Abbreviation ") +
      @library.pr_qualid(qid) +
      @lib.prlist(id => @lib.spc() + @lib.str(id), vars) +
      @lib.spc() +
      @lib.str(":="),
    ) +
    @lib.spc() +
    pc,
  )
}

///|
/// [Prettyp.print_abbreviation access env sigma kn]
pub fn print_abbreviation(
  access : @library.IndirectAccessor,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  kn : @kernel.KerName,
) -> @lib.Pp raise {
  let (vars, c) = ppr_glob_constr_of_abbreviation(kn)
  let pp = match c.get() {
    // TODO: don't drop universes?
    GRef(gref, _udecl) =>
      [ppr_print_global_reference(access, env, sigma, gref, None)]
    _ => []
  }
  ppr_print_abbreviation_body(env, kn, (vars, c)) + ppr_with_line_skip(pp)
}

// Unused outside?

///|
fn ppr_pr_prefix_name(prefix : @library.ObjectPrefix) -> @lib.Pp {
  @lib.str(@library.basename(prefix.obj_path))
}

///|
/// [Prettyp.print_library_node]
pub fn[S] print_library_node(node : @library.Node[S]) -> @lib.Pp {
  match node {
    OpenedSection(prefix, _) =>
      @lib.str(" >>>>>>> Section ") + ppr_pr_prefix_name(prefix)
    OpenedModule(_, _, prefix, _) =>
      @lib.str(" >>>>>>> Module ") + ppr_pr_prefix_name(prefix)
    CompilingLibrary({ obj_path, .. }) =>
      @lib.str(" >>>>>>> Library ") + @library.pr_path(obj_path)
  }
}

// ---------------------------------------------------------------------------
// Printing part of command [Check]

///|
/// [Prettyp.print_judgment env sigma j]
pub fn print_judgment(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  j : @kernel.Judgment,
) -> @lib.Pp raise {
  ppr_print_typed_value_in_env(env, sigma, (j.uj_val, j.uj_type))
}

///|
/// [Prettyp.print_safe_judgment j]
pub fn print_safe_judgment(j : @kernel.SafeJudgment) -> @lib.Pp raise {
  let env = @kernel.env_of_safe_env(j.jdg_env)
  let sigma = @engine.EvarMap::from_env(env)
  let trm = j.jdg_val
  let typ = j.jdg_type
  ppr_print_typed_value_in_env(env, sigma, (trm, typ))
}

// ---------------------------------------------------------------------------
// Command [Print All]

// TODO: this kind of feature should not rely on the Libobject stack. There
// is no reason that an object in the stack corresponds to a user-facing
// declaration. It may have been so at the time this was written, but this
// needs to be done in a more principled way.

///|
/// [Prettyp.print_library_leaf env sigma ~with_values mp lobj]
pub fn print_library_leaf(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  with_values~ : @library.IndirectAccessor?,
  mp : @kernel.ModPath,
  lobj : @library.LibObject,
) -> @lib.Pp? raise {
  match lobj {
    AtomicObject(o) =>
      match o.prj(DeclareInternal::obj_variable()) {
        Some(id) =>
          // Outside sections, VARIABLES still exist but only with universes
          // constraints
          Some(ppr_print_named_decl(env, sigma, false, id)) catch {
            e if @lib.Loc::strip(e) is @library.NotFound => None
            e => raise e
          }
        None =>
          match o.prj(DeclareInternal::constant_tag()) {
            Some((id, _)) => {
              let kn = @kernel.KerName::make(mp, id)
              Some(ppr_print_constant(env, with_values~, false, kn, None))
            }
            None =>
              match o.prj(DeclareIndInternal::obj_inductive()) {
                Some((id, _)) => {
                  let kn = @kernel.KerName::make(mp, id)
                  Some(ppr_print_inductive(env, kn, None))
                }
                None => None
              }
          }
      }
    ModuleObject(id, _) =>
      Some(print_module(with_body=with_values is Some(_), MPdot(mp, id)))
    ModuleTypeObject(id, _) => Some(print_modtype(MPdot(mp, id)))
    IncludeObject(_)
    | KeepObject(_, _)
    | EscapeObject(_, _)
    | ExportObject(_) => None
  }
}

///|
fn ppr_decr(n : Int32?) -> Int32? {
  n.map(n => n + -1)
}

///|
fn ppr_is_done(n : Int32?) -> Bool {
  n == Some(0)
}

///|
fn ppr_print_leaves(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  with_values~ : @library.IndirectAccessor?,
  mp : @kernel.ModPath,
  n : Int32?,
  acc : @list.List[@lib.Pp],
  leaves : @list.List[@library.LibObject],
) -> (Int32?, @list.List[@lib.Pp]) raise {
  let mut n = n
  let mut acc = acc
  for o in leaves {
    if ppr_is_done(n) {
      break
    }
    match print_library_leaf(env, sigma, with_values~, mp, o) {
      Some(pp) => {
        n = ppr_decr(n)
        acc = acc.prepend(pp)
      }
      None => ()
    }
  }
  (n, acc)
}

///|
/// [Prettyp.print_context env sigma ~with_values n ctx]
pub fn[S] print_context(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  with_values~ : @library.IndirectAccessor?,
  n : Int32?,
  ctx : @library.LibrarySegment[S],
) -> @lib.Pp raise {
  let mut n = n
  let mut acc : @list.List[@lib.Pp] = @list.List([])
  let mut ctx = ctx
  while true {
    if ppr_is_done(n) {
      break
    }
    match ctx {
      Empty => break
      More((node, leaves), tail=Empty) => {
        let mp = @library.Lib::node_prefix(node).obj_mp
        let (_, acc1) = ppr_print_leaves(
          env,
          sigma,
          with_values~,
          mp,
          n,
          acc,
          leaves,
        )
        acc = acc1
        break
      }
      More((node, leaves), tail=rest) => {
        let mp = @library.Lib::node_prefix(node).obj_mp
        let (n1, acc1) = ppr_print_leaves(
          env,
          sigma,
          with_values~,
          mp,
          n,
          acc,
          leaves,
        )
        let ppnode = match node {
          CompilingLibrary(_) => @lib.mt()
          OpenedModule(istype, _, { obj_path, .. }, _) =>
            (if istype { @lib.str("Module Type") } else { @lib.str("Module") }) +
            @lib.spc() +
            @library.pr_path(obj_path)
          OpenedSection({ obj_path, .. }, _) =>
            @lib.str("Section") + @lib.spc() + @library.pr_path(obj_path)
        }
        acc = acc1.prepend(@lib.hov(2, ppnode))
        n = ppr_decr(n1)
        if ppr_is_done(n) {
          break
        }
        ctx = rest
      }
    }
  }
  @lib.v(0, @lib.pr_sequence(x => x, acc))
}

///|
/// [Prettyp.print_full_context access env sigma]
pub fn print_full_context(
  access : @library.IndirectAccessor,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> @lib.Pp raise {
  print_context(
    env,
    sigma,
    with_values=Some(access),
    None,
    @library.Lib::contents(),
  )
}

///|
/// [Prettyp.print_full_context_typ env sigma]: command [Print All].
pub fn print_full_context_typ(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> @lib.Pp raise {
  print_context(env, sigma, with_values=None, None, @library.Lib::contents())
}

// ---------------------------------------------------------------------------
// Command line [-output-context]

///|
/// TODO: see the comment for {!print_leaf_entry}
fn ppr_print_full_pure_atomic(
  access : @library.IndirectAccessor,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  mp : @kernel.ModPath,
  lobj : @library.Obj,
) -> @lib.Pp raise {
  match lobj.prj(DeclareInternal::constant_tag()) {
    Some((id, _)) => {
      let kn = @kernel.KerName::make(mp, id)
      let con = @library.Global::constant_of_kn(kn)
      let cb = @library.Global::lookup_constant(con)
      let typ = cb.const_type
      let pp = match cb.const_body {
        Undef(_) => {
          let ptyp = @printing.pr_ltype_env(env, sigma, typ)
          @lib.str("Parameter ") +
          ppr_print_basename(con) +
          @lib.str(" :") +
          @lib.spc() +
          ptyp
        }
        OpaqueDef(lc) => {
          let pbody = @printing.pr_lconstr_env(
            env,
            sigma,
            @library.Global::force_proof(access, lc).0,
          )
          let ptyp = @printing.pr_ltype_env(env, sigma, typ)
          @lib.str("Theorem ") +
          ppr_print_basename(con) +
          @lib.cut() +
          @lib.str(" : ") +
          ptyp +
          @lib.str(".") +
          @lib.fnl() +
          @lib.str("Proof ") +
          pbody
        }
        Def(c) => {
          let pbody = @printing.pr_lconstr_env(env, sigma, c)
          let ptyp = @printing.pr_ltype_env(env, sigma, typ)
          @lib.str("Definition ") +
          ppr_print_basename(con) +
          @lib.cut() +
          @lib.str("  : ") +
          ptyp +
          @lib.cut() +
          @lib.str(" := ") +
          pbody
        }
        Primitive(_) => {
          let ptyp = @printing.pr_ltype_env(env, sigma, typ)
          @lib.str("Primitive ") +
          ppr_print_basename(con) +
          @lib.str(" :") +
          @lib.spc() +
          ptyp
        }
        Symbol(_) => {
          let ptyp = @printing.pr_ltype_env(env, sigma, typ)
          @lib.str("Symbol ") +
          ppr_print_basename(con) +
          @lib.str(" :") +
          @lib.spc() +
          ptyp
        }
      }
      @lib.hov(0, pp) + @lib.str(".") + @lib.fnl() + @lib.fnl()
    }
    None =>
      match lobj.prj(DeclareIndInternal::obj_inductive()) {
        Some((id, _)) => {
          let kn = @kernel.KerName::make(mp, id)
          let mind = @library.Global::mind_of_kn(kn)
          let mib = @library.Global::lookup_mind(mind)
          pr_mutual_inductive_body(@library.Global::env(), mind, mib, None) +
          @lib.fnl() +
          @lib.fnl()
        }
        None => @lib.mt()
      }
  }
}

///|
fn ppr_print_full_pure_leaf(
  access : @library.IndirectAccessor,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  mp : @kernel.ModPath,
  leaf : @library.LibObject,
) -> @lib.Pp raise {
  match leaf {
    AtomicObject(lobj) =>
      ppr_print_full_pure_atomic(access, env, sigma, mp, lobj)
    ModuleObject(id, _) =>
      // TODO: make it reparsable
      print_module(with_body=true, MPdot(mp, id)) +
      @lib.str(".") +
      @lib.fnl() +
      @lib.fnl()
    ModuleTypeObject(id, _) =>
      // TODO: make it reparsable
      print_modtype(MPdot(mp, id)) + @lib.str(".") + @lib.fnl() + @lib.fnl()
    _ => @lib.mt()
  }
}

///|
/// [Prettyp.print_full_pure_context access env sigma] (command line
/// [-output-context]).
pub fn print_full_pure_context(
  access : @library.IndirectAccessor,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
) -> @lib.Pp raise {
  // [prec ((node, leaves) :: rest) = let pp = ... in prec rest ++ pp]
  let pps = []
  for x in @library.Lib::contents() {
    let (node, leaves) = x
    let mp = @library.Lib::node_prefix(node).obj_mp
    let pp = pmod_prlist(
      l => ppr_print_full_pure_leaf(access, env, sigma, mp, l),
      leaves,
    )
    pps.push(pp)
  }
  let mut res = @lib.mt()
  for pp in pps {
    res = pp + res
  }
  res
}

// ---------------------------------------------------------------------------
// Command [Print Section]

// For printing an inductive definition with its constructors and
// elimination, assume that the declaration of constructors and eliminations
// follows the definition of the inductive type

///|
/// This is designed to print the contents of an opened section
fn ppr_read_dir_context(
  dir : @library.GlobDirRef,
) -> @library.LibrarySegment[@library.InterpFrozen] {
  let cxt = @library.Lib::contents()
  let mut in_cxt : @library.LibrarySegment[@library.InterpFrozen] = @list.List([])
  let mut cxt = cxt
  let mut result : @library.LibrarySegment[@library.InterpFrozen] = @list.List([])
  while true {
    match (dir, cxt) {
      (_, Empty) => {
        result = @list.List([])
        break
      }
      (
        DirOpenSection(dir),
        More((OpenedSection({ obj_path, .. }, _), _) as hd, tail=rest),
      ) =>
        if @library.eq_full_path(dir, obj_path) {
          result = in_cxt.prepend(hd)
          break
        } else {
          in_cxt = in_cxt.prepend(hd)
          cxt = rest
        }
      (
        DirOpenModule(mp)
        | DirOpenModtype(mp),
        More((OpenedModule(_, _, { obj_mp, .. }, _), _) as hd, tail=rest),
      ) =>
        if mp == obj_mp {
          result = in_cxt.prepend(hd)
          break
        } else {
          in_cxt = in_cxt.prepend(hd)
          cxt = rest
        }
      (_, More(hd, tail=rest)) => {
        in_cxt = in_cxt.prepend(hd)
        cxt = rest
      }
    }
  }
  result.rev()
}

///|
fn ppr_read_sec_context(
  qid : @library.Qualid,
) -> @library.LibrarySegment[@library.InterpFrozen] raise {
  let dir = @library.Nametab::locate_section(qid) catch {
    e if @lib.Loc::strip(e) is @library.NotFound =>
      @lib.user_err(loc?=qid.loc, @lib.str("Unknown section."))
    e => raise e
  }
  ppr_read_dir_context(DirOpenSection(dir))
}

///|
/// [Prettyp.print_sec_context access env sigma sec]
pub fn print_sec_context(
  access : @library.IndirectAccessor,
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  sec : @library.Qualid,
) -> @lib.Pp raise {
  print_context(
    env,
    sigma,
    with_values=Some(access),
    None,
    ppr_read_sec_context(sec),
  )
}

///|
/// [Prettyp.print_sec_context_typ env sigma sec]: command [Print Section].
pub fn print_sec_context_typ(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  sec : @library.Qualid,
) -> @lib.Pp raise {
  print_context(env, sigma, with_values=None, None, ppr_read_sec_context(sec))
}

///|
fn ppr_print_dir_context_typ(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  dir : @library.GlobDirRef,
) -> @lib.Pp raise {
  print_context(env, sigma, with_values=None, None, ppr_read_dir_context(dir))
}
