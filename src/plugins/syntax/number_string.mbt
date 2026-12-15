// Port of plugins/syntax/number_string.ml (+ number_string.mli): the
// Number Notation and String Notation commands (dune library
// [number_string_notation_plugin], findlib name
// "rocq-runtime.plugins.number_string_notation"). The interpretation of the
// notations is done by src/interp (PrimNotations, Notation); this module
// checks the types of the conversion functions and builds the
// [prim_token_notation_obj] of the notation.
//
// Deviations:
// - [number_string_via] is [NumberStringVia], [number_option] is
//   [NumberOption] ([After] / [Via]); the ['kind target] record is the
//   private [NstrTarget[K]], [target_type] is the private [NstrTargetType]
//   ([TargetInd] / [TargetPrim]).
// - [CSet] / [CMap] ([Set.Make]/[CMap.Make (Termops.ConstrData)]) are the
//   private [NstrCMap], a sorted association array whose order is
//   [Termops.ConstrData.compare] (the iteration order is observable: the
//   first missing constructor reported, the numbering of inductives);
//   [Int.Map] is an array indexed by the number.
// - [Environ.QGlobRef.equal env] is [==] (the canonical equality).
// - [Constr.compare_head_gen_leq_with] has no [kind] arguments in the
//   MoonBit kernel: [eq_constr_nounivs] strips the head casts of both terms
//   ([Constr.kind_nocast]) before calling it, at each level.
// - The printers of the warnings ([warn_abstract_large_num_no_op],
//   [warn_via_remapping], [warn_via_type_mismatch]) are not raising: a
//   [Not_found] (or other error) of [Termops.pr_global_env] /
//   [Printer.pr_global] / [Printer.pr_constr_env] there aborts (as in
//   src/vernac's warnings).
// - [Not_found] is [@clib.NotFound]; handlers look through located errors
//   ([@lib.Loc::strip]). [assert false] aborts; [destInd] on a
//   non-inductive raises [@kernel.DestKO].
// - Where OCaml evaluates the components of a tuple, the arguments of a
//   constructor or the elements of a list literal right to left and they
//   may raise or warn, they are computed in that order (the [targets]
//   lists, [TargetPrim], the [tcnst, tindc] pair, the [ind2ty, ty2ind]
//   folds).

///|
/// [number_string_via]
pub type NumberStringVia = (
  @library.Qualid,
  @list.List[(Bool, @library.Qualid, @library.Qualid)],
)

///|
/// [number_option]
pub(all) enum NumberOption {
  After(@interp.NumnotOption)
  Via(NumberStringVia)
}

///|
/// [mkRef env sigma g]
fn nstr_mk_ref(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  g : @kernel.GlobRef,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  let (sigma, c) = sigma.fresh_global(env, g)
  (sigma, c)
}

///|
/// [gref q]
fn nstr_gref(q : @kernel.GlobRef) -> @pretyping.GlobConstr {
  @lib.DAst::make(GRef(q, None))
}

// Number notation

///|
/// [warn_abstract_large_num_no_op]
let nstr_warn_abstract_large_num_no_op : @lib.WarnMsg[@kernel.GlobRef] = @lib.CWarnings::create(
  name="abstract-large-number-no-op",
  category=@lib.CoreCategories::numbers(),
  f => {
    let pf = @engine.pr_global_env(@library.Global::env(), f) catch {
      _ => abort("Termops.pr_global_env: Not_found")
    }
    @lib.strbrk("The 'abstract after' directive has no effect when ") +
    @lib.strbrk("the parsing function (") +
    pf +
    @lib.strbrk(") targets an ") +
    @lib.strbrk("option type.")
  },
)

///|
/// [get_constructors ind]
fn nstr_get_constructors(
  ind : @kernel.Inductive,
) -> @list.List[@kernel.GlobRef] {
  let (_, oib) = @library.Global::lookup_inductive(ind)
  let mc = oib.mind_consnames
  @list.List(
    mc.mapi((j, _) => @kernel.GlobRef::ConstructRef({ ind, idx: j + 1, })),
  )
}

///|
/// [unsafe_ref_ind q]
fn nstr_unsafe_ref_ind(q : @kernel.GlobRef) -> @kernel.Inductive raise {
  match q {
    IndRef(i) => i
    _ => raise @clib.NotFound
  }
}

///|
/// ['kind target]
priv struct NstrTarget[K] {
  kind : K
  typ : @pretyping.GlobConstr
}

///|
/// [locate_z ()]
fn nstr_locate_z() -> @list.List[NstrTarget[@interp.TargetKind]] raise {
  let zn = "num.Z.type"
  let pn = "num.pos.type"
  let refs = try {
    let q_pos = @library.lib_ref(pn)
    let q_z = @library.lib_ref(zn)
    Some((q_z, q_pos))
  } catch {
    @library.NotFoundRef(_) => None
  }
  match refs {
    None => @list.List([])
    Some((q_z, q_pos)) => {
      let z_ty : @interp.ZPosTy = {
        z_ty: nstr_unsafe_ref_ind(q_z),
        pos_ty: nstr_unsafe_ref_ind(q_pos),
      }
      @list.List([{ kind: TargetZ(z_ty), typ: nstr_gref(q_z), }])
    }
  }
}

///|
/// [locate_number ()]
fn nstr_locate_number() -> @list.List[NstrTarget[@interp.TargetKind]] raise {
  let dint = "num.int.type"
  let duint = "num.uint.type"
  let dec = "num.decimal.type"
  let hint = "num.hexadecimal_int.type"
  let huint = "num.hexadecimal_uint.type"
  let hex = "num.hexadecimal.type"
  let int = "num.num_int.type"
  let uint = "num.num_uint.type"
  let num = "num.number.type"
  // the components of the tuple are evaluated right to left
  let refs = try {
    let q_num = @library.lib_ref(num)
    let q_uint = @library.lib_ref(uint)
    let q_int = @library.lib_ref(int)
    let q_hex = @library.lib_ref(hex)
    let q_huint = @library.lib_ref(huint)
    let q_hint = @library.lib_ref(hint)
    let q_dec = @library.lib_ref(dec)
    let q_duint = @library.lib_ref(duint)
    let q_dint = @library.lib_ref(dint)
    Some((q_dint, q_duint, q_dec, q_hint, q_huint, q_hex, q_int, q_uint, q_num))
  } catch {
    @library.NotFoundRef(_) => None
  }
  match refs {
    None => @list.List([])
    Some((q_dint, q_duint, q_dec, q_hint, q_huint, q_hex, q_int, q_uint, q_num)) => {
      // record fields are evaluated right to left as well
      let uint_ = nstr_unsafe_ref_ind(q_uint)
      let int_ = nstr_unsafe_ref_ind(q_int)
      let hex_uint = nstr_unsafe_ref_ind(q_huint)
      let hex_int = nstr_unsafe_ref_ind(q_hint)
      let dec_uint = nstr_unsafe_ref_ind(q_duint)
      let dec_int = nstr_unsafe_ref_ind(q_dint)
      let int_ty : @interp.IntTy = {
        dec_int,
        dec_uint,
        hex_int,
        hex_uint,
        int: int_,
        uint: uint_,
      }
      let number = nstr_unsafe_ref_ind(q_num)
      let hexadecimal = nstr_unsafe_ref_ind(q_hex)
      let decimal = nstr_unsafe_ref_ind(q_dec)
      let num_ty : @interp.NumberTy = {
        int: int_ty,
        decimal,
        hexadecimal,
        number,
      }
      @list.List([
        { kind: TargetInt(int_ty), typ: nstr_gref(q_int), },
        { kind: TargetUInt(int_ty), typ: nstr_gref(q_uint), },
        { kind: TargetNumber(num_ty), typ: nstr_gref(q_num), },
      ])
    }
  }
}

///|
/// [locate_int63 ()]
fn nstr_locate_int63() -> @list.List[NstrTarget[@interp.TargetKind]] raise {
  let pos_neg_int63n = "num.int63.pos_neg_int63"
  let pos_neg_int63 = @library.lib_ref(pos_neg_int63n) catch {
    @library.NotFoundRef(_) => return @list.List([])
  }
  @list.List([
    {
      kind: TargetInt63({
        pos_neg_int63_ty: nstr_unsafe_ref_ind(pos_neg_int63),
      }),
      typ: nstr_gref(pos_neg_int63),
    },
  ])
}

///|
/// [locate_float ()]
fn nstr_locate_float() -> @list.List[NstrTarget[@interp.TargetKind]] {
  let floatn = "num.float.type"
  let q_float = @library.lib_ref(floatn) catch {
    @library.NotFoundRef(_) => return @list.List([])
  }
  @list.List([{ kind: TargetFloat64, typ: nstr_gref(q_float), }])
}

///|
/// [has_type env sigma f ty]
fn nstr_has_type(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  f : @pretyping.GlobConstr,
  ty : @pretyping.GlobConstr,
) -> Bool raise {
  let c = @lib.DAst::make(
    @pretyping.GlobConstrR::GCast(f, Some(DEFAULTcast), ty),
  )
  let flags = { ..@pretyping.all_and_fail_flags, use_coercions: false, }
  try {
    let _ = @pretyping.understand(flags~, env, sigma, c)
    true
  } catch {
    e if @lib.Loc::strip(e) is @pretyping.PretypeError(_, _, _) => false
    e => raise e
  }
}

///|
/// [q_option ()]
fn nstr_q_option() -> @kernel.GlobRef? {
  @library.lib_ref_opt("core.option.type")
}

///|
/// [q_result ()]
fn nstr_q_result() -> @kernel.GlobRef? {
  @library.lib_ref_opt("core.result.type")
}

///|
/// [opt >>? f] of [is_to_target] / [is_from_target]
fn nstr_opt_bind(
  opt : @kernel.GlobRef?,
  f : (@kernel.GlobRef) -> Bool raise,
) -> Bool raise {
  match opt {
    None => false
    Some(x) => f(x)
  }
}

///|
/// [arrow x y]
fn nstr_arrow(
  x : @pretyping.GlobConstr,
  y : @pretyping.GlobConstr,
) -> @pretyping.GlobConstr {
  @lib.DAst::make(GProd(Anonymous, None, Explicit, x, y))
}

///|
/// [app x y]
fn nstr_app(
  x : @kernel.GlobRef,
  y : @pretyping.GlobConstr,
) -> @pretyping.GlobConstr {
  @lib.DAst::make(GApp(nstr_gref(x), @list.List([y])))
}

///|
/// [app2 x y z]
fn nstr_app2(
  x : @kernel.GlobRef,
  y : @pretyping.GlobConstr,
  z : @pretyping.GlobConstr,
) -> @pretyping.GlobConstr {
  @lib.DAst::make(GApp(nstr_gref(x), @list.List([y, z])))
}

///|
/// [ghole]
fn nstr_ghole() -> @pretyping.GlobConstr {
  @lib.DAst::make(GHole(GInternalHole))
}

///|
/// [is_to_target env sigma f cty {kind; typ}]
fn[K] nstr_is_to_target(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  f : @pretyping.GlobConstr,
  cty : @pretyping.GlobConstr,
  target : NstrTarget[K],
) -> (K, @interp.OptionKind)? raise {
  let { kind, typ, } = target
  if nstr_has_type(env, sigma, f, nstr_arrow(typ, cty)) {
    Some((kind, OptDirect))
  } else if nstr_opt_bind(nstr_q_option(), q_opt => {
      nstr_has_type(env, sigma, f, nstr_arrow(typ, nstr_app(q_opt, cty)))
    }) {
    Some((kind, OptOption))
  } else if nstr_opt_bind(nstr_q_result(), q_result => {
      nstr_has_type(
        env,
        sigma,
        f,
        nstr_arrow(typ, nstr_app2(q_result, cty, nstr_ghole())),
      )
    }) {
    Some((kind, OptError))
  } else {
    None
  }
}

///|
/// [is_from_target env sigma g cty {kind; typ}]
fn[K] nstr_is_from_target(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  g : @pretyping.GlobConstr,
  cty : @pretyping.GlobConstr,
  target : NstrTarget[K],
) -> (K, @interp.OptionKind)? raise {
  let { kind, typ, } = target
  if nstr_has_type(env, sigma, g, nstr_arrow(cty, typ)) {
    Some((kind, OptDirect))
  } else if nstr_opt_bind(nstr_q_option(), q_opt => {
      nstr_has_type(env, sigma, g, nstr_arrow(cty, nstr_app(q_opt, typ)))
    }) {
    Some((kind, OptOption))
  } else if nstr_opt_bind(nstr_q_result(), q_result => {
      nstr_has_type(
        env,
        sigma,
        g,
        nstr_arrow(cty, nstr_app2(q_result, typ, nstr_ghole())),
      )
    }) {
    Some((kind, OptError))
  } else {
    None
  }
}

///|
/// [List.find_map (fun target -> is_to_target env sigma f cty target) targets]
/// (and [is_from_target] with [from=true]).
fn[K] nstr_find_target(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  from~ : Bool,
  f : @pretyping.GlobConstr,
  cty : @pretyping.GlobConstr,
  targets : @list.List[NstrTarget[K]],
) -> (K, @interp.OptionKind)? raise {
  for target in targets {
    let r = if from {
      nstr_is_from_target(env, sigma, f, cty, target)
    } else {
      nstr_is_to_target(env, sigma, f, cty, target)
    }
    if r is Some(_) {
      return r
    }
  }
  None
}

///|
/// [type_error_to f ty] (number notations)
fn[A] nstr_type_error_to(f : @library.Qualid, ty : @library.Qualid) -> A raise {
  let ppty = @library.pr_qualid(ty)
  @lib.user_err(
    @library.pr_qualid(f) +
    @lib.str(" should go from Number.int to ") +
    ppty +
    @lib.str(" or (option ") +
    ppty +
    @lib.str("), or (result ") +
    ppty +
    @lib.str(" _).") +
    @lib.fnl() +
    @lib.strbrk(
      "Instead of Number.int, the types Number.uint or Z or PrimInt63.pos_neg_int63 or PrimFloat.float or Number.number could be used (you may need to require BinNums or Number or PrimInt63 or PrimFloat first).",
    ),
  )
}

///|
/// [type_error_of g ty] (number notations)
fn[A] nstr_type_error_of(g : @library.Qualid, ty : @library.Qualid) -> A raise {
  @lib.user_err(
    @library.pr_qualid(g) +
    @lib.str(" should go from ") +
    @library.pr_qualid(ty) +
    @lib.str(" to Number.int or (option Number.int), or (result Number.int _).") +
    @lib.fnl() +
    @lib.strbrk(
      "Instead of Number.int, the types Number.uint or Z or PrimInt63.pos_neg_int63 or PrimFloat.float or Number.number could be used (you may need to require BinNums or Number or PrimInt63 or PrimFloat first).",
    ),
  )
}

///|
/// [error_params ind]
fn[A] nstr_error_params(ind : @kernel.Inductive) -> A raise {
  @lib.user_err(
    @lib.str("Wrong number of parameters for inductive") +
    @lib.spc() +
    @printing.pr_global(IndRef(ind)) +
    @lib.str("."),
  )
}

///|
/// [remapping_error ?loc ty ty' ty'']
fn[A] nstr_remapping_error(
  loc? : @lib.Loc,
  ty : @kernel.GlobRef,
  ty1 : @kernel.GlobRef,
  ty2 : @kernel.GlobRef,
) -> A raise {
  // the operands of [++] are evaluated right to left
  let p2 = @printing.pr_global(ty2)
  let p1 = @printing.pr_global(ty1)
  let p0 = @printing.pr_global(ty)
  @lib.user_err(
    loc?,
    p0 +
    @lib.str(" was already mapped to") +
    @lib.spc() +
    p1 +
    @lib.str(" and cannot be remapped to") +
    @lib.spc() +
    p2 +
    @lib.str("."),
  )
}

///|
/// [error_missing c]
fn[A] nstr_error_missing(c : @kernel.GlobRef) -> A raise {
  @lib.user_err(
    @lib.str("Missing mapping for constructor ") +
    @printing.pr_global(c) +
    @lib.str("."),
  )
}

///|
/// [Printer.pr_constr_env env sigma] in a warning printer.
fn nstr_warn_pr_constr(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> @lib.Pp {
  @printing.pr_constr_env(env, sigma, c) catch {
    _ => abort("Printer.pr_constr_env: error in a warning printer")
  }
}

///|
/// [warn_via_remapping]
let nstr_warn_via_remapping : @lib.WarnMsg[
  (@kernel.Env, @engine.EvarMap, @kernel.Constr, @kernel.Constr, @kernel.Constr),
] = @lib.CWarnings::create(
  name="via-type-remapping",
  category=@lib.CoreCategories::numbers(),
  x => {
    let (env, sigma, ty, ty1, ty2) = x
    let constr = c => nstr_warn_pr_constr(env, sigma, c)
    let p2 = constr(ty2)
    let p1 = constr(ty1)
    let p0 = constr(ty)
    p0 +
    @lib.str(" was already mapped to") +
    @lib.spc() +
    p1 +
    @lib.str(", mapping it also to") +
    @lib.spc() +
    p2 +
    @lib.str(" might yield ill typed terms when using the notation.")
  },
)

///|
/// [warn_via_type_mismatch]
let nstr_warn_via_type_mismatch : @lib.WarnMsg[
  (
    @kernel.Env,
    @engine.EvarMap,
    @kernel.GlobRef,
    @kernel.GlobRef,
    @kernel.Constr,
    @kernel.Constr,
  ),
] = @lib.CWarnings::create(
  name="via-type-mismatch",
  category=@lib.CoreCategories::numbers(),
  x => {
    let (env, sigma, g, g1, exp, actual) = x
    let constr = c => nstr_warn_pr_constr(env, sigma, c)
    let pr_global = r => {
      @printing.pr_global(r) catch {
        _ => abort("Printer.pr_global: Not_found")
      }
    }
    let pa = constr(actual)
    let pe = constr(exp)
    let pg1 = pr_global(g1)
    let pg = pr_global(g)
    @lib.str("Type of") +
    @lib.spc() +
    pg +
    @lib.str(" seems incompatible with the type of") +
    @lib.spc() +
    pg1 +
    @lib.str(".") +
    @lib.spc() +
    @lib.str("Expected type is: ") +
    pe +
    @lib.spc() +
    @lib.str("instead of ") +
    pa +
    @lib.str(".") +
    @lib.spc() +
    @lib.str("This might yield ill typed terms when using the notation.")
  },
)

///|
/// [multiple_via_error ()]
fn[A] nstr_multiple_via_error() -> A raise {
  @lib.user_err(@lib.str("Multiple 'via' options."))
}

///|
/// [multiple_after_error ()]
fn[A] nstr_multiple_after_error() -> A raise {
  @lib.user_err(
    @lib.str("Multiple 'warning after' or 'abstract after' options."),
  )
}

///|
/// [via_abstract_error ()]
fn[A] nstr_via_abstract_error() -> A raise {
  @lib.user_err(@lib.str("'via' and 'abstract' cannot be used together."))
}

///|
/// [locate_sort qid] of [locate_global_sort_inductive_or_constant]
fn nstr_locate_sort(
  sigma : @engine.EvarMap,
  qid : @library.Qualid,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  match @library.Nametab::locate_extended(qid) {
    TrueGlobal(_) => raise @clib.NotFound
    Abbrev(kn) =>
      match @interp.Abbreviation::find_interp(kn) {
        (Empty, NSort(r)) => {
          let (sigma, c) = @pretyping.fresh_glob_sort_in_quality(sigma, r)
          let c = @engine.ESorts::kind(sigma, c)
          (sigma, Sort(c))
        }
        _ => raise @clib.NotFound
      }
  }
}

///|
/// [locate_global_sort_inductive_or_constant env sigma qid]
fn nstr_locate_global_sort_inductive_or_constant(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  qid : @library.Qualid,
) -> (@engine.EvarMap, @kernel.Constr) raise {
  nstr_locate_sort(sigma, qid) catch {
    e if @lib.Loc::strip(e) is @clib.NotFound => {
      let g = @interp.global_with_alias(qid)
      match g {
        IndRef(_) | ConstRef(_) => ()
        VarRef(_) | ConstructRef(_) =>
          @lib.user_err(
            @library.pr_qualid(qid) +
            @lib.spc() +
            @lib.str("is not an inductive type or a constant."),
          )
      }
      nstr_mk_ref(env, sigma, g)
    }
    e => raise e
  }
}

///|
/// [locate_global_constructor_inductive_or_constant env sigma qid]
fn nstr_locate_global_constructor_inductive_or_constant(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  qid : @library.Qualid,
) -> (@engine.EvarMap, @kernel.GlobRef, @kernel.Constr) raise {
  let g = @interp.global_with_alias(qid)
  match g {
    ConstructRef(_) | IndRef(_) | ConstRef(_) => ()
    VarRef(_) =>
      @lib.user_err(
        @library.pr_qualid(qid) +
        @lib.spc() +
        @lib.str("is a section variable."),
      )
  }
  let (sigma, c) = nstr_mk_ref(env, sigma, g)
  (sigma, g, c)
}

///|
/// [get_type env sigma c] retrieves the type of [c] and returns a pair
/// [l, t] such that [c : l_0 -> ... -> l_n -> t].
fn nstr_get_type(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> (@list.List[(@kernel.BinderAnnot, @kernel.Constr)], @kernel.Constr) raise {
  // inspired from [compute_implicit_names] in "interp/impargs.ml"
  let t = @pretyping.get_type_of(env, sigma, c)
  let mut env = env
  let mut t = t
  let mut acc : @list.List[(@kernel.BinderAnnot, @kernel.Constr)] = @list.List([])
  while true {
    t = @pretyping.whd_all(env, sigma, t)
    match @engine.kind(sigma, t) {
      Prod(na, a, b) => {
        let a = @pretyping.whd_all(env, sigma, a)
        let rel = @kernel.RelDecl::LocalAssum(na, a)
        env = @engine.push_rel(rel, env)
        acc = acc.prepend((na, a))
        t = b
      }
      _ => break
    }
  }
  (acc.rev(), t)
}

///|
/// [elaborate_to_post_params env sigma ty_ind params] builds the [to_post]
/// translation (c.f., interp/notation.mli) for the numeral notation to
/// parse/print type [ty_ind]. This translation is the identity
/// ([ToPostCopy]) except that it checks ([ToPostCheck]) that the parameters
/// of the inductive type [ty_ind] match the ones given in [params].
fn nstr_elaborate_to_post_params(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ty_ind : @kernel.Inductive,
  params : @list.List[@kernel.Constr?],
) -> (
  Array[
    @list.List[
      (@kernel.GlobRef, @kernel.GlobRef, @list.List[@interp.ToPostArg]),
    ],
  ],
  @list.List[@kernel.GlobRef],
) raise {
  let to_post_for_constructor = (indc : @kernel.GlobRef) => {
    let (sigma, c) = match indc {
      ConstructRef(_) => nstr_mk_ref(env, sigma, indc)
      _ => abort("Assert_failure: number_string.ml elaborate_to_post_params") // c.f. get_constructors
    }
    let (args, t) = nstr_get_type(env, sigma, c)
    let params_indc : @list.List[@kernel.Constr] = match t {
      App(_, a) => @list.List(a)
      _ => @list.List([])
    }
    let sz = args.length()
    let a : Array[@interp.ToPostArg] = Array::make(sz, ToPostCopy)
    if params.length() != params_indc.length() {
      nstr_error_params(ty_ind)
    }
    for pp in params.zip(params_indc) {
      let (param, param_indc) = pp
      match (param, param_indc) {
        (Some(p), Rel(i)) if i <= sz => a[sz - i] = ToPostCheck(p)
        _ => ()
      }
    }
    (indc, indc, @list.List(a))
  }
  let pt_refs = nstr_get_constructors(ty_ind)
  let to_post_0 = pt_refs.map(to_post_for_constructor)
  let to_post = {
    let only_copy = (
      x : (@kernel.GlobRef, @kernel.GlobRef, @list.List[@interp.ToPostArg]),
    ) => x.2.all(a => a == ToPostCopy)
    if to_post_0.all(only_copy) {
      []
    } else {
      [to_post_0]
    }
  }
  (to_post, pt_refs)
}

///|
/// [Constr.kind_nocast]: the term with its head casts removed.
fn nstr_strip_casts(c : @kernel.Constr) -> @kernel.Constr {
  match c {
    Cast(c, _, _) => nstr_strip_casts(c)
    _ => c
  }
}

///|
/// [eq_constr_nounivs m n]
fn nstr_eq_constr_nounivs(m : @kernel.Constr, n : @kernel.Constr) -> Bool {
  // (not in upstream: deep applications by a loop)
  @kernel.eq_app_spine(
    c => nstr_strip_casts(c),
    c => nstr_strip_casts(c),
    true,
    (_, m, n) => nstr_eq_constr_nounivs(m, n),
    (_, m, n) => nstr_eq_constr_nounivs_node(m, n),
    0,
    m,
    n,
  )
}

///|
fn nstr_eq_constr_nounivs_node(m : @kernel.Constr, n : @kernel.Constr) -> Bool {
  physical_equal(m, n) ||
  @kernel.compare_head_gen_leq_with(
    (_, _, _) => true,
    (_, _) => true,
    (e1, e2) => nstr_eq_evars(e1, e2),
    (_, m, n) => nstr_eq_constr_nounivs(m, n),
    (_, m, n) => nstr_eq_constr_nounivs(m, n),
    0,
    nstr_strip_casts(m),
    nstr_strip_casts(n),
  )
}

///|
/// [eq_evars (evk1, args1) (evk2, args2)]
fn nstr_eq_evars(
  e1 : (Int32, @clib.SList[@kernel.Constr]),
  e2 : (Int32, @clib.SList[@kernel.Constr]),
) -> Bool {
  let (evk1, args1) = e1
  let (evk2, args2) = e2
  evk1 == evk2 && @clib.SList::equal(args1, args2, nstr_eq_constr_nounivs)
}

// [CMap.Make (Termops.ConstrData)] / [CSet]

///|
/// A map keyed by terms, ordered by [Termops.ConstrData.compare].
priv struct NstrCMap[V] {
  bindings : Array[(@kernel.Constr, V)]
}

///|
fn[V] NstrCMap::empty() -> NstrCMap[V] {
  { bindings: [], }
}

///|
fn[V] NstrCMap::singleton(k : @kernel.Constr, v : V) -> NstrCMap[V] {
  { bindings: [(k, v)], }
}

///|
/// The index of [k], or where to insert it.
fn[V] NstrCMap::search(self : NstrCMap[V], k : @kernel.Constr) -> (Int32, Bool) {
  let mut lo = 0
  let mut hi = self.bindings.length()
  while lo < hi {
    let mid = (lo + hi) / 2
    let c = @engine.ConstrData::compare(self.bindings[mid].0, k)
    if c == 0 {
      return (mid, true)
    } else if c < 0 {
      lo = mid + 1
    } else {
      hi = mid
    }
  }
  (lo, false)
}

///|
fn[V] NstrCMap::add(
  self : NstrCMap[V],
  k : @kernel.Constr,
  v : V,
) -> NstrCMap[V] {
  let b = self.bindings.copy()
  let (i, found) = self.search(k)
  if found {
    b[i] = (k, v)
  } else {
    b.insert(i, (k, v))
  }
  { bindings: b, }
}

///|
fn[V] NstrCMap::remove(self : NstrCMap[V], k : @kernel.Constr) -> NstrCMap[V] {
  let (i, found) = self.search(k)
  if found {
    let b = self.bindings.copy()
    b.remove(i) |> ignore
    { bindings: b, }
  } else {
    self
  }
}

///|
fn[V] NstrCMap::find_opt(self : NstrCMap[V], k : @kernel.Constr) -> V? {
  let (i, found) = self.search(k)
  if found {
    Some(self.bindings[i].1)
  } else {
    None
  }
}

///|
/// [elaborate_to_post_via]'s data on each pair [constant, constructor] of
/// the mapping: [(lcnst, cnst, tcnst, lindc, indc, tindc, impls)].
priv struct NstrViaItem {
  lcnst : @lib.Loc?
  cnst : @kernel.GlobRef
  tcnst : (@list.List[(@kernel.BinderAnnot, @kernel.Constr)], @kernel.Constr)
  lindc : @lib.Loc?
  indc : @kernel.GlobRef
  tindc : (@list.List[(@kernel.BinderAnnot, @kernel.Constr)], @kernel.Constr)
  impls : @list.List[@interp.ImplicitStatusInfo?]
}

///|
/// [get_type_wo_params c] of [elaborate_to_post_via]: ignore parameters of
/// inductive types.
fn nstr_get_type_wo_params(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  c : @kernel.Constr,
) -> (@list.List[(@kernel.BinderAnnot, @kernel.Constr)], @kernel.Constr) raise {
  let rm_params = (c : @kernel.Constr) => {
    match c {
      App(c, _) if c is Ind(_) => c
      _ => c
    }
  }
  let (lc, tc) = nstr_get_type(env, sigma, c)
  (lc.map(nc => (nc.0, rm_params(nc.1))), rm_params(tc))
}

///|
/// [rm_impls impls (l, t)]: [aux impls l]
fn nstr_rm_impls_aux(
  impls : @list.List[@interp.ImplicitStatusInfo?],
  l : @list.List[(@kernel.BinderAnnot, @kernel.Constr)],
) -> @list.List[(@kernel.BinderAnnot, @kernel.Constr)] {
  match (impls, l) {
    (More(Some(_), tail=impls), More(_, tail=b)) => nstr_rm_impls_aux(impls, b)
    (More(None, tail=impls), More(na, tail=b)) =>
      nstr_rm_impls_aux(impls, b).prepend(na)
    _ => l
  }
}

///|
/// [replace m (l, t)]
fn nstr_replace(
  m : NstrCMap[@kernel.Constr],
  lt : (@list.List[(@kernel.BinderAnnot, @kernel.Constr)], @kernel.Constr),
) -> @kernel.Constr {
  let (l, t) = lt
  let apply_m = (c : @kernel.Constr) => {
    match m.find_opt(c) {
      Some(c) => c
      None => c
    }
  }
  l
  .to_array()
  .rev_fold(init=apply_m(t), (b, na) => Prod(na.0, apply_m(na.1), b))
}

///|
/// [map_prod impls tindc] of [elaborate_to_post_via]
fn nstr_map_prod(
  ind2num : NstrCMap[Int32],
  impls : @list.List[@interp.ImplicitStatusInfo?],
  tindc : @list.List[(@kernel.BinderAnnot, @kernel.Constr)],
) -> @list.List[@interp.ToPostArg] {
  match impls {
    More(Some(_) as i, tail=impls) =>
      nstr_map_prod(ind2num, impls, tindc).prepend(
        ToPostHole(@interp.name_of_implicit(i)),
      )
    _ =>
      match tindc {
        Empty => @list.List([])
        More((_, a), tail=b) => {
          let t : @interp.ToPostArg = match ind2num.find_opt(a) {
            Some(i) => ToPostAs(i)
            None => ToPostCopy
          }
          let impls = match impls {
            Empty => @list.List([])
            More(_, tail=t) => t
          }
          nstr_map_prod(ind2num, impls, b).prepend(t)
        }
      }
  }
}

///|
/// [elaborate_to_post_via env sigma ty_name ty_ind l] builds the [to_post]
/// translation (c.f., interp/notation.mli) for the number notation to
/// parse/print type [ty_name] through the inductive [ty_ind] according to
/// the pairs [constant, constructor] in the list [l].
fn nstr_elaborate_to_post_via(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ty_name : @library.Qualid,
  ty_ind : @kernel.Inductive,
  l : @list.List[(Bool, @library.Qualid, @library.Qualid)],
) -> (
  Array[
    @list.List[
      (@kernel.GlobRef, @kernel.GlobRef, @list.List[@interp.ToPostArg]),
    ],
  ],
  @list.List[@kernel.GlobRef],
) raise {
  let (sigma, ty_name) = nstr_locate_global_sort_inductive_or_constant(
    env, sigma, ty_name,
  )
  let (sigma, ty_ind) = nstr_mk_ref(env, sigma, IndRef(ty_ind))
  // Retrieve constants and constructors mappings and their type.
  // For each constant [cnst] and inductive constructor [indc] in [l],
  // retrieve:
  // * its location: [lcnst] and [lindc]
  // * its GlobRef: [cnst] and [indc]
  // * its type: [tcnst] and [tindc] (decomposed in product by [get_type]
  //   above)
  // * [impls] are the implicit arguments of [cnst]
  let (sigma, l) = {
    let read = (
      sigma : @engine.EvarMap,
      x : (Bool, @library.Qualid, @library.Qualid),
    ) => {
      let (consider_implicits, cnst, indc) = x
      let (lcnst, lindc) = (cnst.loc, indc.loc)
      let (sigma, cnst, ccnst) = nstr_locate_global_constructor_inductive_or_constant(
        env, sigma, cnst,
      )
      let indc = @kernel.GlobRef::ConstructRef(
        @interp.global_constructor_with_alias(indc),
      )
      let (sigma, cindc) = nstr_mk_ref(env, sigma, indc)
      // the components of the pair are evaluated right to left
      let tindc = nstr_get_type_wo_params(env, sigma, cindc)
      let tcnst = nstr_get_type_wo_params(env, sigma, ccnst)
      let impls = if !consider_implicits {
        @list.List([])
      } else {
        @interp.select_stronger_impargs(@interp.implicits_of_global(cnst))
      }
      (sigma, { lcnst, cnst, tcnst, lindc, indc, tindc, impls, })
    }
    let mut sigma = sigma
    let items : Array[NstrViaItem] = []
    for x in l {
      let (s, item) = read(sigma, x)
      sigma = s
      items.push(item)
    }
    (sigma, @list.List(items))
  }
  let eq_indc = (indc : @kernel.GlobRef, it : NstrViaItem) => indc == it.indc
  // Collect all inductive types involved.
  // That is [ty_ind] and all final codomains of [tindc] above.
  let inds = l.fold(init=NstrCMap::singleton(ty_ind, ()), (s, it) => {
    s.add(it.tindc.1, ())
  })
  // And for each inductive, retrieve its constructors.
  let constructors = {
    let mut m : NstrCMap[@list.List[@kernel.GlobRef]] = NstrCMap::empty()
    for b in inds.bindings {
      let ind = b.0
      let inductive = match ind {
        Ind(i, _) => i
        _ => raise @kernel.DestKO
      }
      m = m.add(ind, nstr_get_constructors(inductive))
    }
    m
  }
  // Error if one [constructor] in some inductive in [inds]
  // doesn't appear exactly once in [l]
  let _ : @list.List[(@kernel.GlobRef, @kernel.GlobRef)] = l.fold(
    init=@list.List([]),
    (already_seen, it) => {
      let { cnst, lindc: loc, indc, .. } = it
      try {
        let cnst1 = match already_seen.lookup(indc) {
          Some(c) => c
          None => raise @clib.NotFound
        }
        nstr_remapping_error(loc?, indc, cnst1, cnst)
      } catch {
        e if @lib.Loc::strip(e) is @clib.NotFound =>
          already_seen.prepend((indc, cnst))
        e => raise e
      }
    },
  )
  // check for missing constructor and error
  for b in constructors.bindings {
    for cstr in b.1 {
      if !l.any(it => eq_indc(cstr, it)) {
        nstr_error_missing(cstr)
      }
    }
  }
  // Perform some checks on types and warn if they look strange.
  // These checks are neither sound nor complete, so we only warn.
  // associate inductives to types, and check that this mapping is one to
  // one and maps [ty_ind] to [ty_name]
  {
    let (ind2ty, ty2ind) = {
      let add = (
        loc : @lib.Loc?,
        ckey : @kernel.Constr,
        cval : @kernel.Constr,
        m : NstrCMap[@kernel.Constr],
      ) => {
        match m.find_opt(ckey) {
          None => m.add(ckey, cval)
          Some(old_cval) => {
            if !nstr_eq_constr_nounivs(old_cval, cval) {
              nstr_warn_via_remapping.warn(
                (env, sigma, ckey, old_cval, cval),
                loc?,
              )
            }
            m
          }
        }
      }
      let mut ind2ty = NstrCMap::singleton(ty_ind, ty_name)
      let mut ty2ind = NstrCMap::singleton(ty_name, ty_ind)
      for it in l {
        // the components of the pair are evaluated right to left
        let t2i = add(it.lindc, it.tcnst.1, it.tindc.1, ty2ind)
        let i2t = add(it.lcnst, it.tindc.1, it.tcnst.1, ind2ty)
        ind2ty = i2t
        ty2ind = t2i
      }
      (ind2ty, ty2ind)
    }
    // check that type of constants and constructors mapped in [l] match
    // modulo [ind2ty]
    for it in l {
      let { cnst, tcnst, lindc: loc, indc, tindc, impls, .. } = it
      let tcnst = (nstr_rm_impls_aux(impls, tcnst.0), tcnst.1)
      let tcnst1 = nstr_replace(NstrCMap::empty(), tcnst)
      if !nstr_eq_constr_nounivs(tcnst1, nstr_replace(ind2ty, tindc)) {
        let actual = nstr_replace(NstrCMap::empty(), tindc)
        let expected = nstr_replace(ty2ind, tcnst)
        nstr_warn_via_type_mismatch.warn(
          (env, sigma, indc, cnst, expected, actual),
          loc?,
        )
      }
    }
  }
  // Associate an index to each inductive, starting from 0 for [ty_ind].
  let (ind2num, num2ind, nb_ind) = {
    let mut ind2num = NstrCMap::singleton(ty_ind, 0)
    let num2ind = [ty_ind]
    let mut i = 1
    for b in constructors.remove(ty_ind).bindings {
      ind2num = ind2num.add(b.0, i)
      num2ind.push(b.0)
      i = i + 1
    }
    (ind2num, num2ind, i)
  }
  // Finally elaborate [to_post]
  let to_post = Array::makei(nb_ind, i => {
    let ctors = match constructors.find_opt(num2ind[i]) {
      Some(c) => c
      None => raise @clib.NotFound
    }
    ctors.map(indc => {
      let it = match l.find(it => eq_indc(indc, it)) {
        Some(it) => it
        None => raise @clib.NotFound
      }
      (indc, it.cnst, nstr_map_prod(ind2num, it.impls, it.tindc.0))
    })
  })
  // and use constants mapped to constructors of [ty_ind] as triggers.
  let pt_refs = to_post[0].map(x => x.1)
  (to_post, pt_refs)
}

///|
/// [target_type]
priv enum NstrTargetType {
  TargetInd((@kernel.Inductive, @list.List[@kernel.Constr?]))
  TargetPrim(
    @kernel.GlobRef,
    @list.List[@kernel.GlobRef],
    @interp.RequiredModule,
  )
}

///|
/// [locate_global_inductive_with_params allow_params qid]
fn nstr_locate_global_inductive_with_params(
  allow_params : Bool,
  qid : @library.Qualid,
) -> (@kernel.Inductive, @list.List[@kernel.Constr?]) raise {
  if !allow_params {
    raise @clib.NotFound
  }
  match @library.Nametab::locate_extended(qid) {
    TrueGlobal(_) => raise @clib.NotFound
    Abbrev(kn) =>
      match @interp.Abbreviation::find_interp(kn) {
        (Empty, NApp(NRef(IndRef(i), None), l)) => {
          let params = l.map(n => {
            match n {
              @interp.NHole(_) => None
              n => {
                let g = @interp.glob_constr_of_notation_constr(n)
                let (c, _) = {
                  let env = @library.Global::env()
                  let sigma = @engine.EvarMap::from_env(env)
                  @pretyping.understand(env, sigma, g)
                }
                Some(c)
              }
            }
          })
          (i, params)
        }
        _ => raise @clib.NotFound
      }
  }
}

///|
/// [locate_global_inductive_or_int63_or_float env allow_params qid]
fn nstr_locate_global_inductive_or_int63_or_float(
  _env : @kernel.Env,
  allow_params : Bool,
  qid : @library.Qualid,
) -> NstrTargetType raise {
  TargetInd(nstr_locate_global_inductive_with_params(allow_params, qid)) catch {
    e if @lib.Loc::strip(e) is @clib.NotFound => {
      let int63n = "num.int63.type"
      let int63c = "num.int63.wrap_int"
      let int63w = "num.int63.int_wrapper"
      let floatn = "num.float.type"
      let floatc = "num.float.wrap_float"
      let floatw = "num.float.float_wrapper"
      if allow_params &&
        @library.check_ref(int63n, @interp.global_with_alias(qid)) {
        nstr_target_prim(int63w, int63c, int63n)
      } else if allow_params &&
        @library.check_ref(floatn, @interp.global_with_alias(qid)) {
        nstr_target_prim(floatw, floatc, floatn)
      } else {
        TargetInd((@interp.global_inductive_with_alias(qid), @list.List([])))
      }
    }
    e => raise e
  }
}

///|
/// [TargetPrim (Rocqlib.lib_ref w, [Rocqlib.lib_ref c],
/// (Nametab.path_of_global (Rocqlib.lib_ref n), []))], whose arguments are
/// evaluated right to left.
fn nstr_target_prim(w : String, c : String, n : String) -> NstrTargetType raise {
  let path = (
    @library.Nametab::path_of_global(@library.lib_ref(n)),
    @list.List([]),
  )
  let refs = @list.List([@library.lib_ref(c)])
  let wrapper = @library.lib_ref(w)
  TargetPrim(wrapper, refs, path)
}

///|
/// [intern_cref env sigma r]
fn nstr_intern_cref(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  r : @library.Qualid,
) -> @pretyping.GlobConstr raise {
  @interp.intern_constr(
    env,
    sigma,
    @lib.CAst::make(@interp.ConstrExprR::CAppExpl((r, None), @list.List([]))),
  )
}

///|
/// [parse_opts] of [vernac_number_notation]
fn nstr_parse_opts(
  opts : @list.List[NumberOption],
) -> (NumberStringVia?, @interp.NumnotOption) raise {
  match opts {
    Empty => (None, Nop)
    More(h, tail=opts) => {
      let (via, opts) = nstr_parse_opts(opts)
      let via = match (h, via) {
        (Via(_), Some(_)) => nstr_multiple_via_error()
        (Via(v), None) => Some(v)
        _ => via
      }
      let opts : @interp.NumnotOption = match (h, opts) {
        (After(_), Warning(_) | Abstract(_)) => nstr_multiple_after_error()
        (After(a), Nop) => a
        _ => opts
      }
      (via, opts)
    }
  }
}

///|
/// [vernac_number_notation local ty f g opts scope]
pub fn vernac_number_notation(
  local_ : Bool,
  ty : @library.Qualid,
  f : @library.Qualid,
  g : @library.Qualid,
  opts : @list.List[NumberOption],
  scope : String,
) -> Unit raise {
  let (via, opts) = nstr_parse_opts(opts)
  match (via, opts) {
    (Some(_), Abstract(_)) => nstr_via_abstract_error()
    _ => ()
  }
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  // the elements of the list literal are evaluated right to left
  let targets = {
    let float = nstr_locate_float()
    let int63 = nstr_locate_int63()
    let z = nstr_locate_z()
    let number = nstr_locate_number()
    number.concat(z).concat(int63).concat(float)
  }
  let ty_name = ty
  let (ty, via) = match via {
    None => (ty, via)
    Some((ty1, a)) => (ty1, Some((ty, a)))
  }
  let tyc_params = nstr_locate_global_inductive_or_int63_or_float(
    env,
    via is None,
    ty,
  )
  let to_ty = @interp.global_with_alias(f)
  let of_ty = @interp.global_with_alias(g)
  let cty = nstr_intern_cref(env, sigma, ty)
  let (f_name, f) = (f, nstr_intern_cref(env, sigma, f))
  let (g_name, g) = (g, nstr_intern_cref(env, sigma, g))
  // Check the type of f
  let to_kind = match
    nstr_find_target(env, sigma, from=false, f, cty, targets) {
    Some(v) => v
    None => nstr_type_error_to(f_name, ty)
  }
  // Check the type of g
  let cty = match tyc_params {
    TargetPrim(c, _, _) => nstr_gref(c)
    TargetInd(_) => cty
  }
  let of_kind = match nstr_find_target(env, sigma, from=true, g, cty, targets) {
    Some(v) => v
    None => nstr_type_error_of(g_name, ty)
  }
  let (to_post, pt_required, pt_refs) = match tyc_params {
    TargetPrim(_, refs, path) => ([], path, refs)
    TargetInd((tyc, params)) => {
      let (to_post, pt_refs) = match via {
        None => nstr_elaborate_to_post_params(env, sigma, tyc, params)
        Some((ty, l)) => nstr_elaborate_to_post_via(env, sigma, ty, tyc, l)
      }
      (
        to_post,
        (@library.Nametab::path_of_global(IndRef(tyc)), @list.List([])),
        pt_refs,
      )
    }
  }
  let o : @interp.NumberNotationObj = {
    to_kind,
    to_ty,
    to_post,
    of_kind,
    of_ty,
    ty_name,
    warning: opts,
  }
  match (opts, to_kind) {
    (Abstract(_), (_, OptOption)) =>
      nstr_warn_abstract_large_num_no_op.warn(o.to_ty)
    _ => ()
  }
  let i : @interp.PrimTokenInfos = {
    pt_local: local_,
    pt_scope: scope,
    pt_interp_info: NumberNotation(o),
    pt_required,
    pt_refs,
    pt_in_match: true,
  }
  @interp.enable_prim_token_interpretation(i)
}

// String notation

///|
/// [locate_global_inductive_or_pstring env allow_params qid]
fn nstr_locate_global_inductive_or_pstring(
  _env : @kernel.Env,
  allow_params : Bool,
  qid : @library.Qualid,
) -> NstrTargetType raise {
  TargetInd(nstr_locate_global_inductive_with_params(allow_params, qid)) catch {
    e if @lib.Loc::strip(e) is @clib.NotFound => {
      let pstringn = "strings.pstring.type"
      let pstringc = "strings.pstring.wrap_string"
      let pstringw = "strings.pstring.string_wrapper"
      if allow_params &&
        @library.check_ref(pstringn, @interp.global_with_alias(qid)) {
        nstr_target_prim(pstringw, pstringc, pstringn)
      } else {
        TargetInd((@interp.global_inductive_with_alias(qid), @list.List([])))
      }
    }
    e => raise e
  }
}

///|
/// [locate_pstring ()]
fn nstr_locate_pstring() -> @list.List[NstrTarget[@interp.StringTargetKind]] {
  match @library.lib_ref_opt("strings.pstring.type") {
    None => @list.List([])
    Some(q_pstring) =>
      @list.List([{ kind: PString, typ: nstr_gref(q_pstring), }])
  }
}

///|
/// [locate_bytestring ()]
fn nstr_locate_bytestring() -> @list.List[NstrTarget[@interp.StringTargetKind]] {
  match @library.lib_ref_opt("core.byte.type") {
    None => @list.List([])
    Some(q_byte) => {
      let byte_target : NstrTarget[@interp.StringTargetKind] = {
        kind: ByteTarget,
        typ: nstr_gref(q_byte),
      }
      match @library.lib_ref_opt("core.list.type") {
        None => @list.List([byte_target])
        Some(q_list) => {
          let app = (x : @pretyping.GlobConstr, y : @pretyping.GlobConstr) => {
            @lib.DAst::make(@pretyping.GlobConstrR::GApp(x, @list.List([y])))
          }
          @list.List([
            { kind: ListByte, typ: app(nstr_gref(q_list), nstr_gref(q_byte)), },
            byte_target,
          ])
        }
      }
    }
  }
}

///|
/// [type_error_to f ty] (string notations)
fn[A] nstr_string_type_error_to(
  f : @library.Qualid,
  ty : @library.Qualid,
) -> A raise {
  let ppty = @library.pr_qualid(ty)
  @lib.user_err(
    @library.pr_qualid(f) +
    @lib.str(
      " should go from Byte.byte, (list Byte.byte), or PrimString.string to ",
    ) +
    ppty +
    @lib.str(" or (option ") +
    ppty +
    @lib.str("), or (result ") +
    ppty +
    @lib.str(" _)."),
  )
}

///|
/// [type_error_of g ty] (string notations)
fn[A] nstr_string_type_error_of(
  g : @library.Qualid,
  ty : @library.Qualid,
) -> A raise {
  @lib.user_err(
    @library.pr_qualid(g) +
    @lib.str(" should go from ") +
    @library.pr_qualid(ty) +
    @lib.strbrk(
      " to T or (option T) or (result T _), where T is either Byte.byte, (list Byte.byte), or PrimString.string.",
    ),
  )
}

///|
/// [vernac_string_notation local ty f g via scope]
pub fn vernac_string_notation(
  local_ : Bool,
  ty : @library.Qualid,
  f : @library.Qualid,
  g : @library.Qualid,
  via : NumberStringVia?,
  scope : String,
) -> Unit raise {
  let env = @library.Global::env()
  let sigma = @engine.EvarMap::from_env(env)
  // the elements of the list literal are evaluated right to left
  let targets = {
    let bytestring = nstr_locate_bytestring()
    let pstring = nstr_locate_pstring()
    pstring.concat(bytestring)
  }
  let ty_name = ty
  let (ty, via) = match via {
    None => (ty, via)
    Some((ty1, a)) => (ty1, Some((ty, a)))
  }
  let tyc_params = nstr_locate_global_inductive_or_pstring(env, via is None, ty)
  let to_ty = @interp.global_with_alias(f)
  let of_ty = @interp.global_with_alias(g)
  let (f_name, f) = (f, nstr_intern_cref(env, sigma, f))
  let (g_name, g) = (g, nstr_intern_cref(env, sigma, g))
  let cty = nstr_intern_cref(env, sigma, ty)
  // Check the type of f
  let to_kind = match
    nstr_find_target(env, sigma, from=false, f, cty, targets) {
    Some(v) => v
    None => nstr_string_type_error_to(f_name, ty)
  }
  // Check the type of g
  let of_kind = match nstr_find_target(env, sigma, from=true, g, cty, targets) {
    Some(v) => v
    None => nstr_string_type_error_of(g_name, ty)
  }
  let (to_post, pt_required, pt_refs) = match tyc_params {
    TargetPrim(_, refs, path) => ([], path, refs)
    TargetInd((tyc, params)) => {
      let (to_post, pt_refs) = match via {
        None => nstr_elaborate_to_post_params(env, sigma, tyc, params)
        Some((ty, l)) => nstr_elaborate_to_post_via(env, sigma, ty, tyc, l)
      }
      (
        to_post,
        (@library.Nametab::path_of_global(IndRef(tyc)), @list.List([])),
        pt_refs,
      )
    }
  }
  let o : @interp.StringNotationObj = {
    to_kind,
    to_ty,
    to_post,
    of_kind,
    of_ty,
    ty_name,
    warning: (),
  }
  let i : @interp.PrimTokenInfos = {
    pt_local: local_,
    pt_scope: scope,
    pt_interp_info: StringNotation(o),
    pt_required,
    pt_refs,
    pt_in_match: true,
  }
  @interp.enable_prim_token_interpretation(i)
}
