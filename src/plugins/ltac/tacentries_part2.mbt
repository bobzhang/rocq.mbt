// Port of plugins/ltac/tacentries.ml, second part: TACTIC EXTEND
// ([ty_sig], [tactic_extend]), ml_tactic_extend / ml_val_tactic_extend
// ([ml_ty_sig]) and ARGUMENT EXTEND ([argument_extend]). See the header of
// tacentries.mbt for the naming of the coqpp API.
//
// Deviations:
// * ['r ty_sig] (a GADT) is [TySig[R]], an abstract struct holding the
//   shape of the signature (terminals, and the untyped user symbols of the
//   arguments with whether each is a [constr] entry: [untype_user_symbol] and
//   [is_constr_entry] are computed by [ty_arg]) and the function
//   [eval_sign] of the signature, built by the smart constructors
//   [Tacentries::ty_nil], [ty_ident] and [ty_arg] with the types of the
//   OCaml constructors. The action of a rule is curried: for a signature
//   [TyArg (a, TyArg (b, TyNil))] it has type
//   [(A) -> (B) -> (InterpSign) -> Tactic[Unit] raise].
// * [ty_ml] (an existential) is the struct [TyML] holding the shape of its
//   signature and its erased evaluation function ([eval]).
// * [(_, 'a) ml_ty_sig] is [MlTySig[R, A]] ([ml_ty_nil()], [ml_ty_arg(s)]),
//   holding [ml_sig_len] and [cast_ml].
// * [argument_intern] / [argument_subst] / [argument_interp] (GADTs) are the
//   structs [ArgumentIntern[A, B]], [ArgumentSubst[B]],
//   [ArgumentInterp[B, C]] holding the functions [intern_fun],
//   [subst_fun] and [interp_fun] computed from each constructor. The
//   closures given by coqpp ([arg_intern_fun], [arg_subst_fun],
//   [arg_interp_simple]) are curried as coqpp emits them.
// * [tactic_extend] / [ml_tactic_extend] / [ml_val_tactic_extend] /
//   [argument_extend] run from the initialisation of plugins (coqpp [fn
//   init] blocks and top-level [let]s) and cannot raise: an invalid tactic
//   name ([Id.of_string]), the [assert]s and [Failure]s abort.
// * [get_identifier i] ([Id.of_string_soft "$i"], never a fatal
//   refutation) is the string ["$i"].
// * [MLTacMap] ([Map.Make] on [ml_tactic_name], only looked up) is a [Map].
// * The grammar rules of an [ARGUMENT EXTEND] and its Ltac quotation are
//   registered through [ltac_plugin_defer_static] (ltac_plugin.mbt): the
//   ARGUMENT EXTENDs of the plugin's own grammar files are top-level [let]s,
//   evaluated before the [fn init] that runs the plugin's GRAMMAR EXTENDs in
//   link order, so their plugin initialisation functions are registered
//   after g_ltac's (whose levels of [tactic_value] the quotations extend).
// * The [ltac:val] generic argument of [in_tacval] is created in a
//   top-level [let]; its registrations run in [fn init].

// TACTIC EXTEND --------------------------------------------------------------

///|
/// An element of the shape of a [ty_sig].
enum TentSigItem {
  /// [TyIdent s]
  SigIdent(String)
  /// [TyArg a]: [untype_user_symbol a] and [is_constr_entry a].
  SigArg(@parsing.UserSymbol[@pretyping.ArgTAny], Bool)
}

///|
/// ['r ty_sig]
pub struct TySig[R] {
  priv items : @list.List[TentSigItem]
  /// [eval_sign sign]
  priv eval : (R, @list.List[@pretyping.Val], InterpSign) -> @engine.Tactic[
    Unit,
  ] raise
}

///|
/// [TyNil]
pub fn Tacentries::ty_nil() -> TySig[(InterpSign) -> @engine.Tactic[Unit] raise] {
  {
    items: @list.List([]),
    eval: (tac, vals, ist) => {
      match vals {
        Empty => tac(ist)
        More(_) => abort("Assert_failure: Tacentries.eval_sign")
      }
    },
  }
}

///|
/// [TyIdent (s, sig)]
pub fn[R] Tacentries::ty_ident(s : String, sig : TySig[R]) -> TySig[R] {
  { items: sig.items.prepend(SigIdent(s)), eval: sig.eval, }
}

///|
/// [is_constr_entry a]
fn[A, B, C] tent_is_constr_entry(a : @parsing.TyUserSymbol[A, B, C]) -> Bool {
  match a.sym {
    Uentry(_) => @pretyping.Genarg::genarg_type_eq(a.wit, @tactics.wit_constr)
    _ => false
  }
}

///|
/// [TyArg (a, sig)]
pub fn[A, B, C, R] Tacentries::ty_arg(
  a : @parsing.TyUserSymbol[A, B, C],
  sig : TySig[R],
) -> TySig[(C) -> R] {
  let f = sig.eval
  {
    items: sig.items.prepend(SigArg(a.sym, tent_is_constr_entry(a))),
    eval: (tac, vals, ist) => {
      match vals {
        Empty => abort("Assert_failure: Tacentries.eval_sign")
        More(v, tail=vals) => {
          let v_ = Value::cast(
            @pretyping.Genarg::topwit(@vernac.Egramml::proj_symbol(a)),
            v,
          )
          f(tac(v_), vals, ist)
        }
      }
    },
  }
}

///|
/// [ty_ml]
pub struct TyML {
  priv items : @list.List[TentSigItem]
  /// [eval (TyML (t, tac))]
  priv eval : (@list.List[@pretyping.Val], InterpSign) -> @engine.Tactic[Unit] raise
}

///|
/// [TyML (sig, f)]
pub fn[R] Tacentries::ty_ml(sig : TySig[R], f : R) -> TyML {
  let eval = sig.eval
  { items: sig.items, eval: (vals, ist) => eval(f, vals, ist), }
}

///|
/// [get_identifier i]: workaround for badly-designed generic arguments
/// lacking a closure.
fn tent_get_identifier(i : Int32) -> String {
  "$" + i.to_string()
}

///|
/// [clause_of_sign i sign]
fn tent_clause_of_sign(
  i : Int32,
  sign : @list.List[TentSigItem],
) -> @list.List[GrammarTacticProdItemExpr[Argument]] {
  match sign {
    Empty => @list.List([])
    More(SigIdent(s), tail=sig_) =>
      tent_clause_of_sign(i, sig_).prepend(TacTerm(s))
    More(SigArg(a, _), tail=sig_) => {
      let id = Some(tent_get_identifier(i))
      tent_clause_of_sign(i + 1, sig_).prepend(TacNonTerm(None, (a, id)))
    }
  }
}

///|
/// [clause_of_ty_ml ml]: grammar rule for [add_tactic_notation].
pub fn clause_of_ty_ml(
  ml : TyML,
) -> @list.List[GrammarTacticProdItemExpr[Argument]] {
  tent_clause_of_sign(1, ml.items)
}

///|
/// [eval_of_ty_ml ml args ist]
pub fn eval_of_ty_ml(
  ml : TyML,
  args : @list.List[@pretyping.Val],
  ist : InterpSign,
) -> @engine.Tactic[Unit] raise {
  (ml.eval)(args, ist)
}

///|
/// [only_constr sign]
fn tent_only_constr(sign : @list.List[TentSigItem]) -> Bool {
  match sign {
    Empty => true
    More(SigIdent(_), tail=_) => false
    More(SigArg(_, is_constr), tail=s) =>
      if is_constr {
        tent_only_constr(s)
      } else {
        false
      }
  }
}

///|
/// [mk_sign_vars i sign]
fn tent_mk_sign_vars(
  i : Int32,
  sign : @list.List[TentSigItem],
) -> @list.List[@kernel.Name] {
  match sign {
    Empty => @list.List([])
    More(SigIdent(_), tail=s) => tent_mk_sign_vars(i, s)
    More(SigArg(_), tail=s) =>
      tent_mk_sign_vars(i + 1, s).prepend(Name(tent_get_identifier(i)))
  }
}

///|
/// [dummy_id]
let tent_dummy_id : String = "_"

///|
/// [lift_constr_tac_to_ml_tac vars tac]
fn tent_lift_constr_tac_to_ml_tac(
  vars : @list.List[@kernel.Name],
  tac : MlTactic,
) -> MlTactic {
  (_, ist) => {
    @engine.Goal::enter(gl => {
      let env = gl.env()
      let sigma = gl.sigma()
      let args = []
      for v in vars {
        match v {
          Anonymous => ()
          Name(id) => {
            let c = match ist.lfun.get(id) {
              Some(c) => c
              None => raise @library.NotFound
            }
            let v = Value::of_constr(coerce_to_closed_constr(env, c)) catch {
              e if @lib.Loc::strip(e) is CannotCoerceTo(ty) =>
                error_ltac_variable(tent_dummy_id, Some((env, sigma)), c, ty)
              e => raise e
            }
            args.push(v)
          }
        }
      }
      tac(@list.List(args), ist)
    })
  }
}

///|
/// [Id.of_string name] at initialisation (see the header).
fn tent_init_id_of_string(name : String) -> String {
  tent_id_of_string(name) catch {
    e => abort("Tacentries: " + @lib.string_of_ppcmds(@lib.CErrors::print(e)))
  }
}

///|
/// [tactic_extend plugin name ~level ?warn ?deprecation rules]
pub fn Tacentries::tactic_extend(
  plugin : String,
  name : String,
  level~ : Int32,
  warn? : (@lib.Loc?) -> Unit raise,
  deprecation? : @lib.Deprecation,
  rules : Array[TyML],
) -> Unit {
  let plugin_name = plugin
  let tacname = name
  let ml_tactic_name = { mltac_tactic: tacname, mltac_plugin: plugin_name, }
  match rules {
    [ml_tac] if ml_tac.items is More(SigIdent(name), tail=s) &&
      tent_only_constr(s) => {
      // The extension is only made of a name followed by constr entries: we
      // do not add any grammar nor printing rule and add it as a true Ltac
      // definition.
      let vars = tent_mk_sign_vars(1, s)
      let ml = { mltac_name: ml_tactic_name, mltac_index: 0, }
      let tac : MlTactic = match s {
        Empty => ml_tac.eval
        // Special handling of tactics without arguments: such tactics do
        // not do a Proofview.Goal.nf_enter to compute their arguments. It
        // matters for some whole-prof tactics like [shelve_unifiable].
        _ => tent_lift_constr_tac_to_ml_tac(vars, ml_tac.eval)
      }
      // Arguments are not passed directly to the ML tactic in the TacML
      // node, the ML tactic retrieves its arguments in the [ist]
      // environment instead. This is the rôle of the
      // [lift_constr_tac_to_ml_tac] function.
      let body : GlobTacticExpr = @lib.CAst::make(
        TacFun((vars, @lib.CAst::make(TacML(ml, @list.List([]))))),
      )
      let id = tent_init_id_of_string(name)
      // currently custom warning not handled in this path
      guard warn is None else {
        abort("Assert_failure: Tacentries.tactic_extend")
      }
      let obj = () => tacenv_register_ltac(true, false, deprecation?, id, body)
      register_ml_tactic(ml_tactic_name, [tac])
      @vernac.Mltop::declare_cache_obj_full(
        @vernac.Mltop::interp_only_obj(obj),
        plugin_name,
      )
    }
    _ => {
      let synterp = () => {
        tent_synterp_add_ml_tactic_notation(
          ml_tactic_name,
          level~,
          deprecation?,
          @list.List(rules.map(clause_of_ty_ml)),
        )
      }
      let interp = tent_interp_add_ml_tactic_notation
      register_ml_tactic(warn?, ml_tactic_name, rules.map(r => r.eval))
      @vernac.Mltop::declare_cache_obj_full(
        @vernac.CacheObj::make(synterp~, interp~),
        plugin_name,
      )
    }
  }
}

// ml_tactic_extend -----------------------------------------------------------

///|
/// [(_, 'a) ml_ty_sig]
pub struct MlTySig[R, A] {
  /// [ml_sig_len sign]
  priv len : Int32
  /// [cast_ml sign]
  priv cast : (R, @list.List[@pretyping.Val]) -> A raise
}

///|
/// [MLTyNil]
pub fn[A] Tacentries::ml_ty_nil() -> MlTySig[A, A] {
  {
    len: 0,
    cast: (f, args) => {
      match args {
        Empty => f
        More(_) => @lib.CErrors::anomaly(@lib.str("Arity mismatch"))
      }
    },
  }
}

///|
/// [MLTyArg sign]
pub fn[R, A] Tacentries::ml_ty_arg(
  sign : MlTySig[R, A],
) -> MlTySig[(@pretyping.Val) -> R, A] {
  let cast = sign.cast
  {
    len: 1 + sign.len,
    cast: (f, args) => {
      match args {
        Empty => @lib.CErrors::anomaly(@lib.str("Arity mismatch"))
        More(arg, tail=args) => cast(f(arg), args)
      }
    },
  }
}

///|
/// The names ["arg0"], ["arg1"], ... of the arguments of an ML tactic.
fn tent_ml_arg_names(len : Int32) -> @list.List[String] {
  let ids = []
  for i in 0..<len {
    ids.push("arg" + i.to_string())
  }
  @list.List(ids)
}

///|
/// [ml_tactic_extend ~plugin ~name ~local ?deprecation sign tac]: defines
/// directly an Ltac function without any associated parsing rule.
pub fn[R] ml_tactic_extend(
  plugin~ : String,
  name~ : String,
  local_~ : Bool,
  deprecation? : @lib.Deprecation,
  sign : MlTySig[R, @engine.Tactic[Unit]],
  tac : R,
) -> Unit {
  let cast = sign.cast
  let tac : MlTactic = (args, _) => cast(tac, args)
  let ml_tactic_name = { mltac_tactic: name, mltac_plugin: plugin, }
  let ml = { mltac_name: ml_tactic_name, mltac_index: 0, }
  let len = sign.len
  let args = tent_ml_arg_names(len)
  let vars = args.map(id => @kernel.Name::Name(id))
  let args = args.map(id => {
    (Reference(ArgVar(@lib.CAst::make(id))) : GlobTacticArg)
  })
  let body : GlobTacticExpr = @lib.CAst::make(
    TacFun((vars, @lib.CAst::make(TacML(ml, args)))),
  )
  let id = tent_init_id_of_string(name)
  let obj = () => tacenv_register_ltac(true, local_, deprecation?, id, body)
  register_ml_tactic(ml_tactic_name, [tac])
  @vernac.Mltop::declare_cache_obj_full(
    @vernac.Mltop::interp_only_obj(obj),
    plugin,
  )
}

///|
/// [ml_table]
let tent_ml_table : Map[
  MlTacticName,
  (@list.List[@pretyping.Val]) -> Ftactic[@pretyping.Val] raise,
] = Map([])

///|
/// [ml_ltac_val]
priv struct TentMlLtacVal {
  tacval_tac : MlTacticName
  tacval_var : @list.List[String]
}

///|
/// The witness of [in_tacval]. This is a hack to emulate value-returning
/// ML-implemented tactics in Ltac. We use a dummy generic argument to work
/// around the limitations of the Ltac runtime. Indeed, the TacML node needs
/// to return unit values, since it is considered a "tactic" in the runtime.
/// Changing it to allow arbitrary values would require to toggle this
/// status, and thus to make it a "value" node. This would in turn create
/// too much backwards incompatibility. Instead, we piggy back on the
/// TacGeneric node, which by construction is used to return values.
///
/// The trick is to represent a n-ary application of a ML function as a
/// generic argument. We store in the node the name of the tactic and its
/// arity, while giving canonical names to the bound variables of the
/// closure. This trick is already performed in several external
/// developments for specific calls, we make it here generic. The argument
/// should not be used for other purposes, so we only export the registering
/// functions.
let tent_wit_tacval : @pretyping.GenargType[
  @pretyping.Empty,
  TentMlLtacVal,
  @pretyping.Val,
] = @pretyping.Genarg::create_arg("ltac:val")

///|
fn init_tacentries_part2() -> Unit {
  let wit = tent_wit_tacval
  // No need to internalize this ever
  @interp.register_intern0(wit, (_, _) => {
    abort("Empty.abort: Tacentries.in_tacval")
  })
  @pretyping.Gensubst::register_subst0(wit, (_, v) => v)
  @pretyping.Geninterp::register_val0(
    wit,
    Some(@pretyping.Geninterp::val_any()),
  )
  let interp_fun = (ist : InterpSign, tac : TentMlLtacVal) => {
    // [Id.Map.get] and [MLTacMap.get] are [CMap.get]: [assert false] on a
    // missing key
    let args = []
    for id in tac.tacval_var {
      match ist.lfun.get(id) {
        Some(v) => args.push(v)
        None => abort("Assert_failure: Tacentries.in_tacval (Id.Map.get)")
      }
    }
    let tac = match tent_ml_table.get(tac.tacval_tac) {
      Some(t) => t
      None => abort("Assert_failure: Tacentries.in_tacval (MLTacMap.get)")
    }
    tac(@list.List(args))
  }
  register_interp0(wit, interp_fun)
}

///|
/// [in_tacval v]
fn tent_in_tacval(v : TentMlLtacVal) -> @pretyping.GlobGenericArgument {
  @pretyping.Genarg::in_gen(@pretyping.Genarg::glbwit(tent_wit_tacval), v)
}

///|
/// [ml_val_tactic_extend ~plugin ~name ~local ?deprecation sign tac]: same
/// as [ml_tactic_extend] but the function can return an argument instead.
pub fn[R] ml_val_tactic_extend(
  plugin~ : String,
  name~ : String,
  local_~ : Bool,
  deprecation? : @lib.Deprecation,
  sign : MlTySig[R, Ftactic[@pretyping.Val]],
  tac : R,
) -> Unit {
  let cast = sign.cast
  let tac = (args : @list.List[@pretyping.Val]) => cast(tac, args)
  let ml_tactic_name = { mltac_tactic: name, mltac_plugin: plugin, }
  let len = sign.len
  let vars = tent_ml_arg_names(len)
  let body : GlobTacticArg = TacGeneric(
    None,
    tent_in_tacval({ tacval_tac: ml_tactic_name, tacval_var: vars, }),
  )
  let vars = vars.map(id => @kernel.Name::Name(id))
  let body : GlobTacticExpr = @lib.CAst::make(
    TacFun((vars, @lib.CAst::make(TacArg(body)))),
  )
  let id = tent_init_id_of_string(name)
  let obj = () => tacenv_register_ltac(true, local_, deprecation?, id, body)
  guard !tent_ml_table.contains(ml_tactic_name) else {
    abort("Assert_failure: Tacentries.ml_val_tactic_extend")
  }
  tent_ml_table[ml_tactic_name] = tac
  @vernac.Mltop::declare_cache_obj_full(
    @vernac.Mltop::interp_only_obj(obj),
    plugin,
  )
}

// ARGUMENT EXTEND ------------------------------------------------------------

///|
/// [('a, 'b, 'c) argument_printer]
pub type ArgumentPrinter[A, B, C] = (
  RawExtraGenargPrinter[A],
  GlobExtraGenargPrinter[B],
  ExtraGenargPrinter[C],
)

///|
/// [('a, 'b) argument_intern]: the [intern_fun] of the argument.
pub struct ArgumentIntern[A, B] {
  priv intern : (@interp.GlobSign, A) -> (@interp.GlobSign, B) raise
}

///|
/// [ArgInternFun f]
pub fn[A, B] Tacentries::arg_intern_fun(
  f : (@interp.GlobSign) -> (A) -> (@interp.GlobSign, B) raise,
) -> ArgumentIntern[A, B] {
  { intern: (ist, v) => f(ist)(v), }
}

///|
/// [ArgInternWit wit]
pub fn[A, B, C] Tacentries::arg_intern_wit(
  wit : @pretyping.GenargType[A, B, C],
) -> ArgumentIntern[A, B] {
  {
    intern: (ist, v) => {
      let ans = @pretyping.Genarg::out_gen(
        @pretyping.Genarg::glbwit(wit),
        intern_genarg(
          ist,
          @pretyping.Genarg::in_gen(@pretyping.Genarg::rawwit(wit), v),
        ),
      )
      (ist, ans)
    },
  }
}

///|
/// ['b argument_subst]: the [subst_fun] of the argument.
pub struct ArgumentSubst[B] {
  priv subst : (@kernel.Substitution, B) -> B
}

///|
/// [ArgSubstFun f]
pub fn[B] Tacentries::arg_subst_fun(
  f : (@kernel.Substitution) -> (B) -> B,
) -> ArgumentSubst[B] {
  { subst: (s, v) => f(s)(v), }
}

///|
/// [ArgSubstWit wit]
pub fn[A, B, C] Tacentries::arg_subst_wit(
  wit : @pretyping.GenargType[A, B, C],
) -> ArgumentSubst[B] {
  {
    subst: (s, v) => {
      let gw = @pretyping.Genarg::glbwit(wit)
      // [out_gen] cannot fail on the value [subst_genarg] rebuilt from
      // [in_gen gw v] (same witness); substitutions cannot raise.
      @pretyping.Genarg::out_gen(
        gw,
        subst_genarg(s, @pretyping.Genarg::in_gen(gw, v)),
      ) catch {
        e => abort("Tacentries.arg_subst_wit: " + e.to_string())
      }
    },
  }
}

///|
/// [('b, 'c) argument_interp]: the [interp_fun] of the argument.
pub struct ArgumentInterp[B, C] {
  priv interp : InterpFun[B, C]
}

///|
/// [ArgInterpRet]
pub fn[C] Tacentries::arg_interp_ret() -> ArgumentInterp[C, C] {
  { interp: (_ist, v) => ftactic_return(v), }
}

///|
/// [ArgInterpFun f]
pub fn[B, C] Tacentries::arg_interp_fun(
  f : InterpFun[B, C],
) -> ArgumentInterp[B, C] {
  { interp: f, }
}

///|
/// [ArgInterpWit wit]
pub fn[A, B, C] Tacentries::arg_interp_wit(
  wit : @pretyping.GenargType[A, B, C],
) -> ArgumentInterp[B, C] {
  { interp: (ist, x) => interp_genarg(wit, ist, x), }
}

///|
/// [ArgInterpSimple f]
pub fn[B, C] Tacentries::arg_interp_simple(
  f : (InterpSign) -> (@kernel.Env) -> (@engine.EvarMap) -> (B) -> C raise,
) -> ArgumentInterp[B, C] {
  {
    interp: (ist, v) => {
      ftactic_enter(gl => {
        let env = gl.env()
        let sigma = gl.sigma()
        let v = f(ist)(env)(sigma)(v)
        ftactic_return(v)
      })
    },
  }
}

///|
/// [('a, 'b, 'c) tactic_argument]
pub struct TacticArgument[A, B, C] {
  priv arg_parsing : @vernac.ArgumentRule[A]
  priv arg_tag : @pretyping.ValTag[C]?
  priv arg_intern : ArgumentIntern[A, B]
  priv arg_subst : ArgumentSubst[B]
  priv arg_interp : ArgumentInterp[B, C]
  priv arg_printer : ArgumentPrinter[A, B, C]
}

///|
/// [{ arg_parsing; arg_tag; arg_intern; arg_subst; arg_interp;
/// arg_printer }]
pub fn[A, B, C] Tacentries::tactic_argument(
  arg_parsing~ : @vernac.ArgumentRule[A],
  arg_tag~ : @pretyping.ValTag[C]?,
  arg_intern~ : ArgumentIntern[A, B],
  arg_subst~ : ArgumentSubst[B],
  arg_interp~ : ArgumentInterp[B, C],
  arg_printer~ : ArgumentPrinter[A, B, C],
) -> TacticArgument[A, B, C] {
  { arg_parsing, arg_tag, arg_intern, arg_subst, arg_interp, arg_printer, }
}

///|
/// [argument_extend ~plugin ~name ~ignore_kw arg]: the main entry point for
/// the ARGUMENT EXTEND macro.
pub fn[A : @clib.VoCodec, B : @clib.VoCodec, C] Tacentries::argument_extend(
  plugin~ : String,
  name~ : String,
  ignore_kw~ : Bool,
  arg : TacticArgument[A, B, C],
) -> (@pretyping.GenargType[A, B, C], @parsing.Entry[A]) {
  let wit : @pretyping.GenargType[A, B, C] = @pretyping.Genarg::create_arg(name)
  @interp.register_intern0(wit, arg.arg_intern.intern)
  @pretyping.Gensubst::register_subst0(wit, arg.arg_subst.subst)
  let _tag : @pretyping.ValTag[C] = match arg.arg_tag {
    None => {
      @pretyping.Geninterp::register_val0(wit, None)
      @pretyping.Geninterp::val_tag(@pretyping.Genarg::topwit(wit))
    }
    Some(tag) => {
      @pretyping.Geninterp::register_val0(wit, Some(tag))
      tag
    }
  }
  register_interp0(wit, arg.arg_interp.interp)
  let entry = match arg.arg_parsing {
    ArgAlias(e) => {
      @parsing.Procq::register_grammar(wit, e)
      e
    }
    ArgRules(rules) => {
      let e = @parsing.Procq::create_generic_entry2(
        name,
        @pretyping.Genarg::rawwit(wit),
      )
      let plugin_uid = (plugin, "argextend:" + name)
      ltac_plugin_defer_static(() => {
        @vernac.Egramml::grammar_extend(
          plugin_uid~,
          ignore_kw~,
          e,
          @parsing.Procq::fresh(First, [(None, Some(RightA), rules)]),
        )
      })
      e
    }
  }
  let (rpr, gpr, tpr) = arg.arg_printer
  declare_extra_genarg_pprule(wit, rpr, gpr, tpr)
  ltac_plugin_defer_static(() => {
    create_ltac_quotation(
      plugin~,
      name,
      lv => {
        let (_loc, v) = lv
        TacGeneric(
          Some(name),
          @pretyping.Genarg::in_gen(@pretyping.Genarg::rawwit(wit), v),
        )
      },
      (entry, None),
    )
  })
  (wit, entry)
}
