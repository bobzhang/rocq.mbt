// Port of pretyping/arguments_renaming.ml: renaming of the arguments of
// global references.
//
// Deviations:
// * [Environ.QGlobRef.Map] is a sorted map on [GlobRef] (kernel names are
//   structural, so the canonical ordering coincides with the structural
//   one); the environment argument of [arguments_names] is kept for API
//   fidelity.
// * [arguments_names] returns an option instead of raising [Not_found].
// * The library object is declared at initialisation (top-level [let]).
// * Reserved words: parameter [local] is [local_], [override] is
//   [override_]; the [req] type is [RenameReq].

///|
/// [req]
#derive(Eq, Debug)
pub(all) enum RenameReq {
  ReqLocal
  ReqGlobal
}

///|
let name_table : Ref[
  @sorted_map.SortedMap[@kernel.GlobRef, @list.List[@kernel.Name]],
] = @library.Summary::ref_(name="rename-arguments", @sorted_map.SortedMap::empty())

///|
fn load_rename_args(
  o : (RenameReq, (@kernel.GlobRef, @list.List[@kernel.Name])),
) -> Unit {
  let (_, (r, names)) = o
  name_table.val = name_table.val.insert(r, names)
}

///|
fn subst_rename_args(
  subst : @kernel.Substitution,
  o : (RenameReq, (@kernel.GlobRef, @list.List[@kernel.Name])),
) -> (RenameReq, (@kernel.GlobRef, @list.List[@kernel.Name])) {
  let (_, orig) = o
  let (r, names) = orig
  let r2 = @library.subst_global(subst, r).0
  (ReqLocal, if physical_equal(r, r2) { orig } else { (r2, names) })
}

///|
fn discharge_rename_args(
  req : (RenameReq, (@kernel.GlobRef, @list.List[@kernel.Name])),
) -> (RenameReq, (@kernel.GlobRef, @list.List[@kernel.Name]))? raise {
  match req {
    (ReqGlobal, (c, names)) if !(c is VarRef(_) &&
      @library.Global::is_in_section(c)) =>
      // OCaml: [try ... with Not_found -> Some req]; [section_instance]
      // reports the absence of a section instance as a user error.
      try {
        let inst = @library.Global::section_instance(c)
        let var_names = @list.List(
          inst.map(c => match c {
            Var(id) => @kernel.Name::Name(id)
            _ => abort("Anomaly: destVar: not a variable")
          }),
        )
        Some((ReqGlobal, (c, var_names.concat(names))))
      } catch {
        _ => Some(req)
      }
    _ => None
  }
}

///|
let in_rename_args : ((RenameReq, (@kernel.GlobRef, @list.List[@kernel.Name]))) -> @clib.Dyn = @library.declare_object({
  ..@library.default_object("RENAME-ARGUMENTS"),
  load_function: (_, o) => load_rename_args(o),
  cache_function: o => load_rename_args(o),
  classify_function: o => match o.0 {
    ReqLocal => Dispose
    ReqGlobal => Substitute
  },
  subst_function: subst_rename_args,
  discharge_function: discharge_rename_args,
})

///|
/// [rename_arguments local r names]
pub fn rename_arguments(
  local_ : Bool,
  r : @kernel.GlobRef,
  names : @list.List[@kernel.Name],
) -> Unit raise {
  match r {
    VarRef(id) =>
      @lib.user_err(
        @lib.str("Arguments of section variables such as ") +
        @lib.str(id) +
        @lib.str(" may not be renamed."),
      )
    _ => ()
  }
  let req = if local_ { ReqLocal } else { ReqGlobal }
  @library.Lib::add_leaf(in_rename_args((req, (r, names))))
}

///|
/// [arguments_names env r]: [None] stands for OCaml's [Not_found].
pub fn arguments_names(
  _env : @kernel.Env,
  r : @kernel.GlobRef,
) -> @list.List[@kernel.Name]? {
  name_table.val.get(r)
}

///|
/// [rename_type env ty ref]
pub fn rename_type(
  env : @kernel.Env,
  ty : @kernel.Constr,
  ref_ : @kernel.GlobRef,
) -> @kernel.Constr {
  let name_override_ = (old : @kernel.BinderAnnot, override_ : @kernel.Name) => match
    override_ {
    Name(_) => { ..old, name: override_ }
    Anonymous => old
  }
  fn rename_type_aux(
    c : @kernel.Constr,
    renamings : @list.List[@kernel.Name],
  ) -> @kernel.Constr {
    match renamings {
      Empty => c
      More(rename, tail=rest) =>
        match c {
          Prod(old, s, t) =>
            Prod(name_override_(old, rename), s, rename_type_aux(t, rest))
          LetIn(old, s, b, t) => LetIn(old, s, b, rename_type_aux(t, renamings))
          Cast(t, _, _) => rename_type_aux(t, renamings)
          _ => c
        }
    }
  }

  match arguments_names(env, ref_) {
    Some(names) => rename_type_aux(ty, names)
    None => ty
  }
}

///|
/// [rename_typing env c]
pub fn rename_typing(
  env : @kernel.Env,
  c : @kernel.Constr,
) -> @kernel.Judgment raise {
  let j = @kernel.infer(env, c)
  match c {
    Const(c, _) => { ..j, uj_type: rename_type(env, j.uj_type, ConstRef(c)) }
    Ind(i, _) => { ..j, uj_type: rename_type(env, j.uj_type, IndRef(i)) }
    Construct(k, _) =>
      { ..j, uj_type: rename_type(env, j.uj_type, ConstructRef(k)) }
    _ => j
  }
}

///|
/// Register the summary and the library object at initialisation.
fn init {
  ignore(name_table)
  ignore(in_rename_args)
}
