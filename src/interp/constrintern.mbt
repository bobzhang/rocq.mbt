// Port of interp/constrintern.ml: globalization of concrete terms
// (constr_expr -> glob_constr) and their interpretation (-> EConstr).
//
// Split in constrintern.mbt (types, errors, scopes, binders),
// constrintern_part2.mbt (notations and abbreviations, variables and
// references, sorts and universe instances), constrintern_part3.mbt (cases
// patterns), constrintern_part4.mbt (application, the [Interner] and the
// main loop) and constrintern_part5.mbt (public entry points:
// internalization, interpretation, contexts, universe declarations).
//
// Deviations:
// * [var_internalization_type] is [Dumpglob.ref_type], i.e. [RefType]
//   (alias [VarInternalizationType]) with constructors [RefInductive],
//   [RefRecursive], [RefMethod], [RefVariable].
// * Types: [var_internalization_data] is [VarInternalizationData],
//   [internalization_env] is [InternalizationEnv], [ltac_sign] is
//   [LtacSign], [intern_env] is [InternEnv] (fields private to the
//   package, as the OCaml type is abstract), [Interner.t] is [Interner]
//   and ['a Interner.fn] is [InternerFn[A]] (OCaml's [?loc] is an explicit
//   [@lib.Loc?] argument). [Interner.eval] is [Interner::eval] and the
//   OCaml value [default] is [default_interner]. The field [ref] of
//   [Interner.t] is [ref_]. The private types [local_univs],
//   [abstraction_kind], [pattern_intern_env], [binder_action],
//   ['a raw_cases_pattern_expr], [alias] and [global_reference_test] are
//   [CintLocalUnivs], [CintAbstractionKind], [CintPatternInternEnv],
//   [CintBinderAction], [CintRawPat] (= DAst of [CintRCPat]), [CintAlias]
//   and [CintGlobalReferenceTest]; constructors keep their OCaml names.
// * Errors: the type [internalization_error] is
//   [InternalizationErrorKind] and the exception [InternalizationError] is
//   the suberror [InternalizationError(InternalizationErrorKind)]; its
//   printer is registered at initialisation ([fn init]). An error raised
//   while printing it (e.g. [Nametab.shortest_qualid_of_global] failing)
//   is rendered as "<in exception printer>: ..." (as [CErrors.print_gen]).
//   Errors with a location are wrapped by [Loc::raise_with_loc] (in
//   [@lib.LocatedError]); the handler of [intern_ind_pattern] looks through
//   it. [Anomaly] / [assert false] / [Option.get] on [None] are [abort].
// * [Not_found]: OCaml's [Not_found] is [@library.NotFound] everywhere it
//   is raised and caught by this module (the [test_kind] functions,
//   [intern_var], [intern_qualid], [intern_qualid_for_pattern],
//   [get_term] / [get_pattern] / [get_binder] / [get_binders] /
//   [get_list], [List.extract_first], [Structure.projection_nparams]
//   returning [None], ...), and every [try ... with Not_found] is a
//   [catch { @library.NotFound => ... }] around exactly the same code (so a
//   [NotFound] raised deeper in the protected code is caught, as in OCaml).
//   Pure map lookups whose [Not_found] is handled locally are [Option]s.
//   [Evd.universe_of_name] returns an [Option] in the engine port.
// * The forward reference [intern_cases_pattern_fwd] is a direct call
//   (top-level functions may be mutually recursive).
// * The mutually recursive local functions of [instantiate_notation_constr]
//   ([aux], [aux_letin]) and [drop_notations_pattern] ([in_pat],
//   [in_patargs], [in_not], [drop_abbrev], [rcp_of_glob], ...) are
//   top-level [cint_inst_*] / [cint_dnp_*] functions sharing a private
//   context record.
// * Evaluation order: OCaml evaluates the arguments of constructors and
//   tuples right to left; this is followed where internalization has side
//   effects ([intern_impargs] internalizes the rest of the arguments before
//   the current one, [if_] and [array] internalize their last components
//   first). [Id.Set.fold] in [cases] follows the order of MoonBit's
//   [SortedSet] of strings (which differs from OCaml's string order); this
//   only affects the numbering of the uids dumped for coqdoc.
// * Options: "Asymmetric Patterns" and the deprecated "Asymmetric Patterns
//   No Implicits" are declared at initialisation (top-level [let]s);
//   warnings "inconsistent-scopes", "shadowed-implicit-name",
//   "unexpected-implicit-declaration" and "nonprimitive-projection-syntax"
//   are created at initialisation.
// * [NewProfile.profile] around [internalize] is dropped.
// * Optional arguments come last (PORTING.md), e.g.
//   [intern_gen(kind, env, sigma, c, self?, impls?, strict_check?,
//   pattern_mode?, ltacvars?)].
// * [Sorts.ElimConstraint.t] is the kernel struct [@kernel.ElimConstraint]
//   ({left, right}; the only kind is [ElimTo]); [QGraph.explain_elimination_error]
//   is not in the kernel port and is the private [cint_explain_elimination_error].
// * [Gramlib.Grammar.ParseError] cannot be constructed outside src/gramlib
//   (its constructor is read-only): [glob_local_binder_of_extended] raises
//   the private [CintParseError] with the same message (printer registered
//   at initialisation).
// * [interp_context_evars] returns the declarations as a
//   [@kernel.RelContext] (most recent first) and
//   [interp_named_context_evars] as a [List[@kernel.NamedDecl]]; the
//   variance entry of [interp_cumul_univ_decl_opt] is
//   [Array[@kernel.Variance?]].
// * [CErrors.user_err ~info] in [interp_univ_constraints] /
//   [interp_elim_constraints] drops the exception info. The kernel port's
//   [QualityInconsistency] carries no explanation, so only the inconsistent
//   constraint is printed for it.
// * Not present upstream (this version of constrintern.ml): there is no
//   [interp_constr_judgment_evars], no [interp_sort_name] and no
//   [intern_uninstantiated_constr_pattern] ([intern_constr_pattern]
//   returns the uninstantiated pattern). [interp_known_level] (not in the
//   .mli) is public for the vernac layer.

///|
/// [parsing_explicit]: when true, interpret application arguments as if
/// all implicit arguments were made explicit (set while parsing patterns
/// with "@").
pub let parsing_explicit : Ref[Bool] = Ref(false)

///|
let cint_asymmetric_patterns : @library.Getter[Bool] = @library.declare_bool_option_and_ref(
  key=["Asymmetric", "Patterns"],
  value=false,
) catch {
  e =>
    abort(
      "Constrintern: cannot declare option: " +
      @lib.string_of_ppcmds(@lib.CErrors::print(e)),
    )
}

///|
/// [get_asymmetric_patterns] (option "Asymmetric Patterns").
pub fn get_asymmetric_patterns() -> Bool {
  (cint_asymmetric_patterns.get)()
}

///|
let cint_asymmetric_patterns_no_implicits : @library.Getter[Bool] = @library.declare_bool_option_and_ref(
  depr=@lib.Deprecation::make(since="9.3"),
  key=["Asymmetric", "Patterns", "No", "Implicits"],
  value=false,
) catch {
  e =>
    abort(
      "Constrintern: cannot declare option: " +
      @lib.string_of_ppcmds(@lib.CErrors::print(e)),
    )
}

///|
/// [get_asymmetric_patterns_no_implicits] (deprecated option "Asymmetric
/// Patterns No Implicits").
pub fn get_asymmetric_patterns_no_implicits() -> Bool {
  (cint_asymmetric_patterns_no_implicits.get)()
}

// ---------------------------------------------------------------------------
// List utilities (CList)

///|
/// [List.chop n l]; [None] for OCaml's [Failure].
fn[A] cint_chop(n : Int, l : @list.List[A]) -> (@list.List[A], @list.List[A])? {
  let acc = []
  let mut l = l
  for _ in 0..<n {
    match l {
      More(x, tail~) => {
        acc.push(x)
        l = tail
      }
      Empty => return None
    }
  }
  Some((@list.List(acc), l))
}

///|
/// [List.skipn n l]; [None] for OCaml's [Failure].
fn[A] cint_skipn(n : Int, l : @list.List[A]) -> @list.List[A]? {
  let mut l = l
  for _ in 0..<n {
    match l {
      More(_, tail~) => l = tail
      Empty => return None
    }
  }
  Some(l)
}

///|
/// [List.skipn_at_best n l]
fn[A] cint_skipn_at_best(n : Int, l : @list.List[A]) -> @list.List[A] {
  if n <= 0 {
    l
  } else {
    match l {
      Empty => @list.List([])
      More(_, tail~) => cint_skipn_at_best(n - 1, tail)
    }
  }
}

///|
/// [List.hd]; [Failure "hd"] is an anomaly.
fn[A] cint_hd(l : @list.List[A]) -> A {
  match l {
    More(x, tail=_) => x
    Empty => abort("Constrintern: List.hd")
  }
}

///|
/// [List.tl]
fn[A] cint_tl(l : @list.List[A]) -> @list.List[A] {
  match l {
    More(_, tail~) => tail
    Empty => abort("Constrintern: List.tl")
  }
}

///|
/// [List.last]
fn[A] cint_last(l : @list.List[A]) -> A {
  match l.last() {
    Some(x) => x
    None => abort("Constrintern: List.last")
  }
}

///|
/// [List.sep_last]: the last element and the list of the others.
fn[A] cint_sep_last(l : @list.List[A]) -> (A, @list.List[A]) {
  match l.rev() {
    More(x, tail~) => (x, tail.rev())
    Empty => abort("Constrintern: List.sep_last")
  }
}

///|
/// [List.count]
fn[A] cint_count(p : (A) -> Bool, l : @list.List[A]) -> Int {
  l.fold(init=0, (n, x) => if p(x) { n + 1 } else { n })
}

///|
/// [List.mem_f]
fn[A] cint_mem_f(eq : (A, A) -> Bool, x : A, l : @list.List[A]) -> Bool {
  l.any(y => eq(x, y))
}

///|
/// [List.add_set eq x l]: adds [x] in front of [l] if not present.
fn[A] cint_add_set(
  eq : (A, A) -> Bool,
  x : A,
  l : @list.List[A],
) -> @list.List[A] {
  if cint_mem_f(eq, x, l) {
    l
  } else {
    l.prepend(x)
  }
}

///|
/// [List.duplicates eq l]
fn[A] cint_duplicates(eq : (A, A) -> Bool, l : @list.List[A]) -> @list.List[A] {
  match l {
    Empty => @list.List([])
    More(x, tail~) => {
      let l2 = cint_duplicates(eq, tail)
      if cint_mem_f(eq, x, tail) {
        cint_add_set(eq, x, l2)
      } else {
        l2
      }
    }
  }
}

///|
/// [List.subtract eq l1 l2]
fn[A] cint_subtract(
  eq : (A, A) -> Bool,
  l1 : @list.List[A],
  l2 : @list.List[A],
) -> @list.List[A] {
  if l2.is_empty() {
    l1
  } else {
    l1.filter(x => !cint_mem_f(eq, x, l2))
  }
}

///|
/// [List.eq_set eq l1 l2]
fn[A] cint_eq_set(
  eq : (A, A) -> Bool,
  l1 : @list.List[A],
  l2 : @list.List[A],
) -> Bool {
  l1.all(x => cint_mem_f(eq, x, l2)) && l2.all(x => cint_mem_f(eq, x, l1))
}

///|
/// [List.extract_first p l]: raises [NotFound] (OCaml's [Not_found]).
fn[A] cint_extract_first(
  p : (A) -> Bool,
  l : @list.List[A],
) -> (@list.List[A], A) raise @library.NotFound {
  let before = []
  let mut l = l
  while true {
    match l {
      Empty => raise @library.NotFound
      More(x, tail~) =>
        if p(x) {
          let mut res = tail
          for i = before.length() - 1; i >= 0; i = i - 1 {
            res = res.prepend(before[i])
          }
          return (res, x)
        } else {
          before.push(x)
          l = tail
        }
    }
  }
  abort("unreachable")
}

///|
/// [String.capitalize_ascii]
fn cint_capitalize_ascii(s : String) -> String {
  let chars = s.to_array()
  if chars.length() > 0 && chars[0] >= 'a' && chars[0] <= 'z' {
    chars[0] = Int::unsafe_to_char(chars[0].to_int() - 32)
    String::from_array(chars)
  } else {
    s
  }
}

// ---------------------------------------------------------------------------
// Internalization data of variables

///|
/// [var_uid]: a unique id for coqdoc links.
let cint_var_uid_count : Ref[Int] = Ref(0)

///|
/// The counter of [var_uid] (not upstream: for the in-process compilation
/// of dependencies, which restores it, as the dependency is compiled by
/// another process upstream; see src/toplevel/ccompile.mbt).
pub fn var_uid_counter_get() -> Int {
  cint_var_uid_count.val
}

///|
/// Reset the counter of [var_uid] (see [var_uid_counter_get]).
pub fn var_uid_counter_set(n : Int) -> Unit {
  cint_var_uid_count.val = n
}

///|
fn cint_var_uid(id : String) -> String {
  cint_var_uid_count.val += 1
  id + ":" + cint_var_uid_count.val.to_string()
}

///|
/// [var_internalization_data]: this collects relevant information for
/// interning local variables: their coqdoc kind (a recursive call in a
/// inductive, fixpoint of class; or a bound variable), their implicit
/// arguments, their argument scopes, and a unique id for coqdoc links.
pub struct VarInternalizationData {
  /// type of the "free" variable, for coqdoc, e.g. while typing the
  /// constructor of JMeq, "JMeq" behaves as a variable of type Inductive
  var_intern_typ : RefType
  /// signature of impargs of the variable
  var_impls : @list.List[ImplicitStatus]
  /// subscopes of the args of the variable
  var_scopes : @list.List[Subscopes]
  /// unique ID for coqdoc links
  var_uid : String
}

///|
fn cint_make_var_data(
  var_intern_typ : RefType,
  var_impls : @list.List[ImplicitStatus],
  var_scopes : @list.List[Subscopes],
  var_uid : String,
) -> VarInternalizationData {
  { var_intern_typ, var_impls, var_scopes, var_uid }
}

///|
/// [internalization_env]: a map of free variables to their implicit
/// arguments and scopes.
pub type InternalizationEnv = @sorted_map.SortedMap[
  String,
  VarInternalizationData,
]

///|
/// [ltac_sign]
pub(all) struct LtacSign {
  /// Variables of Ltac which may be bound to a term
  ltac_vars : @sorted_set.SortedSet[String]
  /// Other variables of Ltac
  ltac_bound : @sorted_set.SortedSet[String]
  /// Arbitrary payload
  ltac_extra : Store
}

// ---------------------------------------------------------------------------
// Internalization errors

///|
/// [internalization_error]
pub(all) enum InternalizationErrorKind {
  VariableCapture(String, String)
  IllegalMetavariable
  NotAConstructor(@library.Qualid)
  UnboundFixName(Bool, String)
  NonLinearPattern(String)
  BadPatternsNumber(Int, Int)
  NotAProjection(@library.Qualid)
  ProjectionsOfDifferentRecords(@pretyping.Structure, @pretyping.Structure)
}

///|
/// [exception InternalizationError of internalization_error]
pub(all) suberror InternalizationError {
  InternalizationError(InternalizationErrorKind)
}

///|
fn cint_explain_variable_capture(id : String, id2 : String) -> @lib.Pp {
  @lib.str(id) +
  @lib.str(" is dependent in the type of ") +
  @lib.str(id2) +
  @lib.strbrk(": cannot interpret both of them with the same type")
}

///|
fn cint_explain_illegal_metavariable() -> @lib.Pp {
  @lib.str("Metavariables allowed only in patterns")
}

///|
fn cint_explain_not_a_constructor(qid : @library.Qualid) -> @lib.Pp {
  @lib.str("Unknown constructor: ") + @library.pr_qualid(qid)
}

///|
fn cint_explain_unbound_fix_name(is_cofix : Bool, id : String) -> @lib.Pp {
  @lib.str("The name") +
  @lib.spc() +
  @lib.str(id) +
  @lib.spc() +
  @lib.str("is not bound in the corresponding") +
  @lib.spc() +
  @lib.str(if is_cofix { "co" } else { "" }) +
  @lib.str("fixpoint definition")
}

///|
fn cint_explain_non_linear_pattern(id : String) -> @lib.Pp {
  @lib.str("The variable ") +
  @lib.str(id) +
  @lib.str(" is bound several times in pattern")
}

///|
fn cint_explain_bad_patterns_number(n1 : Int, n2 : Int) -> @lib.Pp {
  @lib.str("Expecting ") +
  @lib.int(n1) +
  @lib.str(@clib.CString::plural(n1, " pattern")) +
  @lib.str(" but found ") +
  @lib.int(n2)
}

///|
/// [inductive_of_record]
fn cint_inductive_of_record(
  s : @pretyping.Structure,
) -> @library.Qualid raise @library.NotFound {
  let inductive = @kernel.GlobRef::IndRef(s.name)
  @library.Nametab::shortest_qualid_of_global(
    @sorted_set.SortedSet::empty(),
    inductive,
  )
}

///|
fn cint_explain_field_not_a_projection(field_id : @library.Qualid) -> @lib.Pp {
  @library.pr_qualid(field_id) + @lib.str(": Not a projection")
}

///|
fn cint_explain_projections_of_diff_records(
  record1 : @pretyping.Structure,
  record2 : @pretyping.Structure,
) -> @lib.Pp raise @library.NotFound {
  let inductive1_id = cint_inductive_of_record(record1)
  let inductive2_id = cint_inductive_of_record(record2)
  @lib.str("This record contains fields of both ") +
  @library.pr_qualid(inductive1_id) +
  @lib.str(" and ") +
  @library.pr_qualid(inductive2_id)
}

///|
/// [explain_internalization_error]
fn cint_explain_internalization_error(
  e : InternalizationErrorKind,
) -> @lib.Pp raise @library.NotFound {
  let pp = match e {
    VariableCapture(id, id2) => cint_explain_variable_capture(id, id2)
    IllegalMetavariable => cint_explain_illegal_metavariable()
    NotAConstructor(ref_) => cint_explain_not_a_constructor(ref_)
    UnboundFixName(iscofix, id) => cint_explain_unbound_fix_name(iscofix, id)
    NonLinearPattern(id) => cint_explain_non_linear_pattern(id)
    BadPatternsNumber(n1, n2) => cint_explain_bad_patterns_number(n1, n2)
    NotAProjection(field_id) => cint_explain_field_not_a_projection(field_id)
    ProjectionsOfDifferentRecords(inductive1_id, inductive2_id) =>
      cint_explain_projections_of_diff_records(inductive1_id, inductive2_id)
  }
  pp + @lib.str(".")
}

///|
fn init_constrintern_1() -> Unit {
  @lib.CErrors::register_handler(e => match e {
    InternalizationError(e) => {
      let pp = cint_explain_internalization_error(e) catch {
        e2 =>
          return Some(
            @lib.str("<in exception printer>:") +
            @lib.spc() +
            @lib.CErrors::print(e2),
          )
      }
      Some(pp)
    }
    _ => None
  })
}

///|
/// [Gramlib.Grammar.ParseError] (whose constructor is read-only outside
/// src/gramlib): raised by [glob_local_binder_of_extended].
priv suberror CintParseError {
  CintParseError(String)
}

///|
fn init_constrintern_2() -> Unit {
  @lib.CErrors::register_handler(e => match e {
    CintParseError(s) => Some(@lib.str(s))
    _ => None
  })
}

///|
fn[T] cint_error_bad_inductive_type(loc : @lib.Loc?) -> T raise {
  @lib.user_err(
    loc?,
    @lib.str("This should be an inductive type applied to patterns."),
  )
}

///|
fn[T] cint_error_parameter_not_implicit(loc : @lib.Loc?) -> T raise {
  @lib.user_err(
    loc?,
    @lib.str("The parameters do not bind in patterns;") +
    @lib.spc() +
    @lib.str("they must be replaced by '_'."),
  )
}

///|
fn[T] cint_error_ldots_var(loc : @lib.Loc?) -> T raise {
  @lib.user_err(
    loc?,
    @lib.str("Special token ") +
    @lib.str(ldots_var) +
    @lib.str(" is for use in the Notation command."),
  )
}

// ---------------------------------------------------------------------------
// Pre-computing the implicit arguments and arguments scopes needed for
// interpretation

///|
/// [empty_internalization_env]
pub let empty_internalization_env : InternalizationEnv = @sorted_map.SortedMap::empty()

///|
/// [compute_internalization_data env sigma ?silent id ty typ impl]
pub fn compute_internalization_data(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  id : String,
  ty : RefType,
  typ : @kernel.Constr,
  impl_ : ManualImplicits,
  silent? : Bool,
) -> VarInternalizationData raise {
  let impl_ = match silent {
    Some(silent) =>
      compute_implicits_with_manual(
        env,
        sigma,
        typ,
        is_implicit_args(),
        impl_,
        silent~,
      )
    None =>
      compute_implicits_with_manual(env, sigma, typ, is_implicit_args(), impl_)
  }
  cint_make_var_data(
    ty,
    impl_,
    compute_arguments_scope(env, sigma, typ),
    cint_var_uid(id),
  )
}

///|
/// [compute_internalization_env env sigma ?impls ?force ty names typs
/// impls]
pub fn compute_internalization_env(
  env : @kernel.Env,
  sigma : @engine.EvarMap,
  ty : RefType,
  names : @list.List[String],
  typs : @list.List[@kernel.Constr],
  impls_l : @list.List[ManualImplicits],
  impls? : InternalizationEnv = empty_internalization_env,
  force? : @list.List[@sorted_set.SortedSet[String]],
) -> InternalizationEnv raise {
  let force = match force {
    None => names.map(_ => @sorted_set.SortedSet::empty())
    Some(l) => l
  }
  let f = (force_ids : @sorted_set.SortedSet[String], impl_ : ImplicitStatusInfo) => {
    match impl_.impl_pos.0 {
      Name(id) if force_ids.contains(id) => { ..impl_, impl_force: false }
      _ => impl_
    }
  }
  let n = names.length()
  if force.length() != n || typs.length() != n || impls_l.length() != n {
    abort("Constrintern.compute_internalization_env: List.fold_left4")
  }
  let names = names.to_array()
  let force = force.to_array()
  let typs = typs.to_array()
  let impls_l = impls_l.to_array()
  let mut map = impls
  for i in 0..<n {
    let id = names[i]
    let var_info = compute_internalization_data(
      env,
      sigma,
      id,
      ty,
      typs[i],
      impls_l[i],
    )
    let impls = var_info.var_impls.map(o => o.map(x => f(force[i], x)))
    map = map.insert(id, { ..var_info, var_impls: impls })
  }
  map
}

///|
/// [implicits_of_decl_in_internalization_env id int_env]: raises
/// [NotFound] if [id] is not in [int_env].
pub fn implicits_of_decl_in_internalization_env(
  id : String,
  int_env : InternalizationEnv,
) -> @list.List[ImplicitStatus] raise @library.NotFound {
  match int_env.get(id) {
    Some({ var_impls: impls, .. }) => impls
    None => raise @library.NotFound
  }
}

///|
/// [local_univs]
priv struct CintLocalUnivs {
  bound : @engine.UniverseBinders
  unb_univs : Bool
}

///|
fn cint_empty_local_univs() -> CintLocalUnivs {
  { bound: @engine.empty_binders, unb_univs: false }
}

///|
/// [abstraction_kind]
#derive(Eq)
priv enum CintAbstractionKind {
  AbsLambda
  AbsPi
}

///|
/// [intern_env]
pub struct InternEnv {
  priv ids : @sorted_set.SortedSet[String]
  priv pattern_mode : Bool
  /// None = not passed via ltac yet: works as "true" unless when
  /// interpreting ltac:() in which case we assume the default Ltac value,
  /// that is "false"
  priv strict_check : Bool?
  priv local_univs : CintLocalUnivs
  priv scopes : Subscopes
  priv impls : InternalizationEnv
  /// None = unknown
  priv binder_block_names : Option[Option[CintAbstractionKind]]
  /// subset of ids that are notation variables
  priv ntn_binding_ids : @sorted_set.SortedSet[String]
  /// for notations, tell that the current subterm is a constr even in
  /// notations for patterns
  priv only_in_constr : Bool
}

///|
/// [pattern_intern_env]
priv struct CintPatternInternEnv {
  pat_scopes : Subscopes
  /// ids = Some means accept local variables; this is useful for terms as
  /// patterns parsed as patterns in notations
  pat_ids : @sorted_set.SortedSet[String]?
}

///|
/// Notation variables being interpreted (OCaml's [ntnvar_status Id.Map.t]).
type CintNtnVars = @sorted_map.SortedMap[String, NtnvarStatus]

// ---------------------------------------------------------------------------
// Remembering the parsing scope of variables in notations

///|
/// [intern_subscopes]
pub fn intern_subscopes(intenv : InternEnv) -> Subscopes {
  intenv.scopes
}

///|
/// [make_current_scope]: simplify scope stacks like %a%b%_a to %a%b.
fn cint_make_current_scope(scopes : Subscopes) -> Subscopes {
  let le = (dk : ScopeDelimiter, dk2 : ScopeDelimiter) => match (dk.0, dk2.0) {
    (DelimUnboundedScope, DelimOnlyTmpScope) => false
    _ => dk.1 == dk2.1
  }
  let aux = (r : Subscopes, dk : ScopeDelimiter) => if r.any(x => le(dk, x)) {
    r
  } else {
    r.prepend(dk)
  }
  scopes.fold(init=@list.List([]), aux).rev()
}

///|
fn cint_pr_scope_stack(begin_of_sentence : Bool, l : Subscopes) -> @lib.Pp {
  let bstr = (x : String) => if begin_of_sentence {
    @lib.str(cint_capitalize_ascii(x))
  } else {
    @lib.str(x)
  }
  match l {
    Empty => bstr("the empty scope stack")
    More(a, tail=Empty) => bstr("scope ") + pr_scope_delimiter(a)
    l => bstr("scope stack ") + @lib.prlist(pr_scope_delimiter, l)
  }
}

///|
let cint_warn_inconsistent_scope : @lib.WarnMsg[(String, Subscopes, Subscopes)] = @lib.CWarnings::create(
  name="inconsistent-scopes",
  category=@lib.CoreCategories::syntax(),
  p => {
    let (id, scopes1, scopes2) = p
    @lib.str("Argument ") +
    @lib.str(id) +
    @lib.strbrk(" was previously inferred to be in ") +
    cint_pr_scope_stack(false, scopes1) +
    @lib.strbrk(" but is here used in ") +
    cint_pr_scope_stack(false, scopes2) +
    @lib.strbrk(". ") +
    cint_pr_scope_stack(true, scopes1) +
    @lib.strbrk(" will be used at parsing time unless you override it by") +
    @lib.strbrk(" annotating the argument with an explicit scope of choice.")
  },
)

///|
fn[T] cint_error_expect_binder_notation_type(
  loc : @lib.Loc?,
  id : String,
) -> T raise {
  @lib.user_err(
    loc?,
    @lib.str(id) +
    @lib.str(" is expected to occur in binding position in the right-hand side."),
  )
}

///|
/// [set_notation_var_scope ?loc id env ntnvars]
fn cint_set_notation_var_scope(
  loc : @lib.Loc?,
  id : String,
  env : InternEnv,
  ntnvars : CintNtnVars,
) -> Unit raise {
  match ntnvars.get(id) {
    // Not in a notation
    None => ()
    Some(status) =>
      match status.ntnvar_typ {
        NtnInternTypeOnlyBinder =>
          cint_error_expect_binder_notation_type(loc, id)
        NtnInternTypeAny(principal) => {
          let scopes = cint_make_current_scope(env.scopes)
          match status.ntnvar_scopes {
            None => status.ntnvar_scopes = Some(scopes)
            Some(scopes2) =>
              if principal is None && !subscopes_eq(scopes2, scopes) {
                cint_warn_inconsistent_scope.warn((id, scopes2, scopes), loc?)
              }
          }
          match status.ntnvar_binding_ids {
            None => status.ntnvar_binding_ids = Some(env.ntn_binding_ids)
            Some(ntnbinders2) =>
              status.ntnvar_binding_ids = Some(
                env.ntn_binding_ids.intersection(ntnbinders2),
              )
          }
          match status.ntnvar_used {
            Empty => () // not recording if notation var is used
            More(true, tail=_) => () // already marked used
            More(false, tail=rest) => status.ntnvar_used = rest.prepend(true)
          }
          status.ntnvar_is_only_in_constr = status.ntnvar_is_only_in_constr ||
            env.only_in_constr
        }
      }
  }
}

///|
/// [set_var_is_binder ?loc id ntnvars]
fn cint_set_var_is_binder(id : String, ntnvars : CintNtnVars) -> Unit {
  match ntnvars.get(id) {
    Some(status) => status.ntnvar_used_as_binder = true
    // Not in a notation
    None => ()
  }
}

///|
fn cint_set_only_in_constr(env : InternEnv) -> InternEnv {
  { ..env, only_in_constr: true }
}

///|
fn cint_reset_tmp_scope(env : InternEnv) -> InternEnv {
  { ..env, scopes: subscopes_unbounded(env.scopes) }
}

///|
fn cint_set_env_scopes(env : InternEnv, subscopes : Subscopes) -> InternEnv {
  { ..env, scopes: subscopes.concat(env.scopes) }
}

///|
fn cint_set_type_scope(env : InternEnv) -> InternEnv {
  cint_set_env_scopes(env, subscopes_mk_tmp(current_type_scope_names()))
}

///|
fn cint_env_for_pattern(env : InternEnv) -> CintPatternInternEnv {
  { pat_scopes: env.scopes, pat_ids: Some(env.ids) }
}

///|
fn cint_mk_gprod(
  loc : @lib.Loc?,
  b : (@kernel.Name, @pretyping.BindingKind, @pretyping.GlobConstr),
  body : @pretyping.GlobConstr,
) -> @pretyping.GlobConstr {
  let (na, bk, t) = b
  @lib.DAst::make(GProd(na, None, bk, t, body), loc?)
}

///|
fn cint_mk_glambda(
  loc : @lib.Loc?,
  b : (@kernel.Name, @pretyping.BindingKind, @pretyping.GlobConstr),
  body : @pretyping.GlobConstr,
) -> @pretyping.GlobConstr {
  let (na, bk, t) = b
  @lib.DAst::make(GLambda(na, None, bk, t, body), loc?)
}

// ---------------------------------------------------------------------------
// Utilities for binders

///|
let cint_warn_shadowed_implicit_name : @lib.WarnMsg[@kernel.Name] = @lib.CWarnings::create(
  name="shadowed-implicit-name",
  category=@lib.CoreCategories::syntax(),
  _ => @lib.str(
    "Making shadowed name of implicit argument accessible by position.",
  ),
)

///|
fn cint_exists_name(
  na : @kernel.Name,
  l : @list.List[ImplicitStatus],
) -> Bool {
  match na {
    Name(id) =>
      l.any(x => match x {
        Some({ impl_pos: (Name(id2), _, _), .. }) => id == id2
        _ => false
      })
    _ => false
  }
}

///|
fn cint_build_impls(
  loc : @lib.Loc?,
  n : Int,
  bk : @pretyping.BindingKind,
  na : @kernel.Name,
  acc : @list.List[ImplicitStatus],
) -> @list.List[ImplicitStatus] raise {
  let impl_status = (max : Bool) => {
    let na = if cint_exists_name(na, acc) {
      cint_warn_shadowed_implicit_name.warn(na, loc?)
      @kernel.Name::Anonymous
    } else {
      na
    }
    Some({
      impl_pos: (na, n, None), // TODO, enhancement: compute dependency
      impl_expl: Manual,
      impl_max: max,
      impl_force: true,
    })
  }
  match bk {
    NonMaxImplicit => acc.prepend(impl_status(false))
    MaxImplicit => acc.prepend(impl_status(true))
    Explicit => acc.prepend(None)
  }
}

///|
/// [impls_binder_list n bl]
fn cint_impls_binder_list(
  n : Int,
  bl : @list.List[@pretyping.GlobDecl],
) -> (Int, @list.List[ImplicitStatus]) raise {
  let mut acc = @list.List([])
  let mut n = n
  for b in bl {
    let (na, _, bk, body, _) = b
    if body is None {
      acc = cint_build_impls(None, n, bk, na, acc)
      n = n + 1
    }
  }
  (n, acc)
}

///|
/// [impls_type_list n ?args c]
fn cint_impls_type_list(
  n : Int,
  c : @pretyping.GlobConstr,
  args? : @list.List[ImplicitStatus] = @list.List([]),
) -> @list.List[ImplicitStatus] raise {
  let mut acc = args
  let mut n = n
  let mut c = c
  while true {
    match c.get() {
      GProd(na, _, bk, _, c2) => {
        acc = cint_build_impls(None, n, bk, na, acc)
        n = n + 1
        c = c2
      }
      _ => break
    }
  }
  acc.rev()
}

///|
/// [impls_term_list n ?args c]
fn cint_impls_term_list(
  n : Int,
  c : @pretyping.GlobConstr,
  args? : @list.List[ImplicitStatus] = @list.List([]),
) -> @list.List[ImplicitStatus] raise {
  let mut acc = args
  let mut n = n
  let mut c = c
  while true {
    match c.get() {
      GLambda(na, _, bk, _, c2) => {
        acc = cint_build_impls(None, n, bk, na, acc)
        n = n + 1
        c = c2
      }
      GRec(fix_kind, _, args, _, bds) => {
        let nb = match fix_kind {
          GFix(_, n) => n
          GCoFix(n) => n
        }
        for a in args[nb] {
          let (na, _, bk, _, _) = a
          acc = cint_build_impls(None, n, bk, na, acc)
          n = n + 1
        }
        c = bds[nb]
      }
      _ => break
    }
  }
  acc.rev()
}

///|
/// [check_capture ty nal]: check if in binder "(x1 x2 .. xn : t)", none of
/// x1 .. xn-1 occurs in t.
fn cint_check_capture(
  ty : @pretyping.GlobConstr,
  nal : @list.List[@lib.CAst[@kernel.Name]],
) -> Unit raise {
  match nal {
    More({ loc, v: Name(id) }, tail=More({ v: Name(id2), .. }, tail=_)) if @pretyping.occur_glob_constr(
        id, ty,
      ) =>
      @lib.Loc::raise_with_loc(
        InternalizationError(VariableCapture(id, id2)),
        loc?,
      )
    More(_, tail=nal) => cint_check_capture(ty, nal)
    Empty => ()
  }
}

// Status of the internalizer wrt "Arguments" of names

///|
/// Not in relation with the "Arguments" of a name.
fn cint_restart_no_binders(env : InternEnv) -> InternEnv {
  { ..env, binder_block_names: None }
}

///|
/// In a position binding a type to a name.
fn cint_restart_prod_binders(env : InternEnv) -> InternEnv {
  { ..env, binder_block_names: Some(Some(AbsPi)) }
}

///|
/// In a position binding a body to a name.
fn cint_restart_lambda_binders(env : InternEnv) -> InternEnv {
  { ..env, binder_block_names: Some(Some(AbsLambda)) }
}

///|
/// In a position switching to a type.
fn cint_switch_prod_binders(env : InternEnv) -> InternEnv {
  match env.binder_block_names {
    Some(o) if o != Some(AbsLambda) => cint_restart_prod_binders(env)
    _ => cint_restart_no_binders(env)
  }
}

///|
/// In a position switching to a term.
fn cint_switch_lambda_binders(env : InternEnv) -> InternEnv {
  match env.binder_block_names {
    Some(o) if o != Some(AbsPi) => cint_restart_lambda_binders(env)
    _ => cint_restart_no_binders(env)
  }
}

///|
/// In a position of cast.
fn cint_slide_binders(env : InternEnv) -> InternEnv {
  match env.binder_block_names {
    Some(o) if o != Some(AbsPi) => cint_restart_prod_binders(env)
    _ => cint_restart_no_binders(env)
  }
}

///|
/// Renamings of binders of notations ([Id.t Id.Map.t]).
type CintRenaming = @sorted_map.SortedMap[String, String]

///|
/// [binder_status_fun]
fn cint_binder_status_fun() -> BinderStatusFun[(CintRenaming, InternEnv)] {
  {
    no: x => x,
    restart_prod: x => (x.0, cint_restart_prod_binders(x.1)),
    restart_lambda: x => (x.0, cint_restart_lambda_binders(x.1)),
    switch_prod: x => (x.0, cint_switch_prod_binders(x.1)),
    switch_lambda: x => (x.0, cint_switch_lambda_binders(x.1)),
    slide: x => (x.0, cint_slide_binders(x.1)),
  }
}

///|
/// The [?loc -> GlobRef.t -> unit] tests on references in patterns:
/// they raise [NotFound] (OCaml's [Not_found]) or a user error.
type CintTestKind = (@lib.Loc?, @kernel.GlobRef) -> Unit raise

///|
/// [test_kind_pattern_in_notation]: rules out pattern which refers to
/// global other than constructors or variables; it is used in instances
/// of notations.
fn cint_test_kind_pattern_in_notation(
  loc : @lib.Loc?,
  g : @kernel.GlobRef,
) -> Unit raise {
  match g {
    // We do not accept non constructors to be used as variables in
    // patterns
    ConstructRef(_) => ()
    ConstRef(_) =>
      @lib.user_err(
        loc?,
        @lib.str("Found a constant while a pattern was expected."),
      )
    IndRef(_) =>
      @lib.user_err(
        loc?,
        @lib.str("Found an inductive type while a pattern was expected."),
      )
    // we accept a section variable name to be used as pattern variable
    VarRef(_) => raise @library.NotFound
  }
}

///|
/// [test_kind_ident_in_notation]
fn cint_test_kind_ident_in_notation(
  loc : @lib.Loc?,
  g : @kernel.GlobRef,
) -> Unit raise {
  match g {
    ConstructRef(_) =>
      @lib.user_err(
        loc?,
        @lib.str("Found a constructor while a variable name was expected."),
      )
    ConstRef(_) =>
      @lib.user_err(
        loc?,
        @lib.str("Found a constant while a variable name was expected."),
      )
    IndRef(_) =>
      @lib.user_err(
        loc?,
        @lib.str("Found an inductive type while a variable name was expected."),
      )
    // we accept a section variable name to be used as pattern variable
    VarRef(_) => raise @library.NotFound
  }
}

///|
/// [test_kind_tolerant]: allow global reference names to be used as
/// pattern variables.
fn cint_test_kind_tolerant(_loc : @lib.Loc?, g : @kernel.GlobRef) -> Unit raise {
  match g {
    ConstructRef(_) => ()
    // A non-constructor global reference in a pattern is seen as a variable
    ConstRef(_) | IndRef(_) | VarRef(_) => raise @library.NotFound
  }
}

///|
/// [locate_if_hole ?loc na c]
fn cint_locate_if_hole(
  loc : @lib.Loc?,
  na : @kernel.Name,
  c : @pretyping.GlobConstr,
) -> @pretyping.GlobConstr {
  match c.get() {
    GHole(GNamedHole(_)) => c
    GHole(_) => {
      let found = match na {
        Name(id) =>
          match find_reserved_type(id) {
            Some(nc) => Some(glob_constr_of_notation_constr(loc?, nc))
            None => None
          }
        Anonymous => None
      }
      match found {
        Some(t) => t
        None => @lib.DAst::make(GHole(GBinderType(na)), loc?)
      }
    }
    _ => c
  }
}

///|
/// [pure_push_name_env (id, implargs, is_ntn_id) env]
fn cint_pure_push_name_env(
  x : (String, VarInternalizationData, Bool),
  env : InternEnv,
) -> InternEnv {
  let (id, implargs, is_ntn_id) = x
  {
    ..env,
    ids: env.ids.insert(id),
    impls: env.impls.insert(id, implargs),
    ntn_binding_ids: if is_ntn_id {
      env.ntn_binding_ids.insert(id)
    } else {
      env.ntn_binding_ids
    },
  }
}

///|
/// [push_name_env ~dump ntnvars implargs env lna]
fn cint_push_name_env(
  dump~ : Bool,
  ntnvars : CintNtnVars,
  implargs : @list.List[ImplicitStatus],
  env : InternEnv,
  lna : @lib.CAst[@kernel.Name],
) -> InternEnv raise {
  match lna.v {
    Anonymous => env
    Name(id) => {
      let loc = lna.loc
      if ntnvars.is_empty() && id == ldots_var {
        cint_error_ldots_var(loc)
      }
      cint_set_var_is_binder(id, ntnvars)
      let uid = cint_var_uid(id)
      if dump {
        dump_binding(loc?, uid)
      }
      cint_pure_push_name_env(
        (
          id,
          cint_make_var_data(RefVariable, implargs, @list.List([]), uid),
          ntnvars.contains(id),
        ),
        env,
      )
    }
  }
}

///|
/// [remember_binders_impargs env bl]
fn cint_remember_binders_impargs(
  env : InternEnv,
  bl : @list.List[@pretyping.GlobDecl],
) -> @list.List[(String, VarInternalizationData, Bool)] {
  bl.filter_map(b => {
    let (na, _, _, _, _) = b
    match na {
      Anonymous => None
      Name(id) =>
        match env.impls.get(id) {
          Some(d) => Some((id, d, env.ntn_binding_ids.contains(id)))
          None => abort("Constrintern.remember_binders_impargs: Not_found")
        }
    }
  })
}

///|
/// [restore_binders_impargs env l]
fn cint_restore_binders_impargs(
  env : InternEnv,
  l : @list.List[(String, VarInternalizationData, Bool)],
) -> InternEnv {
  l.rev().fold(init=env, (env, x) => cint_pure_push_name_env(x, env))
}

///|
let cint_warn_ignoring_unexpected_implicit_binder_declaration : @lib.WarnMsg[
  Unit,
] = @lib.CWarnings::create(
  name="unexpected-implicit-declaration",
  category=@lib.CoreCategories::syntax(),
  _ => @lib.str("Ignoring implicit binder declaration in unexpected position."),
)

///|
/// [check_implicit_meaningful ?loc k env]
fn cint_check_implicit_meaningful(
  loc : @lib.Loc?,
  k : @pretyping.BindingKind,
  env : InternEnv,
) -> @pretyping.BindingKind raise {
  if !(k is Explicit) && env.binder_block_names is None {
    cint_warn_ignoring_unexpected_implicit_binder_declaration.warn((), loc?)
    Explicit
  } else {
    k
  }
}

///|
/// Internalization function of terms, as passed to the binder functions
/// ([intern] in OCaml).
type CintIntern = (InternEnv, ConstrExpr) -> @pretyping.GlobConstr raise

///|
/// A binder [(na, bk, t)] located.
type CintLocBinder = @lib.CAst[
  (@kernel.Name, @pretyping.BindingKind, @pretyping.GlobConstr),
]

///|
/// [intern_generalized_binder ~dump intern_type ntnvars env lna b' t ty]
fn cint_intern_generalized_binder(
  dump~ : Bool,
  intern_type : CintIntern,
  ntnvars : CintNtnVars,
  env : InternEnv,
  lna : @lib.CAst[@kernel.Name],
  b2 : @pretyping.BindingKind,
  t : Bool,
  ty : ConstrExpr,
) -> (InternEnv, @list.List[CintLocBinder]) raise {
  let loc = lna.loc
  let na = lna.v
  let ids = match na {
    Anonymous => env.ids
    Name(na) => env.ids.insert(na)
  }
  let (ty, ids2) = if t { (ty, ids) } else { implicit_application(ids, ty) }
  let ty2 = intern_type({ ..env, ids, strict_check: Some(false) }, ty)
  let fvs = generalizable_vars_of_glob_constr(bound=ids, allowed=ids2, ty2)
  let env2 = fvs.fold(init=env, (env, lid) => cint_push_name_env(
    dump~,
    ntnvars,
    @list.List([]),
    env,
    @lib.CAst::make(@kernel.Name::Name(lid.v), loc?=lid.loc),
  ))
  let b2 = cint_check_implicit_meaningful(loc, b2, env)
  let bl = fvs.map(lid => @lib.CAst::make(
    (
      @kernel.Name::Name(lid.v),
      @pretyping.BindingKind::MaxImplicit,
      @lib.DAst::make(
        @pretyping.GlobConstrR::GHole(GBinderType(Name(lid.v))),
        loc?,
      ),
    ),
    loc?=lid.loc,
  ))
  let na : @kernel.Name = match na {
    Anonymous => {
      let id = match ty.v {
        CApp({ v: CRef(qid, _), .. }, _) if @library.qualid_is_ident(qid) =>
          @library.qualid_basename(qid)
        _ => @engine.default_non_dependent_ident
      }
      let ids3 = fvs.fold(init=ids2, (ids3, lid) => ids3.insert(lid.v))
      let id = make_fresh(ids3, @library.Global::env(), id)
      Name(id)
    }
    _ => na
  }
  let impls = cint_impls_type_list(1, ty2)
  (
    cint_push_name_env(dump~, ntnvars, impls, env2, @lib.CAst::make(na, loc?)),
    bl.rev().prepend(@lib.CAst::make((na, b2, ty2), loc?)),
  )
}

///|
/// [intern_assumption ~dump intern ntnvars env nal bk ty]
fn cint_intern_assumption(
  dump~ : Bool,
  intern : CintIntern,
  ntnvars : CintNtnVars,
  env : InternEnv,
  nal : @list.List[@lib.CAst[@kernel.Name]],
  bk : BinderKind,
  ty : ConstrExpr,
) -> (InternEnv, @list.List[CintLocBinder]) raise {
  let intern_type : CintIntern = (env, c) => intern(
    cint_restart_prod_binders(cint_set_type_scope(env)),
    c,
  )
  match bk {
    Default(k) => {
      let ty = intern_type(env, ty)
      cint_check_capture(ty, nal)
      let impls = cint_impls_type_list(1, ty)
      let mut env = env
      let mut bl = @list.List([])
      for locna in nal {
        let loc = locna.loc
        let na = locna.v
        let k = cint_check_implicit_meaningful(loc, k, env)
        env = cint_push_name_env(dump~, ntnvars, impls, env, locna)
        bl = bl.prepend(
          @lib.CAst::make((na, k, cint_locate_if_hole(loc, na, ty)), loc?),
        )
      }
      (env, bl)
    }
    Generalized(b2, t) =>
      cint_intern_generalized_binder(
        dump~,
        intern_type,
        ntnvars,
        env,
        cint_hd(nal),
        b2,
        t,
        ty,
      )
  }
}

///|
/// [glob_local_binder_of_extended]
fn cint_glob_local_binder_of_extended(
  b : @pretyping.ExtendedGlobLocalBinder,
) -> @pretyping.GlobDecl raise {
  let loc = b.loc
  match b.get() {
    GLocalAssum(na, _, bk, t) => (na, None, bk, None, t)
    GLocalDef(na, _, c, Some(t)) => (na, None, Explicit, Some(c), t)
    GLocalDef(na, _, c, None) => {
      let t = @lib.DAst::make(@pretyping.GlobConstrR::GHole(GBinderType(na)), loc?)
      (na, None, Explicit, Some(c), t)
    }
    GLocalPattern(_, _, _, _) =>
      @lib.Loc::raise_with_loc(
        CintParseError("Pattern with quote not allowed here"),
        loc?,
      )
  }
}

///|
/// [intern_letin_binder ~dump intern ntnvars env (lna, def, ty)]
fn cint_intern_letin_binder(
  dump~ : Bool,
  intern : CintIntern,
  ntnvars : CintNtnVars,
  env : InternEnv,
  b : (@lib.CAst[@kernel.Name], ConstrExpr, ConstrExpr?),
) -> (
  InternEnv,
  (@kernel.Name, @pretyping.GlobConstr, @pretyping.GlobConstr?),
) raise {
  let (locna, def, ty) = b
  let term = intern(cint_reset_tmp_scope(cint_restart_lambda_binders(env)), def)
  let ty = match ty {
    Some(ty) =>
      Some(intern(cint_set_type_scope(cint_restart_prod_binders(env)), ty))
    None => None
  }
  let impls = cint_impls_term_list(1, term)
  (cint_push_name_env(dump~, ntnvars, impls, env, locna), (locna.v, term, ty))
}

///|
/// The result of internalizing a pattern used as a binder:
/// [((disjpat, il), id)].
type CintPatBinder = (
  (@list.List[@pretyping.CasesPattern], @list.List[String]),
  String,
)

///|
/// [intern_cases_pattern_as_binder ~dump intern test_kind ntnvars env bk
/// pv]
fn cint_intern_cases_pattern_as_binder(
  dump~ : Bool,
  intern : CintIntern,
  test_kind : CintTestKind,
  ntnvars : CintNtnVars,
  env : InternEnv,
  bk : @pretyping.BindingKind,
  pv : CasesPatternExpr,
) -> (InternEnv, CintPatBinder, @pretyping.BindingKind, @pretyping.GlobConstr) raise {
  let loc = pv.loc
  let (p, t, tmp_scope) = match pv.v {
    CPatCast(p, t) =>
      (
        p,
        Some(t),
        // Redone later, not nice:
        compute_glob_type_scope(
          intern(cint_set_type_scope(cint_set_only_in_constr(env)), t),
        ),
      )
    _ => (pv, None, @list.List([]))
  }
  let (il, disjpat) = {
    let tmp_scope = subscopes_mk_tmp(tmp_scope)
    let penv = cint_env_for_pattern(
      cint_set_env_scopes(cint_reset_tmp_scope(env), tmp_scope),
    )
    let (il, subst_disjpat) = cint_intern_cases_pattern(
      test_kind,
      @library.Global::env(),
      ntnvars,
      penv,
      cint_empty_alias(),
      p,
    )
    let (substl, disjpat) = subst_disjpat.unzip()
    if !substl.all(subst => subst.is_empty()) {
      @lib.user_err(loc?, @lib.str("Unsupported nested \"as\" clause."))
    }
    (il, disjpat)
  }
  let na = @pretyping.alias_of_pat(cint_hd(disjpat))
  let env = il
    .rev()
    .fold(init=env, (env, lid) => cint_push_name_env(
      dump~,
      ntnvars,
      @list.List([]),
      env,
      @lib.CAst::make(@kernel.Name::Name(lid.v), loc?=lid.loc),
    ))
  let ienv = match na {
    Name(id) => env.ids.remove(id)
    Anonymous => env.ids
  }
  let id = @engine.next_name_away_with_default("pat", na, ienv)
  let na = @lib.CAst::make(@kernel.Name::Name(id), loc?)
  let t = match t {
    Some(t) => t
    None => @lib.CAst::make(CHole(Some(GBinderType(na.v))), loc?)
  }
  let (_, bl2) = cint_intern_assumption(
    dump~,
    intern,
    ntnvars,
    env,
    @list.List([na]),
    Default(bk),
    t,
  )
  let { v: (_, bk, t), .. } = cint_hd(bl2)
  let il = il.map(id => id.v)
  (env, ((disjpat, il), id), bk, t)
}

///|
/// [intern_local_binder_aux ~dump intern ntnvars (env, bl) b]
fn cint_intern_local_binder_aux(
  dump~ : Bool,
  intern : CintIntern,
  ntnvars : CintNtnVars,
  acc : (InternEnv, @list.List[@pretyping.ExtendedGlobLocalBinder]),
  b : LocalBinderExpr,
) -> (InternEnv, @list.List[@pretyping.ExtendedGlobLocalBinder]) raise {
  let (env, bl) = acc
  match b {
    CLocalAssum(nal, _, bk, ty) => {
      let (env, bl2) = cint_intern_assumption(
        dump~,
        intern,
        ntnvars,
        env,
        nal,
        bk,
        ty,
      )
      let bl2 = bl2.map(b => {
        let (na, c, t) = b.v
        @lib.DAst::make(
          @pretyping.ExtendedGlobLocalBinderR::GLocalAssum(na, None, c, t),
          loc?=b.loc,
        )
      })
      (env, bl2.concat(bl))
    }
    CLocalDef(locna, _, def, ty) => {
      let loc = locna.loc
      let (env, (na, def, ty)) = cint_intern_letin_binder(
        dump~,
        intern,
        ntnvars,
        env,
        (locna, def, ty),
      )
      (
        env,
        bl.prepend(
          @lib.DAst::make(
            @pretyping.ExtendedGlobLocalBinderR::GLocalDef(na, None, def, ty),
            loc?,
          ),
        ),
      )
    }
    CLocalPattern(p) => {
      let (env, ((disjpat, il), id), bk, t) = cint_intern_cases_pattern_as_binder(
        dump~,
        intern,
        cint_test_kind_tolerant,
        ntnvars,
        env,
        Explicit,
        p,
      )
      (
        env,
        bl.prepend(
          @lib.DAst::make(
            @pretyping.ExtendedGlobLocalBinderR::GLocalPattern(
              (disjpat, il),
              id,
              bk,
              t,
            ),
            loc?=p.loc,
          ),
        ),
      )
    }
  }
}

///|
/// [intern_generalization intern env ntnvars loc bk c]
fn cint_intern_generalization(
  intern : CintIntern,
  env : InternEnv,
  ntnvars : CintNtnVars,
  loc : @lib.Loc?,
  bk : @pretyping.BindingKind,
  c : ConstrExpr,
) -> @pretyping.GlobConstr raise {
  let c = intern({ ..env, strict_check: Some(false) }, c)
  let fvs = generalizable_vars_of_glob_constr(bound=env.ids, c)
  let pi = current_type_scope_names().any(ty_sc => env.scopes.any(s => ty_sc ==
    s.1))
  let abs = (lid : @lib.CAst[String], acc : @pretyping.GlobConstr) => {
    let loc2 = lid.loc
    let id = lid.v
    let hole = @lib.DAst::make(
      @pretyping.GlobConstrR::GHole(GBinderType(Name(id))),
      loc?=loc2,
    )
    let r : @pretyping.GlobConstrR = if pi {
      GProd(Name(id), None, bk, hole, acc)
    } else {
      GLambda(Name(id), None, bk, hole, acc)
    }
    @lib.DAst::make(r, loc?=@lib.Loc::merge_opt(loc2, loc))
  }
  let mut env = env
  let mut acc = c
  for lid in fvs.rev() {
    env = cint_push_name_env(
      dump=true,
      ntnvars,
      @list.List([]),
      env,
      @lib.CAst::make(@kernel.Name::Name(lid.v)),
    )
    acc = abs(lid, acc)
  }
  acc
}

///|
/// [expand_binders ?loc mk bl c]
fn cint_expand_binders(
  loc : @lib.Loc?,
  mk : (
    @lib.Loc?,
    (@kernel.Name, @pretyping.BindingKind, @pretyping.GlobConstr),
    @pretyping.GlobConstr,
  ) -> @pretyping.GlobConstr,
  bl : @list.List[@pretyping.ExtendedGlobLocalBinder],
  c : @pretyping.GlobConstr,
) -> @pretyping.GlobConstr {
  match bl {
    Empty => c
    More(b, tail=bl) =>
      match b.get() {
        GLocalDef(n, r, b, oty) =>
          cint_expand_binders(
            loc,
            mk,
            bl,
            @lib.DAst::make(GLetIn(n, r, b, oty, c), loc?),
          )
        GLocalAssum(n, _, bk, t) =>
          cint_expand_binders(loc, mk, bl, mk(loc, (n, bk, t), c))
        GLocalPattern((disjpat, ids), id, _, ty) => {
          let tm = @lib.DAst::make(@pretyping.GlobConstrR::GVar(id), loc?)
          // Distribute the disjunctive patterns over the shared right-hand
          // side
          let eqnl = disjpat.map(pat => @lib.CAst::make(
            (ids, @list.List([pat]), c),
            loc?,
          ))
          let c = @lib.DAst::make(
            @pretyping.GlobConstrR::GCases(
              LetPatternStyle,
              None,
              @list.List([(tm, (Anonymous, None))]),
              eqnl,
            ),
            loc?,
          )
          cint_expand_binders(loc, mk, bl, mk(loc, (Name(id), Explicit, ty), c))
        }
      }
  }
}
