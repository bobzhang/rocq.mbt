// Port of vernac/vernacentries.ml (+ vernacentries.mli): the
// interpretation of the vernacular commands (the "Vernac DSL" translation
// of the parsed AST, and every command it dispatches to).
//
// The module is split in four files, written by two porters:
// - vernacentries.mbt (upstream lines 1-725): context helpers,
//   [DefAttributes], the "Show" commands and the "Print" commands up to
//   [Print Universes] / [Print Sorts];
// - vernacentries_part2.mbt (upstream lines 726-1460): "Locate" helpers,
//   the syntax commands (scopes, [Enable Notation]) and the Gallina
//   commands (definitions, proofs, assumptions, inductives and records,
//   fixpoints, schemes, universes);
// - vernacentries_part3.mbt / vernacentries_part4.mbt (upstream lines
//   1461-3117): modules and sections, Require/Import, the remaining
//   commands, the option declarations ([let () = ...]), the query commands,
//   [translate_vernac_synterp], [translate_pure_vernac] and
//   [translate_vernac].
//
// Conventions shared by the four files:
// - Upstream top-level functions keep their OCaml name as package-level
//   functions ([vernac_definition], [vernac_start_proof], [print_module],
//   [with_def_attributes], ...): [pub] when vernacentries.mli exports them,
//   package-private otherwise. Labelled arguments are labelled ([atts~],
//   [pm~], [pstate~]), optional ones optional ([locmap?]).
// - Private helpers (and private types) carry the prefix [ve_] / [Ve].
// - [Preprocessed_Mind_decl] is [PreprocessedMindDecl] (an enum with the
//   constructors [Record] and [Inductive]) over the structs
//   [PreprocessedMindDeclRecord] and [PreprocessedMindDeclInductive];
//   [DefAttributes.t] is the struct [DefAttributes] ([using] is the field
//   [using_]); [DefAttributes.parse], [sealed], [reject_sealed],
//   [def_attributes] and [Observer] are [DefAttributes::parse],
//   [DefAttributes::sealed()], [DefAttributes::reject_sealed()],
//   [DefAttributes::def_attributes()] and [DefAttributes::observer()].
// - Private functions of upstream whose names are taken in the package by
//   other modules are prefixed: [print_module] / [print_modtype] (Printmod)
//   are [ve_print_module] / [ve_print_modtype], [locate_file] (Loadpath)
//   is [ve_locate_file] and [smart_global] (the grammar entry of
//   grammar_init.mbt) is [ve_smart_global].
// - The ['a] returned by commands that take or return the Program state
//   ([~pm]) is [OblState]; [Declare.Proof.t] is [DeclareProof].
//
// Deviations (of this file and of vernacentries_part2.mbt):
// - [dump_universes_gen] cannot open files (no file I/O in MoonBit core):
//   the text it would write (same lines, same lazily printed [digraph]
//   header for [.dot]/[.gv] files) is handed to the writer installed with
//   [set_dump_universes_writer] together with the requested file name,
//   which also stands for [System.get_output_path] and [System.mkdir]
//   (default writer: abort "no file system installed"). The writer is
//   called once the whole graph has been printed, so a failure of the
//   printer leaves no partial file.
// - [Conv_oracle.fold_strategy] is not exported by src/kernel: it is the
//   private [ve_fold_strategy] over the fields of [@kernel.Oracle] (with
//   [Id.Map.fold] in OCaml's identifier order).
// - [int_of_string_opt] is the OCaml-compatible [dbgh_int_of_string_opt] of
//   debug_hook.mbt (63-bit result truncated to the 32-bit universe index).
// - The exception [Found] of [search] is an early return; [Exit] of
//   [show_proof] is a direct branch.
// - [GlobRef.Map.bindings] (an HMap) lists its keys in the reverse of the
//   iteration order of [@sorted_map.SortedMap] (see PORTING.md, "Orders")
//   and [CString.Map.bindings] uses OCaml's string order
//   ([@kernel.id_map_bindings]).
// - [Evaluable.to_kevaluable] is the identity ([@kernel.Evaluable] is used
//   directly).
// - Not_found raised by a missing level in [sort_universes] (impossible:
//   the graph is closed) aborts.

///|
/// [Pp.prlist_with_sep sep pr l] with a raising [pr], applied left to right
/// as [List.map] does.
fn[A] ve_prlist_with_sep(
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
/// [get_current_or_global_context ~pstate]
fn get_current_or_global_context(
  pstate~ : DeclareProof?,
) -> (@engine.EvarMap, @kernel.Env) raise {
  match pstate {
    None => {
      let env = @library.Global::env()
      (@engine.EvarMap::from_env(env), env)
    }
    Some(p) => DeclareProof::get_current_context(p)
  }
}

///|
/// [get_goal_or_global_context ~pstate glnum]
fn get_goal_or_global_context(
  pstate~ : DeclareProof?,
  glnum : Int32,
) -> (@engine.EvarMap, @kernel.Env) raise {
  match pstate {
    None => {
      let env = @library.Global::env()
      (@engine.EvarMap::from_env(env), env)
    }
    Some(p) => DeclareProof::get_goal_context(p, glnum)
  }
}

///|
/// [cl_of_qualid]
fn cl_of_qualid(c : CoercionClass) -> @pretyping.ClTyp raise {
  match c {
    FunClass => CL_FUN
    SortClass => CL_SORT
    RefClass(r) => class_of_global(@interp.smart_global(head=true, r))
  }
}

///|
/// [scope_class_of_qualid]
fn scope_class_of_qualid(qid : CoercionClass) -> @pretyping.ClTyp raise {
  @interp.scope_class_of_class(cl_of_qualid(qid))
}

// ---------------------------------------------------------------------------
// DefAttributes: standard attributes for definition-like commands.

///|
/// [DefAttributes.t]. [locality] is used for [vernac_definition_hook], the
/// raw Local/Global attribute is also used to generate [scope]. [locality]
/// can't be computed back from [scope] because [Let Coercion] outside
/// section generates [locality = None] but [scope = Global
/// ImportNeedQualified] (which is otherwise associated with [locality =
/// Some true]).
pub(all) struct DefAttributes {
  hooks : @list.List[DeclareHook]
  sealed_ : Bool
  scope : @library.DefinitionScope
  locality : Bool?
  poly : @engine.PolyFlags
  program : Bool
  user_warns : @lib.UserWarnWithQf[@library.ExtendedGlobalReference]?
  canonical_instance : Bool
  typing_flags : @kernel.TypingFlags?
  using_ : SectionSubsetExpr?
  reversible : Bool
  clearbody : Bool?
}

///|
/// [DefAttributes.Observer]: the programmable attributes producing
/// declaration hooks (registered with [register], enabled with [activate]).
let ve_def_attributes_observer : @library.Observable[
  Attribute[@list.List[DeclareHook]],
] = @library.Observable::new(
  stage=Interp,
  is_local=false,
  name="Definition attribute",
)

///|
/// [DefAttributes.active_hooks]: the attributes of the active observers,
/// parsed in order ([Monad.Make(Attributes.Notations).List.map]), and
/// their hooks concatenated.
fn ve_active_hooks() -> Attribute[@list.List[DeclareHook]] {
  let active = ve_def_attributes_observer.all_active()
  let mut res : Attribute[@list.List[@list.List[DeclareHook]]] = Attributes::return_(
    @list.List([]),
  )
  // [List.map] of the monad: the attributes are run left to right
  for i = active.length() - 1; i >= 0; i = i - 1 {
    let att = active[i].1
    let rest = res
    res = Attributes::bind(att, a => {
      Attributes::map(
        (l : @list.List[@list.List[DeclareHook]]) => l.prepend(a),
        rest,
      )
    })
  }
  Attributes::bind(res, res => Attributes::return_(res.flatten()))
}

///|
/// [DefAttributes.importability_of_bool]
fn ve_importability_of_bool(b : Bool) -> @library.ImportStatus {
  if b {
    ImportNeedQualified
  } else {
    ImportDefaultBehavior
  }
}

///|
/// [DefAttributes.warn_declaration_outside_section]
let ve_warn_declaration_outside_section : @lib.WarnMsg[(String, String)] = @lib.CWarnings::create(
  name="declaration-outside-section",
  category=@lib.CoreCategories::vernacular(),
  default=AsError,
  p => {
    let (unexpected_thing, replacement) = p
    @lib.strbrk("Use of ") +
    @lib.str(unexpected_thing) +
    @lib.strbrk(" outside sections behaves as ") +
    @lib.str(replacement) +
    @lib.str(".")
  },
)

///|
/// [DefAttributes.scope_of_locality]
fn ve_scope_of_locality(
  locality_flag : Bool?,
  discharge : Discharge,
  deprecated_thing : String,
  replacement : String,
) -> @library.DefinitionScope raise {
  match (locality_flag, discharge) {
    (Some(b), NoDischarge) => Global(ve_importability_of_bool(b))
    (None, NoDischarge) => Global(ImportDefaultBehavior)
    (None, DoDischarge) if !@library.Lib::sections_are_opened() => {
      // If a Let/Variable is defined outside a section, then we consider it
      // as a local definition
      ve_warn_declaration_outside_section.warn((deprecated_thing, replacement))
      Global(ImportNeedQualified)
    }
    (None, DoDischarge) => Discharge
    (Some(true), DoDischarge) =>
      @lib.user_err(@lib.str("Local not allowed in this case"))
    (Some(false), DoDischarge) =>
      @lib.user_err(@lib.str("Global not allowed in this case"))
  }
}

///|
/// [DefAttributes.clearbody]
let ve_clearbody : Attribute[Bool?] = bool_attribute(name="clearbody")

///|
/// [DefAttributes.sealed_core]
let ve_sealed_core : Attribute[Bool?] = attribute_of_list([
  ("sealed", single_key_parser(name="sealed", key="sealed", true)),
  ("defined", single_key_parser(name="defined", key="defined", false)),
])

///|
/// [DefAttributes.sealed]
let ve_sealed : Attribute[Bool] = Attributes::map(
  (o : Bool?) => o.unwrap_or(false),
  ve_sealed_core,
)

///|
/// [DefAttributes.reject_sealed]
let ve_reject_sealed : Attribute[Bool] = Attributes::bind(ve_sealed_core, o => {
  match o {
    None => Attributes::return_(false)
    Some(sealed_) => {
      let term = if sealed_ { "Qed" } else { "Defined" }
      let sealed_ = if sealed_ { "sealed" } else { "defined" }
      @lib.user_err(
        @lib.str("Attribute ") +
        @lib.str(sealed_) +
        @lib.str(" is not supported by this command when it opens a proof.") +
        @lib.brk(1, 0) +
        @lib.str("Terminate the proof with ") +
        @lib.str(term) +
        @lib.str(" instead."),
      )
    }
  }
})

///|
/// [DefAttributes.def_attributes_gen ?coercion ?discharge ?mayseal ()]
/// ([coercion] is unused upstream too).
fn ve_def_attributes_gen(
  coercion~ : Bool = false,
  discharge~ : (Discharge, String, String) = (NoDischarge, "", ""),
  mayseal? : Bool,
) -> Attribute[DefAttributes] {
  ignore(coercion)
  let (discharge, deprecated_thing, replacement) = discharge
  let clearbody = match discharge {
    DoDischarge => ve_clearbody
    NoDischarge => Attributes::return_(None)
  }
  // It is important because it prevents early evaluation of
  // [active_hooks ()]
  Attributes::bind(Attributes::return_(()), _ => {
    let sealed_ = match mayseal {
      None => Attributes::return_(false)
      Some(mayseal) => if mayseal { ve_sealed } else { ve_reject_sealed }
    }
    let atts = Attributes::combine(
      Attributes::combine(
        Attributes::combine(
          Attributes::combine(
            Attributes::combine(
              Attributes::combine(
                Attributes::combine(
                  Attributes::combine(
                    Attributes::combine(
                      Attributes::combine(attr_locality, sealed_),
                      attr_user_warns_with_use_globref_instead,
                    ),
                    attr_poly(Definition),
                  ),
                  attr_program,
                ),
                attr_canonical_instance,
              ),
              attr_typing_flags,
            ),
            attr_using,
          ),
          attr_reversible,
        ),
        clearbody,
      ),
      ve_active_hooks(),
    )
    Attributes::bind(atts, r => {
      let (r, hooks) = r
      let (r, clearbody) = r
      let (r, reversible) = r
      let (r, using_) = r
      let (r, typing_flags) = r
      let (r, canonical_instance) = r
      let (r, program) = r
      let (r, poly) = r
      let ((locality, sealed_), user_warns) = r
      let using_ = match using_ {
        None => None
        Some(s) => Some(ProofUsing::using_from_string(s))
      }
      let reversible = reversible.unwrap_or(false)
      if clearbody is Some(_) && !@library.Lib::sections_are_opened() {
        @lib.user_err(
          @lib.str("Cannot use attribute clearbody outside sections."),
        )
      }
      let scope = ve_scope_of_locality(
        locality, discharge, deprecated_thing, replacement,
      )
      Attributes::return_({
        hooks,
        scope,
        sealed_,
        locality,
        poly,
        program,
        user_warns,
        canonical_instance,
        typing_flags,
        using_,
        reversible,
        clearbody,
      })
    })
  })
}

///|
/// [DefAttributes.parse ?coercion ?discharge ?mayseal f]
pub fn DefAttributes::parse(
  coercion? : Bool,
  discharge? : (Discharge, String, String),
  mayseal? : Bool,
  f : VernacFlags,
) -> DefAttributes raise {
  Attributes::parse(ve_def_attributes_gen(coercion?, discharge?, mayseal?), f)
}

///|
let ve_def_attributes : Attribute[DefAttributes] = ve_def_attributes_gen()

///|
/// [DefAttributes.def_attributes]
pub fn DefAttributes::def_attributes() -> Attribute[DefAttributes] {
  ve_def_attributes
}

///|
/// [DefAttributes.sealed]
pub fn DefAttributes::sealed() -> Attribute[Bool] {
  ve_sealed
}

///|
/// [DefAttributes.reject_sealed]
pub fn DefAttributes::reject_sealed() -> Attribute[Bool] {
  ve_reject_sealed
}

///|
/// [DefAttributes.Observer]: the observable of the programmable attributes
/// producing declaration hooks ([Observer.register], [activate], ...).
pub fn DefAttributes::observer() -> @library.Observable[
  Attribute[@list.List[DeclareHook]],
] {
  ve_def_attributes_observer
}

///|
/// [with_def_attributes ?coercion ?discharge ?mayseal ~atts f]
fn[A] with_def_attributes(
  coercion? : Bool,
  discharge? : (Discharge, String, String),
  mayseal? : Bool,
  atts~ : VernacFlags,
  f : (DefAttributes) -> A raise,
) -> A raise {
  let atts = DefAttributes::parse(coercion?, discharge?, mayseal?, atts)
  if atts.program {
    Obls::check_program_libraries()
  }
  f(atts)
}

///|
/// [with_section_locality ~atts f]
fn[A] with_section_locality(
  atts~ : VernacFlags,
  f : (Bool) -> A raise,
) -> A raise {
  let local_ = Attributes::parse(attr_locality, atts)
  let section_local = @library.make_section_locality(local_)
  f(section_local)
}

// ---------------------------------------------------------------------------
// "Show" commands

///|
/// [show_proof ~pstate]
fn show_proof(pstate~ : DeclareProof?) -> @lib.Pp raise {
  // spiwack: this would probably be cooler with a bit of polishing.
  let no_goals = () => @lib.user_err(@lib.str("No goals to show."))
  match pstate {
    None => no_goals()
    Some(pstate) =>
      try {
        let p = DeclareProof::get(pstate)
        let (sigma, _) = DeclareProof::get_current_context(pstate)
        let pprf = p.partial_proof()
        // In the absence of an environment explicitly attached to the proof
        // and on top of which side effects of the proof would be pushed, we
        // take the global environment which in practise should be a
        // superset of the initial environment in which the proof was
        // started
        let env = @library.Global::env()
        ve_prlist_with_sep(
          @lib.fnl,
          c => @printing.pr_econstr_env(env, sigma, c),
          pprf,
        )
      } catch {
        // We print nothing if there are no goals left
        e =>
          match @lib.Loc::strip(e) {
            @proofs.NoSuchGoal(_) => no_goals()
            _ => raise e
          }
      }
  }
}

///|
/// [show_top_evars ~proof]
fn show_top_evars(proof~ : @proofs.Proof) -> @lib.Pp raise {
  // spiwack: new as of Feb. 2010: shows goal evars in addition to non-goal
  // evars.
  let { sigma, .. } = proof.data()
  let shelf = @list.List(sigma.shelf())
  let given_up = @list.List::from_iter(sigma.given_up().iter())
  @printing.pr_evars_int(sigma, shelf~, given_up~, 1, sigma.undefined_map())
}

///|
/// [show_universes_aux ~poly sigma]
fn show_universes_aux(
  poly~ : @engine.PolyFlags,
  sigma : @engine.EvarMap,
) -> @lib.Pp raise {
  let ctx = sigma.minimize_universes(poly~).sort_context_set()
  let rhs = @lib.v(
    1,
    @lib.str("Normalized constraints:") +
    @lib.cut() +
    ctx.pr(sigma.sort_printer()),
  )
  sigma.ustate().pr() + @lib.fnl() + rhs
}

///|
/// [show_universes ~proof]
fn show_universes(proof~ : @proofs.Proof) -> @lib.Pp raise {
  let { sigma, poly, .. } = proof.data()
  show_universes_aux(poly~, sigma)
}

///|
/// [show_intro ~proof all]: simulate the Intro(s) tactic.
fn show_intro(proof~ : @proofs.Proof, all : Bool) -> @lib.Pp raise {
  let { goals, sigma, .. } = proof.data()
  match goals {
    More(g, ..) => {
      let evi = sigma.find_undefined(g)
      let env = @engine.evar_filtered_env(@library.Global::env(), evi)
      let (l, _) = @engine.decompose_prod_decls_e(
        sigma,
        @engine.strip_outer_cast(sigma, @engine.evar_concl(evi)),
      )
      if all {
        let lid = @tactics.find_intro_names(env, sigma, l)
        @lib.hov(0, @lib.prlist_with_sep(@lib.spc, @lib.str, lid))
      } else {
        match l.decls.last() {
          Some(n) => {
            let names = @tactics.find_intro_names(env, sigma, {
              decls: @list.singleton(n),
            })
            match names.head() {
              Some(id) => @lib.str(id)
              None => abort("List.hd")
            }
          }
          None => @lib.mt()
        }
      }
    }
    Empty => @lib.mt()
  }
}

///|
/// [show_match id]: textual display of a generic "match" template.
fn show_match(id : @library.Qualid) -> @lib.Pp raise {
  let patterns : @list.List[@list.List[String]] = make_cases(
    @library.Nametab::global_inductive(id),
  ) catch {
    e =>
      match @lib.Loc::strip(e) {
        @library.NotFound => @lib.user_err(@lib.str("Unknown inductive type."))
        _ => raise e
      }
  }
  let pr_branch = (l : @list.List[String]) => {
    @lib.str("| ") +
    @lib.hov(1, @lib.prlist_with_sep(@lib.spc, @lib.str, l)) +
    @lib.str(" =>")
  }
  @lib.v(
    1,
    @lib.str("match # with") +
    @lib.fnl() +
    @lib.prlist_with_sep(@lib.fnl, pr_branch, patterns) +
    @lib.fnl() +
    @lib.str("end") +
    @lib.fnl(),
  )
}

// ---------------------------------------------------------------------------
// "Print" commands

///|
/// [print_loadpath dir]
fn print_loadpath(dir : @kernel.DirPath?) -> @lib.Pp {
  let l = get_load_paths()
  let l = match dir {
    None => l
    Some(dir) => l.filter(p => @library.is_dirpath_prefix_of(dir, p.logical()))
  }
  @lib.str("Installed / Logical Path / Physical path:") +
  @lib.fnl() +
  @lib.prlist_with_sep(@lib.fnl, (p : LoadPath) => p.pp(), l)
}

///|
/// [print_libraries ()]
fn print_libraries() -> @lib.Pp {
  let loaded = Library::loaded_libraries()
  @lib.str("Loaded library files: ") +
  @lib.pr_vertical_list((d : @kernel.DirPath) => d.print(), loaded)
}

///|
/// [print_module qid]
fn ve_print_module(qid : @library.Qualid) -> @lib.Pp raise {
  let mp = @library.Nametab::locate_module(qid) catch {
    e =>
      match @lib.Loc::strip(e) {
        @library.NotFound =>
          @lib.user_err(
            @lib.str("Unknown Module ") +
            @library.pr_qualid(qid) +
            @lib.str("."),
          )
        _ => raise e
      }
  }
  print_module(with_body=true, mp)
}

///|
/// [print_modtype qid]
fn ve_print_modtype(qid : @library.Qualid) -> @lib.Pp raise {
  try {
    let kn = @library.Nametab::locate_modtype(qid)
    print_modtype(kn)
  } catch {
    e =>
      match @lib.Loc::strip(e) {
        @library.NotFound =>
          // Is there a module of this name ? If yes we display its type
          try {
            let mp = @library.Nametab::locate_module(qid)
            print_module(with_body=false, mp)
          } catch {
            e =>
              match @lib.Loc::strip(e) {
                @library.NotFound =>
                  @lib.user_err(
                    @lib.str("Unknown Module Type or Module ") +
                    @library.pr_qualid(qid) +
                    @lib.str("."),
                  )
                _ => raise e
              }
          }
        _ => raise e
      }
  }
}

///|
/// [Names.DirPath.repr]: the identifiers of a directory path, innermost
/// first.
fn ve_dirpath_repr(dp : @kernel.DirPath) -> @list.List[String] {
  @list.List(dp.ids).rev()
}

///|
/// [match_dirpath] of [print_namespace].
fn ve_match_dirpath(
  ns : @list.List[String],
  dir : @list.List[String],
) -> @list.List[String]? {
  match dir {
    Empty => Some(ns)
    More(id, tail=dir) =>
      match ve_match_dirpath(ns, dir) {
        Some(Empty) as y => y
        Some(More(a, tail=ns_)) => if a == id { Some(ns_) } else { None }
        None => None
      }
  }
}

///|
/// [match_modulepath] of [print_namespace].
fn ve_match_modulepath(
  ns : @list.List[String],
  mp : @kernel.ModPath,
) -> @list.List[String]? {
  match mp {
    MPbound(_) => None // Not a proper namespace.
    MPfile(dir) => ve_match_dirpath(ns, ve_dirpath_repr(dir))
    MPdot(mp, id) =>
      match ve_match_modulepath(ns, mp) {
        Some(Empty) as y => y
        Some(More(a, tail=ns_)) => if a == id { Some(ns_) } else { None }
        None => None
      }
  }
}

///|
/// [list_of_modulepath] of [print_namespace].
fn ve_list_of_modulepath(mp : @kernel.ModPath) -> @list.List[String] {
  match mp {
    MPbound(_) => abort("assert false") // MPbound never matches
    MPfile(dir) => ve_dirpath_repr(dir)
    MPdot(mp, lbl) => ve_list_of_modulepath(mp).prepend(lbl)
  }
}

///|
/// [print_namespace ~pstate ns]
fn print_namespace(
  pstate~ : DeclareProof?,
  ns : @kernel.DirPath,
) -> @lib.Pp raise {
  let ns = ve_dirpath_repr(ns).rev()
  // [qualified_minus n mp] returns a list of qualifiers representing [mp]
  // except the [n] first (in the concrete syntax order). The idea is that
  // if [mp] matches [ns], then [qualified_minus mp (length ns)] will be the
  // correct representation of [mp] assuming [ns] is imported.
  // precondition: [mp] matches some namespace of length [n]
  let qualified_minus = (n : Int32, mp : @kernel.ModPath) => {
    let l = ve_list_of_modulepath(mp).rev()
    if n > l.length() {
      raise Failure("List.chop")
    }
    l.drop(n)
  }
  let print_list = (l : @list.List[String]) => {
    @lib.prlist_with_sep(() => @lib.str("."), @lib.str, l)
  }
  let print_kn = (kn : @kernel.KerName) => {
    let qn = qualified_minus(ns.length(), kn.modpath).concat(
      @list.singleton(kn.label),
    )
    print_list(qn)
  }
  let print_constant = (k : @kernel.KerName, body : @kernel.ConstantBody) => {
    // FIXME: universes
    let t = body.const_type
    let (sigma, env) = get_current_or_global_context(pstate~)
    let pt = @printing.pr_type_env(env, sigma, t)
    print_kn(k) + @lib.str(":") + @lib.spc() + pt
  }
  let matches = (mp : @kernel.ModPath) => {
    match ve_match_modulepath(ns, mp) {
      Some(Empty) => true
      _ => false
    }
  }
  let constants_in_namespace = @library.Global::env().fold_constants(
    (c, body, acc) => {
      let kn = c
      if matches(kn.modpath) {
        acc + @lib.fnl() + @lib.hov(2, print_constant(kn, body))
      } else {
        acc
      }
    },
    @lib.str(""),
  )
  print_list(ns) + @lib.str(":") + @lib.fnl() + constants_in_namespace
}

///|
/// [Conv_oracle.fold_strategy f oracle accu]
fn[A] ve_fold_strategy(
  f : (@kernel.Evaluable, @kernel.OracleLevel, A) -> A,
  oracle : @kernel.Oracle,
  accu : A,
) -> A {
  let mut accu = accu
  for b in @kernel.id_map_bindings(oracle.var_opacity) {
    accu = f(EvalVarRef(b.0), b.1, accu)
  }
  for cst, lvl in oracle.cst_opacity {
    accu = f(EvalConstRef(cst), lvl, accu)
  }
  for p, lvl in oracle.prj_opacity {
    accu = f(EvalProjectionRef(p), lvl, accu)
  }
  accu
}

///|
/// [print_strategy r]
fn print_strategy(r : @interp.OrByNotation[@library.Qualid]?) -> @lib.Pp raise {
  let pr_level = (l : @kernel.OracleLevel) => {
    match l {
      Expand => @lib.str("expand")
      Level(0) => @lib.str("transparent")
      Level(n) => @lib.str("level") + @lib.spc() + @lib.int(n)
      Opaque => @lib.str("opaque")
    }
  }
  let pr_strategy = (p : (@kernel.GlobRef, @kernel.OracleLevel)) => {
    let (ref_, lvl) = p
    let pl = pr_level(lvl)
    @printing.pr_global(ref_) + @lib.str(" : ") + pl
  }
  let oracle = @library.Global::env().oracle()
  match r {
    None => {
      let fold = (
        key : @kernel.Evaluable,
        lvl : @kernel.OracleLevel,
        acc : (
          @list.List[(@kernel.GlobRef, @kernel.OracleLevel)],
          @list.List[(@kernel.GlobRef, @kernel.OracleLevel)],
          @list.List[(@kernel.GlobRef, @kernel.OracleLevel)],
        ),
      ) => {
        let (vacc, cacc, pacc) = acc
        match key {
          EvalVarRef(id) => (vacc.prepend((VarRef(id), lvl)), cacc, pacc)
          EvalConstRef(cst) => (vacc, cacc.prepend((ConstRef(cst), lvl)), pacc)
          EvalProjectionRef(p) =>
            (
              vacc,
              cacc,
              pacc.prepend(
                (
                  ConstRef(@library.Global::env().projection_repr_constant(p)),
                  lvl,
                ),
              ),
            )
        }
      }
      let (var_lvl, cst_lvl, prj_lvl) = ve_fold_strategy(
        fold,
        oracle,
        (@list.List([]), @list.List([]), @list.List([])),
      )
      let var_msg = if var_lvl.is_empty() {
        @lib.mt()
      } else {
        @lib.str("Variable strategies") +
        @lib.fnl() +
        @lib.hov(0, ve_prlist_with_sep(@lib.fnl, pr_strategy, var_lvl)) +
        @lib.fnl()
      }
      let cst_msg = if cst_lvl.is_empty() {
        @lib.mt()
      } else {
        @lib.str("Constant strategies") +
        @lib.fnl() +
        @lib.hov(0, ve_prlist_with_sep(@lib.fnl, pr_strategy, cst_lvl))
      }
      let prj_msg = if prj_lvl.is_empty() {
        @lib.mt()
      } else {
        @lib.str("Projection strategies") +
        @lib.fnl() +
        @lib.hov(0, ve_prlist_with_sep(@lib.fnl, pr_strategy, prj_lvl))
      }
      var_msg + cst_msg + prj_msg
    }
    Some(r) => {
      let r = @interp.smart_global(r)
      let key : @kernel.Evaluable = match r {
        VarRef(id) => EvalVarRef(id)
        ConstRef(cst) => EvalConstRef(cst)
        IndRef(_) | ConstructRef(_) =>
          @lib.user_err(@lib.str("The reference is not unfoldable."))
      }
      let lvl = oracle.get_strategy(key)
      pr_strategy((r, lvl))
    }
  }
}

///|
/// [print_height r]
fn print_height(r : @interp.OrByNotation[@library.Qualid]?) -> @lib.Pp raise {
  let pr_height = (ref_ : @kernel.KerName) => {
    let env = @library.Global::env()
    let cb = env.lookup_constant(ref_)
    let dh = match cb.const_def_height {
      None => @lib.user_err(@lib.str("The reference is not unfoldable."))
      Some(h) => @lib.int(h)
    }
    @printing.pr_constant(env, ref_) + @lib.str(" : ") + dh
  }
  match r {
    None => {
      let env = @library.Global::env()
      let pr_height_acc = (
        kn : @kernel.KerName,
        cb : @kernel.ConstantBody,
        acc : @lib.Pp,
      ) => {
        match cb.const_def_height {
          None => acc
          Some(def_h) =>
            @printing.pr_constant(env, kn) +
            @lib.str(" : ") +
            @lib.int(def_h) +
            @lib.fnl() +
            acc
        }
      }
      env.fold_constants(pr_height_acc, @lib.mt())
    }
    Some(r) => {
      let r = @interp.smart_global(r)
      match r {
        ConstRef(cst) => pr_height(cst)
        VarRef(_) =>
          @lib.user_err(
            @lib.str("Definitional heights are not computed for variables."),
          )
        IndRef(_) | ConstructRef(_) =>
          @lib.user_err(@lib.str("The reference is not unfoldable."))
      }
    }
  }
}

///|
/// [print_registered ()]
fn print_registered() -> @lib.Pp raise {
  let pr_lib_ref = (p : (String, @kernel.GlobRef)) => {
    let (s, r) = p
    @printing.pr_global(r) + @lib.str(" registered as ") + @lib.str(s)
  }
  @lib.hov(
    0,
    ve_prlist_with_sep(
      @lib.fnl,
      pr_lib_ref,
      @list.List(@library.get_lib_refs()),
    ),
  )
}

///|
/// [print_registered_schemes ()]
fn print_registered_schemes() -> @lib.Pp raise {
  let schemes = @pretyping.all_schemes()
  let pr_one_scheme = (key : @kernel.GlobRef, p : (String, @kernel.GlobRef)) => {
    let (kind, c) = p
    let pk = @printing.pr_global(key)
    @printing.pr_global(c) +
    @lib.str(" registered as ") +
    @lib.str(kind) +
    @lib.str(" for ") +
    pk
  }
  let pr_schemes_of_ref = (
    p : (@kernel.GlobRef, @sorted_map.SortedMap[String, @kernel.GlobRef]),
  ) => {
    let (key, schemes) = p
    ve_prlist_with_sep(
      @lib.fnl,
      x => pr_one_scheme(key, x),
      @list.List(@kernel.id_map_bindings(schemes)),
    )
  }
  // [GlobRef.Map.bindings]: the reverse of the iteration order
  let bindings = @list.List::from_iter(schemes.iter()).rev()
  @lib.hov(0, ve_prlist_with_sep(@lib.fnl, pr_schemes_of_ref, bindings))
}

///|
/// [dump_universes output g]
fn ve_dump_universes(
  output : (@kernel.ConstraintKind, @kernel.Level, @kernel.Level) -> Unit raise,
  g : @sorted_map.SortedMap[@kernel.Level, @lib.AcyclicGraphNode[@kernel.Level]],
) -> Unit raise {
  for u, arc in g {
    match arc {
      Node(ltle) =>
        for v, strict in ltle {
          let typ : @kernel.ConstraintKind = if strict { Lt } else { Le }
          output(typ, u, v)
        }
      Alias(v) => output(Eq, u, v)
    }
  }
}

///|
/// The writer used by [dump_universes_gen] (see the file header).
let ve_dump_universes_writer : Ref[(String, String) -> Unit raise] = Ref(fn(
  _,
  _,
) {
  abort(
    "Vernacentries.dump_universes_gen: no file system installed; use @vernac.set_dump_universes_writer",
  )
})

///|
/// Install the function writing the file of [Print Universes "file"]: it
/// receives the requested file name (as typed by the user, before
/// [System.get_output_path]) and the contents; it is responsible for
/// resolving the output path, creating the directory and raising the
/// errors of [open_out].
pub fn set_dump_universes_writer(w : (String, String) -> Unit raise) -> Unit {
  ve_dump_universes_writer.val = w
}

///|
/// [Filename.check_suffix]
fn ve_check_suffix(s : String, suff : String) -> Bool {
  s.has_suffix(suff)
}

///|
/// [dump_universes_gen prl g s]
fn ve_dump_universes_gen(
  prl : (@kernel.Level) -> String,
  g : @sorted_map.SortedMap[@kernel.Level, @lib.AcyclicGraphNode[@kernel.Level]],
  s : String,
) -> @lib.Pp raise {
  let output = StringBuilder()
  let is_dot = ve_check_suffix(s, ".dot") || ve_check_suffix(s, ".gv")
  // the lazy unit is to handle errors while printing the first line
  let init = Ref(false)
  let output_constraint : (@kernel.ConstraintKind, String, String) -> Unit = if is_dot {
    fn(kind, left, right) {
      if !init.val {
        output.write_string("digraph universes {\n")
        init.val = true
      }
      match kind {
        Lt =>
          output.write_string(
            "  \"" + right + "\" -> \"" + left + "\" [style=bold];\n",
          )
        Le =>
          output.write_string(
            "  \"" + right + "\" -> \"" + left + "\" [style=solid];\n",
          )
        Eq =>
          output.write_string(
            "  \"" + left + "\" -> \"" + right + "\" [style=dashed];\n",
          )
      }
    }
  } else {
    fn(kind, left, right) {
      let kind = match kind {
        Lt => "<"
        Le => "<="
        Eq => "="
      }
      output.write_string(left + " " + kind + " " + right + " ;\n")
    }
  }
  let output_constraint : (@kernel.ConstraintKind, @kernel.Level, @kernel.Level) -> Unit raise = (
    k,
    l,
    r,
  ) => {
    let r = prl(r)
    let l = prl(l)
    output_constraint(k, l, r)
  }
  ve_dump_universes(output_constraint, g)
  // [close ()]: the [digraph] header was printed iff a constraint was
  if is_dot && init.val {
    output.write_string("}\n")
  }
  (ve_dump_universes_writer.val)(s, output.to_string())
  @lib.str("Universes written to file \"") + @lib.str(s) + @lib.str("\".")
}

///|
/// [universe_subgraph kept g] restricts [g] to the universes [kept] and the
/// constraints between them, as [Print Universes Subgraph].
pub fn universe_subgraph(
  kept : @list.List[DebugUnivName],
  univ : @kernel.UGraph,
) -> @kernel.UGraph raise {
  let parse = (q : DebugUnivName) => {
    match q {
      NamedUniv(q) =>
        @kernel.Level::make(
          @library.Nametab::locate_universe(q) catch {
            e =>
              match @lib.Loc::strip(e) {
                @library.NotFound =>
                  @lib.user_err(
                    loc?=q.loc,
                    @lib.str("Undeclared universe ") +
                    @library.pr_qualid(q) +
                    @lib.str("."),
                  )
                _ => raise e
              }
          },
        )
      RawUniv({ v: s, loc, }) => {
        let (dp, i) = match s.split(":").collect() {
          [dp, i] => (dp.to_owned(), i.to_owned())
          _ => @lib.user_err(loc?, @lib.str("Invalid raw universe."))
        }
        let dp = @library.dirpath_of_string(dp)
        let i = match dbgh_int_of_string_opt(i) {
          Some(i) => i.to_int()
          None => @lib.user_err(loc?, @lib.str("Invalid raw universe."))
        }
        let u = @kernel.UGlobal::make(dp, "", i)
        let u = @kernel.Level::make(u)
        match
          univ.check_declared_universes(@sorted_set.SortedSet::singleton(u)) {
          Ok(_) => u
          Err(_) =>
            @lib.user_err(
              loc?,
              @lib.str("Undeclared universe ") + u.raw_pr() + @lib.str("."),
            )
        }
      }
    }
  }
  let kept = kept.fold(init=@sorted_set.SortedSet::empty(), (kept, q) => {
    kept.insert(parse(q))
  })
  // Set is always part of the graph: keeping it reports the constraints
  // between the kept universes and Set, in particular equalities.
  let csts = univ.constraints_for(kept=kept.insert(@kernel.Level::set()))
  let mut newgraph = @kernel.UGraph::initial()
  for u in kept {
    let strict = univ.check_constraint({ left: @kernel.Level::set(), kind: Lt, right: u, })
    newgraph = newgraph.add_universe(u, strict~)
  }
  newgraph.merge_constraints(csts)
}

///|
/// [sort_universes g]
fn ve_sort_universes(
  g : @sorted_map.SortedMap[@kernel.Level, @lib.AcyclicGraphNode[@kernel.Level]],
) -> @sorted_map.SortedMap[@kernel.Level, @lib.AcyclicGraphNode[@kernel.Level]] {
  let find = (u : @kernel.Level) => {
    match g.get(u) {
      Some(n) => n
      None => abort("Not_found")
    }
  }
  fn normalize(u : @kernel.Level) -> @kernel.Level {
    match find(u) {
      Alias(u) => normalize(u)
      Node(_) => u
    }
  }

  let get_next = (u : @kernel.Level) => {
    match find(u) {
      Alias(_) => abort("assert false") // nodes are normalized
      Node(ltle) => ltle
    }
  }
  // Compute the longest chain of Lt constraints from Set to any universe
  let mut accu : @sorted_map.SortedMap[@kernel.Level, Int32] = @sorted_map.SortedMap::empty()
  let mut todo : @list.List[(@kernel.Level, Int32)] = @list.singleton(
    (normalize(@kernel.Level::set()), 0),
  )
  while todo is More((u, n), tail=rest) {
    todo = rest
    guard normalize(u) == u else { abort("assert false") }
    let n = match accu.get(u) {
      Some(m) => if m < n { Some(n) } else { None }
      None => Some(n)
    }
    match n {
      None => ()
      Some(n) => {
        accu = accu.insert(u, n)
        let next = get_next(u)
        for v, lt in next {
          let v = normalize(v)
          todo = if lt {
            todo.prepend((v, n + 1))
          } else {
            todo.prepend((v, n))
          }
        }
      }
    }
  }
  // Only contains normalized nodes
  let levels = accu
  let max_level = levels.fold(init=0, (acc, _, n) => {
    if n > acc {
      n
    } else {
      acc
    }
  })
  let dummy_mp = @kernel.DirPath::make(["Type"])
  let ulevels = Array::makei(max_level, i => {
    @kernel.Level::make(@kernel.UGlobal::make(dummy_mp, "", i))
  })
  // Add the normal universes
  let mut cur : @kernel.Level = @kernel.Level::set()
  let mut ans : @sorted_map.SortedMap[
    @kernel.Level,
    @lib.AcyclicGraphNode[@kernel.Level],
  ] = @sorted_map.SortedMap::empty()
  for u in ulevels {
    ans = ans.insert(cur, Node(@sorted_map.SortedMap::singleton(u, true)))
    cur = u
  }
  let ulevels : Array[@kernel.Level] = [@kernel.Level::set(), ..ulevels]
  // Add alias pointers
  for u, _ in g {
    if !u.is_set() {
      let n = match levels.get(normalize(u)) {
        Some(n) => n
        None => abort("Not_found")
      }
      ans = ans.insert(u, Alias(ulevels[n]))
    }
  }
  ans
}

///|
/// [constraint_source]
priv enum VeConstraintSource {
  VeGlobRef(@kernel.GlobRef)
  VeLibrary(@kernel.DirPath)
}

///|
/// [constraint_sources]: the [edges] give the edges of the graph. For
/// [u <= v] and [u < v] we have [u |-> v |-> gref, k], for [u = v] we have
/// both directions. When there are edges with different constraint types
/// between the same univs (eg [u < v] and [u <= v]) we keep the strictest
/// one (either [<] or [=], NB we can't get both at the same time).
priv struct VeConstraintSources {
  edges : @sorted_map.SortedMap[
    @kernel.Level,
    @sorted_map.SortedMap[
      @kernel.Level,
      (VeConstraintSource, @kernel.ConstraintKind),
    ],
  ]
}

///|
/// [empty_sources]
fn ve_empty_sources() -> VeConstraintSources {
  { edges: @sorted_map.SortedMap::empty(), }
}

///|
/// [mk_sources ()]
fn ve_mk_sources() -> VeConstraintSources {
  let srcs = constraint_sources()
  let pick_stricter_constraint = (
    v : (VeConstraintSource, @kernel.ConstraintKind),
    v_ : (VeConstraintSource, @kernel.ConstraintKind),
  ) => {
    match (v.1, v_.1) {
      (Le, Lt) | (Le, Eq) => v_
      (Lt, Le) | (Eq, Le) => v
      // same: prefer [v] (the older refs are encountered last, and fallback
      // libraries first)
      (Le, Le) | (Lt, Lt) | (Eq, Eq) => v
      // XXX don't assert in case of type in type?
      (Lt, Eq) | (Eq, Lt) => abort("assert false")
    }
  }
  let add_edge_unidirectional = (
    cst : (@kernel.Level, @kernel.ConstraintKind, @kernel.Level),
    ref_ : VeConstraintSource,
    edges : @sorted_map.SortedMap[
      @kernel.Level,
      @sorted_map.SortedMap[
        @kernel.Level,
        (VeConstraintSource, @kernel.ConstraintKind),
      ],
    ],
  ) => {
    let (u, k, v) = cst
    let uedges = edges.get(u).unwrap_or(@sorted_map.SortedMap::empty())
    let e = match uedges.get(v) {
      None => (ref_, k)
      Some(v_) => pick_stricter_constraint((ref_, k), v_)
    }
    edges.insert(u, uedges.insert(v, e))
  }
  let add_edge = (
    cst : @kernel.UnivConstraint,
    ref_ : VeConstraintSource,
    edges : @sorted_map.SortedMap[
      @kernel.Level,
      @sorted_map.SortedMap[
        @kernel.Level,
        (VeConstraintSource, @kernel.ConstraintKind),
      ],
    ],
  ) => {
    let { left: u, kind: k, right: v, } = cst
    let edges = add_edge_unidirectional((u, k, v), ref_, edges)
    if k == Eq {
      add_edge_unidirectional((v, k, u), ref_, edges)
    } else {
      edges
    }
  }
  let mut edges = @sorted_map.SortedMap::empty()
  let libs = Library::loaded_libraries()
  for dp in libs {
    let (_, { constraints: univ_csts, .. }) = @kernel.univs_of_library(
      Library::library_compiled(dp),
    )
    for cst in univ_csts {
      edges = add_edge(cst, VeLibrary(dp), edges)
    }
  }
  for p in srcs {
    let (ref_, csts) = p
    for cst in csts {
      edges = add_edge(cst, VeGlobRef(ref_), edges)
    }
  }
  { edges, }
}

///|
/// [search src ~target k ~source]: we are looking for a path from [source]
/// to [target]. If [k] is [Lt] the path must contain at least one [Lt]. If
/// [k] is [Eq] the path must contain no [Lt]. [visited] is a map which for
/// each level we have visited says if the path had enough [Lt] (always
/// true if the original [k] is [Le] or [Eq]).
fn ve_search_path(
  src : VeConstraintSources,
  target~ : @kernel.Level,
  k : @kernel.ConstraintKind,
  source~ : @kernel.Level,
) -> @list.List[(@kernel.ConstraintKind, @kernel.Level, VeConstraintSource)]? {
  let mut visited : @sorted_map.SortedMap[@kernel.Level, Bool] = @sorted_map.SortedMap::empty()
  let mut todo : @list.List[
    (
      @kernel.Level,
      @kernel.ConstraintKind,
      @list.List[(@kernel.ConstraintKind, @kernel.Level, VeConstraintSource)],
    ),
  ] = @list.singleton((source, k, @list.List([])))
  let mut next_todo : @list.List[
    (
      @kernel.Level,
      @kernel.ConstraintKind,
      @list.List[(@kernel.ConstraintKind, @kernel.Level, VeConstraintSource)],
    ),
  ] = @list.List([])
  while true {
    match (todo, next_todo) {
      (Empty, Empty) => break
      (_, More(_, ..)) => {
        todo = next_todo
        next_todo = @list.List([])
      }
      (More((source, k, revpath), tail=rest), _) => {
        todo = rest
        let is_visited = match visited.get(source) {
          None => false
          Some(has_enough_lt) =>
            if has_enough_lt {
              true
            } else {
              // original k was [Lt], if current k is also [Lt] we have no
              // new info on this path
              k == Lt
            }
        }
        if !is_visited {
          visited = visited.insert(source, k != Lt)
          let succs = src.edges
            .get(source)
            .unwrap_or(@sorted_map.SortedMap::empty())
          for u, e in succs {
            let (ref_, k_) = e
            if k == Eq && k_ == Lt {
              // no point searching for a loop involving [u]
              visited = visited.insert(u, true)
            } else {
              let next_k : @kernel.ConstraintKind = if k == Lt && k_ == Lt {
                Le
              } else {
                k
              }
              let revpath = revpath.prepend((k_, u, ref_))
              if u == target && next_k != Lt {
                // [raise (Found revpath)]
                return Some(revpath.rev())
              } else {
                next_todo = next_todo.prepend((u, next_k, revpath))
              }
            }
          }
        }
      }
    }
  }
  None
}

///|
/// [search src (u,k,v)]
fn ve_search(
  src : VeConstraintSources,
  cst : (@kernel.Level, @kernel.ConstraintKind, @kernel.Level),
) -> @list.List[(@kernel.ConstraintKind, @kernel.Level, VeConstraintSource)]? {
  let (u, k, v) = cst
  let path = ve_search_path(src, source=u, k, target=v)
  match path {
    None => None
    Some(path) =>
      if k == Eq && !path.all(p => p.0 == Eq) {
        let path_ = ve_search_path(src, source=v, k, target=u)
        match path_ {
          None => None
          Some(path_) => Some(path.concat(path_))
        }
      } else {
        Some(path)
      }
  }
}

///|
/// [find_source (u,k,v) src]
fn ve_find_source(
  cst : (@kernel.Level, @kernel.ConstraintKind, @kernel.Level),
  src : VeConstraintSources,
) -> @list.List[(@kernel.ConstraintKind, @kernel.Level, VeConstraintSource)] {
  let (u, k, _) = cst
  if u.is_set() && k == Lt {
    @list.List([])
  } else {
    ve_search(src, cst).unwrap_or(@list.List([]))
  }
}

///|
/// [pr_constraint_source]
fn ve_pr_constraint_source(s : VeConstraintSource) -> @lib.Pp raise {
  match s {
    VeGlobRef(ref_) =>
      @printing.pr_global(ref_) catch {
        // global in a module type or functor
        @library.NotFound => ref_.print()
      }
    VeLibrary(dp) =>
      @lib.str("library ") +
      @library.pr_qualid(
        @library.Nametab::shortest_qualid_of_module(MPfile(dp)),
      )
  }
}

///|
/// [pr_source_path prl u src]
fn ve_pr_source_path(
  prl : (@kernel.Level) -> @lib.Pp,
  u : @kernel.Level,
  src : @list.List[(@kernel.ConstraintKind, @kernel.Level, VeConstraintSource)],
) -> @lib.Pp raise {
  if src.is_empty() {
    @lib.mt()
  } else {
    let pr_rel = (k : @kernel.ConstraintKind) => {
      match k {
        Eq => @lib.str("=")
        Lt => @lib.str("<")
        Le => @lib.str("<=")
      }
    }
    let pr_one = (
      x : (@kernel.ConstraintKind, @kernel.Level, VeConstraintSource),
    ) => {
      let (k, v, ref_) = x
      let pv = prl(v)
      let ps = ve_pr_constraint_source(ref_)
      @lib.spc() +
      @lib.h(
        pr_rel(k) + @lib.surround(@lib.str("from ") + ps) + @lib.spc() + pv,
      )
    }
    let pone = ve_prlist_with_sep(@lib.mt, pr_one, src)
    @lib.spc() + @lib.surround(@lib.str("because") + @lib.spc() + prl(u) + pone)
  }
}

///|
/// [pr_pmap sep pr map]: the bindings sorted by [Level.compare].
fn[V] ve_pr_pmap(
  sep : () -> @lib.Pp,
  pr : ((@kernel.Level, V)) -> @lib.Pp raise,
  map : @sorted_map.SortedMap[@kernel.Level, V],
) -> @lib.Pp raise {
  let l = @kernel.level_map_bindings(map)
  l.sort_by((a, b) => @kernel.Level::raw_compare(a.0, b.0))
  ve_prlist_with_sep(sep, pr, @list.List(l))
}

///|
/// [pr_arc srcs prl]
fn ve_pr_arc(
  srcs : VeConstraintSources,
  prl : (@kernel.Level) -> @lib.Pp,
  arc : (@kernel.Level, @lib.AcyclicGraphNode[@kernel.Level]),
) -> @lib.Pp raise {
  match arc {
    (u, Node(ltle)) =>
      if ltle.is_empty() {
        @lib.mt()
      } else {
        let body = ve_pr_pmap(
          @lib.spc,
          p => {
            let (v, strict) = p
            let k : @kernel.ConstraintKind = if strict { Lt } else { Le }
            let src = ve_find_source((u, k, v), srcs)
            let psrc = ve_pr_source_path(prl, u, src)
            @lib.hov(
              2,
              (if strict { @lib.str("< ") } else { @lib.str("<= ") }) +
              prl(v) +
              psrc,
            )
          },
          ltle,
        )
        prl(u) + @lib.str(" ") + @lib.v(0, body) + @lib.fnl()
      }
    (u, Alias(v)) => {
      let src = ve_find_source((u, Eq, v), srcs)
      let psrc = ve_pr_source_path(prl, u, src)
      prl(u) + @lib.str(" = ") + prl(v) + psrc + @lib.fnl()
    }
  }
}

///|
/// [pr_universes srcs prl g]
fn ve_pr_universes(
  srcs : VeConstraintSources,
  prl : (@kernel.Level) -> @lib.Pp,
  g : @sorted_map.SortedMap[@kernel.Level, @lib.AcyclicGraphNode[@kernel.Level]],
) -> @lib.Pp raise {
  ve_pr_pmap(@lib.mt, arc => ve_pr_arc(srcs, prl, arc), g)
}

///|
/// [print_universes { sort; subgraph; with_sources; file }]
fn print_universes(pu : PrintUniverses) -> @lib.Pp raise {
  let { sort, subgraph, with_sources, file, } = pu
  let univ = @library.Global::universes()
  let univ = match subgraph {
    None => univ
    Some(g) => universe_subgraph(g, univ)
  }
  let univ = univ.repr()
  let univ = if sort { ve_sort_universes(univ) } else { univ }
  let pr_remaining = if @library.Global::is_joined_environment() {
    @lib.mt()
  } else {
    @lib.str("There may remain asynchronous universe constraints")
  }
  let prl = (l : @kernel.Level) => @engine.pr_level_with_global_universes(l)
  match file {
    None => {
      let with_sources = match (with_sources, subgraph) {
        (Some(b), _) => b
        (_, None) => false
        (_, Some(_)) => true
      }
      let srcs = if with_sources { ve_mk_sources() } else { ve_empty_sources() }
      ve_pr_universes(srcs, prl, univ) + pr_remaining
    }
    Some(s) =>
      ve_dump_universes_gen(u => @lib.string_of_ppcmds(prl(u)), univ, s)
  }
}

///|
/// [print_sorts ()]
fn print_sorts() -> @lib.Pp {
  let qualities = @list.List::from_iter(
    @library.Global::elim_graph().domain().iter(),
  )
  let prq = (q : @kernel.Quality) => @engine.pr_quality_with_global_universes(q)
  @lib.prlist_with_sep(@lib.spc, prq, qualities)
}

///|
/// Registrations made by top-level [let]s of this file (a [let] that is
/// never read is not evaluated: see [@clib.keep_alive]).
fn init {
  @clib.keep_alive(ve_def_attributes_observer)
  @clib.keep_alive(ve_warn_declaration_outside_section)
}
