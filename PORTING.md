# Porting notes

This file tracks the port of the Rocq Prover sources (`.repos/rocq`, OCaml)
to MoonBit, module by module, and records every place where the MoonBit code
deliberately differs from upstream.

## Layout

Each upstream directory becomes a MoonBit package under `src/`, and each
upstream `foo.ml` becomes `foo.mbt` (sometimes split into several files when
it is large). Public functions keep their OCaml names in `snake_case`; OCaml
module-level functions on a type become methods (`Env::whd_all`,
`UGraph::check_leq`) when that avoids name clashes inside a package.

| Upstream      | Package            | Status |
|---------------|--------------------|--------|
| `clib/`       | `src/clib`         | ported |
| `lib/`        | `src/lib`          | ported |
| `gramlib/`    | `src/gramlib`      | ported |
| `kernel/`     | `src/kernel`       | ported (no VM/native) |
| `library/`    | `src/library`      | ported |
| `engine/`     | `src/engine`       | in progress |
| `pretyping/`  | `src/pretyping`    | ported (no nativenorm/vnorm) |
| `interp/`, `parsing/`, `printing/`, `tactics/`, `vernac/`, `stm/`, `sysinit/`, `toplevel/`, `plugins/` | — | not started |
| `proofs/`    | `src/proofs`       | ported |
| `coqpp/`      | `src/coqpp`        | ported (emits MoonBit; see `src/coqpp/README.md`) |
| `ide/` (CoqIDE) | — | out of scope |

### Kernel

Ported: names, univ/sorts/uvars/qgraph, constr, vars, context, term,
esubst, environ, declarations, declareops, retroknowledge, cPrimitives,
uint63, float64, pstring, parray, primred, redFlags, conv_oracle,
cClosure, conversion, reduction, type_errors, inductive (including the
guard checker), typeops, relevanceops, inferCumulativity, cooking,
section, discharge, entries, constant_typing.

Also ported: uGraph, mod_subst, mod_declarations, modops, subtyping,
indTyping, indtypes, mod_typing, safe_typing.

Not ported: nativelib/vm* (see below).

## Deliberate differences

### Whole port

- **Errors.** OCaml exceptions become MoonBit `suberror`s for errors that
  callers handle (`TypeError`, `InductiveError`, `UserError`,
  `NotConvertible`, ...). Anomalies (`CErrors.anomaly`, `assert false`,
  `Invalid_argument` on internal invariants) become `abort`.
- **Higher-order functions.** Traversals and other functions taking
  callbacks (`Constr.map`/`fold`/`iter`(`_with_binders`), `compare_head_gen*`,
  `Context` declaration maps, `Environ` folds, `EConstr.map`/`fold`/`iter`,
  the `Termops` full-binder traversals, `Evd` maps/folds, `CArray`, `SList`,
  `CAst`, ...) are error-polymorphic: callbacks have type `... raise?` and
  the function is `raise?`, so a raising callback propagates its error out of
  the traversal as an OCaml exception does, and a non-raising callback gives
  a non-raising call. MoonBit infers one error type for all the `raise?`
  callbacks of a call, in argument order, and an arrow lambda that does not
  raise is inferred as non-raising: when a non-raising callback (typically
  the binder function `g` of a `*_with_binders` traversal) precedes a
  raising one, bind it with an explicit type first
  (`let g : (Int) -> Int raise E = k => k + 1`). Closures stored in records
  (`EvarHandler`, `TestingFunction`, ...) and lazy values cannot be
  error-polymorphic; `DAst.map` therefore keeps a non-raising function (see
  `src/pretyping/glob_ops.mbt` for its eager raising counterparts).
- **Optional arguments.** `?evars`, `?l2r` etc. become MoonBit optional
  arguments (`evars? : EvarHandler`), usually placed last.

### Kernel

- **Names.** `Constant.t` and `MutInd.t` are a single `KerName`: there is no
  user/canonical pair, and equality is structural. Canonical-name checks
  (`Typeops.check_constant`, `check_mind`) are therefore trivial, and
  delta-resolution of canonical names collapses to the identity.
- **Hash-consing uses strong tables.** `clib/hashset.mbt` and
  `clib/hashcons.mbt` port `Hashset`/`Hashcons`, with the same hash
  formulas as OCaml computed on 32-bit `Int`. MoonBit has no weak
  references or ephemerons, so the tables hold their elements strongly:
  memory only grows until `@clib.clear_hashcons_tables()` (or
  `Hashset::clear` on one table) is called. Clearing is always sound, since
  it only loses sharing; nothing calls it automatically. The kernel
  `hcons` functions (Names, Sorts, Univ, UVars, `Constr.hcons`,
  `Declareops.hcons_const_body`/`hcons_mind`, the `Mod_declarations` ones)
  are applied at the same places as in OCaml: `Safe_typing` (adding
  constants outside sections, opaque bodies, inductives without hyps,
  modules and module types). `Constr::hash` is the hash computed by
  `Constr::hcons`.
- **HConstr.** `kernel/hconstr.mbt` ports `HConstr`: every node carries a
  unique tag, its hash and a refcount (the number of occurrences in the
  term). It is built per call of `Typeops.infer`/`infer_type`, whose
  `execute` uses an `HConstr` table to type every shared subterm once.
  Deviation: a `Rel` that is unbound in the environment gets a fresh
  identity instead of an anomaly, so `infer` still reports the
  `UnboundRel` type error. `Constant_typing.infer_definition` and
  `check_delayed` also return the `HConstr` of the body, as in OCaml, so
  `Safe_typing` can hash-cons it without traversing the term again.
- **Closures.** `CClosure.fconstr` is a mutable struct
  `{ mut mark, mut term }` for call-by-need sharing. The GADT-typed
  `depth`/`escape` machinery of the rewrite-rule matcher is replaced by
  functions returning `(FConstr, Stack)?`.
- **Conversion.** The universe-state parameter of `Conversion.generic_conv`
  is a type parameter `[S, E]`; the error payload is carried in a shared
  cell instead of an exception argument.
- **Type errors** are specialised to kernel terms (OCaml parameterises them
  so the pretyper can reuse them with `EConstr`).
- **Casts.** There is no bytecode VM and no native compiler, so `VMcast`
  and `NATIVEcast` are checked with the default conversion, and
  `Vconv`/`Nativeconv`, `vm*.ml`, `native*.ml`, `genlambda.ml` and the C
  bytecode interpreter (`kernel/byterun`) are not ported.
- **Opaque proofs.** `Opaqueproof.opaque` (an indirect handle into a
  per-library table, with delayed substitutions and discharges) is
  represented by an `OpaqueProof` record holding the body directly;
  discharge and substitution are applied eagerly. The result is the same,
  but proofs are not loaded lazily.
- **Primitive floats.** `Float64.of_string` is not ported yet; printing
  (`%h`, `%.17g`) and all arithmetic are bit-exact ports.
- **Opaque table in `safe_typing`.** Handles map to the `OpaqueProof`
  records they created (and the records derived from them by section
  discharge, with a closure re-cooking the filled body), so a delayed proof
  can be filled after its section is closed.
- **Library digests.** `vodigest` is an opaque string supplied by the
  library layer; the kernel only compares digests.
- **Template polymorphism.** The `default:Sorts.t -> template_univ` closures
  of `Inductive.param_univs` are `(Sort) -> TemplateUniv raise TypeError`.

## Tests

Each package has `*_test.mbt` files; run them with

```
moon test
```

Kernel tests build small environments by hand (natural numbers, streams,
records) and check typing, conversion, reduction, guard checking and
discharge against the expected results of the OCaml implementation.

### Library

- `DirPath` stores its identifiers outermost-first (`Corelib.Init.Nat` is
  `["Corelib", "Init", "Nat"]`), the reverse of OCaml's `DirPath.repr`;
  list operations in `libnames`/`nametab` are adjusted accordingly.
- `Summary` keeps one registry per stage, keyed by `@clib.Dyn` tags;
  frozen states are immutable maps. `Summary.ref` is `Summary::ref_`.
- `Libobject` objects are stored as `@clib.Dyn` values with untyped
  closures recovered from a per-tag declaration table.
- OCaml functors (`Nametab.Make`, `Goptions.MakeTable`, ...) become generic
  types or functions returning records of closures.
- OCaml modules whose function names clash inside the package are
  namespaces: `Global::env()`, `Lib::add_leaf(..)`; `Lib.Synterp` /
  `Lib.Interp` are `LibSynterp` / `LibInterp` (the `StagedLib` functor is a
  record of closures). `Rocqlib`/`Coqlib` functions are top-level
  (`register_ref`, `lib_ref`, `has_ref`, ...).
- `Global.export` / `Global.import` are `Global::export_` / `Global::import_`
  (reserved words); there is no VM/native segment. `Global.constant_of_kn`
  and `mind_of_kn` are the identity (names are plain `KerName`s).
  `Global.lookup_named`/`lookup_module`/`lookup_modtype` raise `NotFound`;
  `lookup_constant`/`lookup_mind` abort like their kernel counterparts.
- `Lib` segments are immutable `@list.List`s (most recent first); the
  classified objects of a closed module/library are arrays, oldest first.
  `Lib::sections_are_opened` returns `false` when Lib is not initialized
  (OCaml: `assert false`). `Lib.add_leaf` on an uninitialized Lib is an
  anomaly as in OCaml, so tests start a compilation unit first.

### Engine: termops, namegen, evarutil, tactic monad, profiler

- **Tactic monad.** `Logic_monad.BackState.t` is a rank-2 CPS record in
  OCaml; MoonBit has no rank-2 types, so it is the concrete stream view
  described in the OCaml comments: `BackState[A, I, O, E]` maps an input
  state to a lazy `ListView[(A, O), E]` (`Nil(e)` or `Cons(x, e => rest)`).
  `bind` is `concat_map`, `plus` is append, `split` is pattern matching;
  alternatives are computed lazily and the state is backtracked. The
  `Logical(P)` functor becomes `LogicalState[R, W, S, U]` plus a
  `LogicalParam[W, U]` monoid record (`p_param` for the proof engine).
  `Exninfo.iexn` is `Error` (no backtrace info). `NonLogical.timeout` /
  `alloc_limit` (and so `tclTIMEOUT`, `tclALLOCLIMIT`) cannot interrupt a
  computation and always run it to completion.
- **Proofview names.** `tclFOO` is `tcl_foo`; tactic values (`shelve`,
  `give_up`, `numgoals`, ...) are functions of no argument; `init`/`return`
  are `proofview_init`/`proofview_return`; the modules `Unsafe`,
  `UnsafeRepr`, `Trace` are the namespaces `PvUnsafe`, `PvUnsafeRepr`,
  `PvTrace`; `Proofview_monad.Env` is `EnvL`; `Monad.List` is `tac_list_*`.
  Goal lists are `@list.List`s. `tclZERO` on a critical error aborts.
- **Namegen.** `Generator.t` (a GADT) is a record of operations
  (`Generator::fresh()`, `Generator::idset()`). `hdchar` returns `"zz"` for
  a global reference missing from the name table (OCaml: only in the
  debugger).
- **Termops.** Printers use `Constr::debug_print` unless a printer is
  installed with `Internal::set_print_constr`; `pr_evar_list` is
  `pr_evar_list_t`; `is_Prop`-style names are kept.
- **Evarutil.** `Util.union` results are `Result[EvarMap,
  UniverseInconsistency]`; `compare_cumulative_instances` is
  `evarutil_compare_cumulative_instances`; the type `clear_dependency_error`
  is `ClearDependencyErrorKind`.
- **Profile_tactic.** Timing is wall-clock (`@env.now()`), not CPU time; the
  XML payload of the `ltacprof_results` feedback is a string (small private
  XML printer/parser); `Stateid.is_valid` is a hook (`set_stateid_is_valid`,
  default true); the tree node field `local` is `local_` (reserved word).

### Pretyping

Ported: every module of `pretyping/` except `nativenorm` and `vnorm`
(bytecode/native compilation is out of scope), plus `tactics/indrec.ml`,
`tactics/declareScheme.ml` and the scheme-independent part of
`tactics/allScheme.ml` (in `indrec*.mbt`, used by pretyping tests).
Large modules are split into `foo.mbt`, `foo_part2.mbt`, ...;
`pretyping.ml` is `pretyping_main*.mbt` and `globEnv.ml` is `globenv.mbt`.
Every file header lists its own deviations; the main ones are:

- **Errors.** `PretypeError`, `PatternMatchingError`, `UnableToUnify`,
  `RecursionSchemeError` are `suberror`s. Locations are attached by
  wrapping in `@lib.LocatedError` (`Loc::raise_with_loc`), so handlers that
  OCaml writes on the bare exception (`TypeError` in `esearch_guard`,
  `UnableToUnify | PretypeError` in `path_convertible`, the catchable
  errors of `Cases.list_try_compile`) look through `LocatedError`.
- **Not_found.** A `Not_found` that callers catch becomes an `Option` (or a
  named `@library.NotFound` where the OCaml `try` block also covers other
  code, as in `pretype_instance`). `Cases.NotAdjustable` and
  `try_find_ind` are `Option`s; `GlobEnv.interp_ltac_variable` returns
  `None` for `Not_found`.
- **Records of functions.** The `pretyper` record has uncurried fields
  (`PretypeFn[A, R]` takes `self, args, loc, flags, tycon, env, sigma`);
  the `Default` module functions are `default_pretype_*`. The local mutually
  recursive functions of `Cases.compile` are top-level `cases_compile_*`.
- **Template polymorphism.** The bound used while pretyping template
  applications is a private struct (`PretypingTemplateBound`) instead of a
  pair of `Int.Map`s.
- **Registration.** Options (`Strict Universe Declaration`, `Program Mode`,
  `Program Cases`, ...), warnings (`non-boolean-if`,
  `unused-pattern-matching-variable`, ...), the bidirectionality-hint
  summary and the coercion path comparator (`path_convertible`) are
  registered at initialisation (top-level `let`s and `fn init`).
- **Hooks set elsewhere in OCaml.** The typeclass resolution engine
  (`Typeclasses.set_solve_all_instances`, installed by `Class_tactics`) is
  not ported; the default asserts as in OCaml, and tests install a stub.
- **Casts.** `VMcast`/`NATIVEcast` use the conversion fallbacks of
  `vm_infer_conv`/`native_infer_conv` (no VM/native compiler).
- **Not present upstream.** `interp_known_glob_level` and
  `interp_univ_constraints` do not exist in the ported version of
  `pretyping.ml` (its universe functions are `glob_level`, `glob_quality`,
  `sort` (here `glob_sort_interp`) and `instance`).

### Proofs

Ported: every module of `proofs/` (`tactypes`, `miscprint`, `goal_select`,
`logic`, `refine`, `tacmach`, `clenv` (split into `clenv.mbt` and
`clenv_part2.mbt`), `proof`, `proof_bullet`, `subproof`). Every file header
lists its own deviations; the main ones are:

- **Names.** `Proof.t` is `Proof` (functions `Proof::start`, `Proof::focus`,
  ... in OCaml argument order), `Proof.data` is `ProofData`,
  `Goal_select.t` is `GoalSelect` (`tclSELECT` is `tcl_select`),
  `Proof_bullet.t` is `Bullet` (`Bullet::put`, `Bullet::suggest`,
  `Bullet::register_behavior`), `Logic.refiner_error` is
  `RefinerErrorKind`, `Clenv.Internal` is the namespace `ClenvInternal`,
  `cannot_move_hyp.from` is `from_`, `abstract_args.using` is `using_`,
  `declare_abstract ~opaque` is `opaque_~` (reserved words).
- **Focus kinds.** `'a Proof.focus_kind` is a `@clib.DynTag[A]` of a private
  registry; the existential focus element erases the kind to the tag id and
  stores the information as a `@clib.Dyn`. `Proof.unfocus kind pr ()` has
  no trailing unit argument.
- **Errors.** `RefinerError`, `CannotMoveHyp`, `SelfReferringHyp`,
  `CannotUnfocusThisWay`, `NoSuchGoals`, `NoSuchGoal`, `FullyUnfocused`,
  `NoSuchFocus`, `SuggestNoSuchGoals`, `FailedConstraints`,
  `ProofUsingClearDependency`, `FailedBullet`, `OpenProof` and the clenv
  unification error are `suberror`s; their printers are registered in
  `fn init`. An error raised by `Bullet::suggest` inside the
  `SuggestNoSuchGoals` printer is rendered as `<in exception printer>`
  (as `CErrors.print_gen` does). `Exninfo` is dropped.
- **Hooks.** `Proof.abstract_hook` is set with `set_abstract_hook` (the
  tactics layer installs it); `Proof.end_subproof` on an `abstract` block
  aborts if it is unset (`Hook.get`).
- **Registration.** The options `Default Goal Selector`,
  `Solve Unification Constraints` and `Bullet Behavior`, and the bullet
  behaviours `None` and `Strict Subproofs`, are registered at
  initialisation.
- **Not present upstream.** This version of `clenv.ml` has no
  `clenv_fchain` (it is `clenv_instantiate`), no `clenv_refine` (the legacy
  refiner is `ClenvInternal::refiner` / `res_pf`) and no `NoSuchBinding`
  exception (binding errors are the user errors "No such bound variable"
  and "No such binder."); `make_evar_clause`/`solve_evar_clause` live in
  `tactics/eClause.ml`; `Refine.refine_one` does not exist. `clenv_unify`
  is exported (it is internal upstream) for tests.
- **Private helpers.** `Inductiveops.Internal.should_invert_case` is reached
  through `@pretyping.make_case_invert`; `Term.decompose_lambda_prod_n_decls`
  is a private helper of `subproof.mbt`.
- **Typeclasses.** `res_pf`/`case_pf` call `resolve_typeclasses`; tests
  install a stub with `@pretyping.set_solve_all_instances`.

### Grammar files (`.mlg`) and coqpp

Grammar and plugin extensions keep upstream's `.mlg` format: the grammar
rules (`GRAMMAR EXTEND`, `VERNAC COMMAND EXTEND`, `TACTIC EXTEND`,
`ARGUMENT EXTEND`, ...) are copied verbatim, and only the `{ ... }` code
blocks are translated to MoonBit. `src/coqpp` (a port of upstream's
`coqpp`) turns each `foo.mlg` into the `foo.mbt` committed next to it:

```
moon run src/coqpp -- path/to/foo.mlg
```

Differences: rule actions are curried closures (so MoonBit can infer the
type of each binder without GADTs); registrations run in `fn init` blocks,
and `ARGUMENT EXTEND` values are top-level `let`s, so they are registered
before the package's `fn init` blocks rather than in file order; a file
using `ARGUMENT EXTEND a` declares the types `Wit_a` and `Entry_a` in a
code block.
