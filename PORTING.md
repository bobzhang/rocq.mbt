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
| `kernel/`     | `src/kernel`       | ported (native compiler: see Native compiler) |
| `library/`    | `src/library`      | ported |
| `engine/`     | `src/engine`       | ported |
| `pretyping/`  | `src/pretyping`    | ported |
| `interp/`    | `src/interp`       | ported |
| `parsing/`    | `src/parsing`      | ported |
| `printing/`  | `src/printing`     | ported |
| `vernac/`    | `src/vernac`       | ported |
| `tactics/`    | `src/tactics`      | ported |
| `plugins/ltac/` | `src/plugins/ltac`, `src/plugins/tauto` | ported (see Plugins) |
| `plugins/syntax/` | `src/plugins/syntax` | ported (see Plugins) |
| `plugins/cc/`   | `src/plugins/cc_core`, `src/plugins/cc` | ported (see Plugins) |
| `plugins/firstorder/` | `src/plugins/firstorder_core`, `src/plugins/firstorder` | ported (see Plugins) |
| `plugins/derive/` | `src/plugins/derive` | ported (see Plugins) |
| `plugins/extraction/` | `src/plugins/extraction` | ported (see Plugins) |
| `plugins/btauto/` | `src/plugins/btauto` | ported (see Plugins) |
| `plugins/rtauto/` | `src/plugins/rtauto` | ported (see Plugins) |
| `plugins/ring/` | `src/plugins/ring` | ported (see Plugins) |
| `plugins/nsatz/` | `src/plugins/nsatz_core`, `src/plugins/nsatz` | ported (see Plugins) |
| `plugins/micromega/` | `src/plugins/micromega_core`, `src/plugins/micromega`, `src/plugins/zify`, `src/zarith` | ported (see Plugins) |
| rocq-micromega-plugin (github rocq-prover/micromega-plugin, not in Rocq) | `src/plugins/micromega_plugin`, `src/plugins/micromega_tify` | ported (see Plugins, "rocq-micromega-plugin") |
| `plugins/ssrmatching/` | `src/plugins/ssrmatching` | ported (see Plugins) |
| `plugins/ssr/` | `src/plugins/ssr` | ported (see Plugins) |
| `plugins/ssrrewrite/` | `src/plugins/ssrrewrite` | ported (see Plugins) |
| `plugins/ltac2/` | `src/plugins/ltac2` | ported (see Plugins) |
| `plugins/ltac2_ltac1/` | `src/plugins/ltac2_ltac1` | ported (see Plugins) |
| `plugins/funind/` | `src/plugins/funind` | ported (see Plugins) |
| `boot/`, `config/` | `src/boot`       | ported (see Boot and sysinit) |
| `sysinit/`, `lib/envars.ml`, `lib/rocq_package.ml` | `src/sysinit` | ported (see Boot and sysinit) |
| `stm/`        | `src/stm`          | ported without workers (see STM) |
| `toplevel/`, `lib/aux_file.ml` | `src/toplevel` | ported (see Toplevel and driver) |
| `topbin/`, `tools/rocqshim` | `src/rocqmain` (the driver, a library), `src/topbin` (`rocq` executable) | `compile`, `repl`, `check`, `votour`, `dep`, `doc`, `wc`, `tex`, `makefile` (see Toplevel and driver) |
| `checker/` (rocqchk, votour) | `src/checker` | ported (see Checker) |
| `tools/coqdep/` | `src/tools/coqdep` | ported (see Tools) |
| `tools/coqdoc/` | `src/tools/coqdoc` | ported (see Tools) |
| `tools/rocqwc.mll` | `src/tools/rocqwc` | ported (see Tools) |
| `tools/rocqmakefile.ml`, `tools/CoqMakefile.in` | `src/tools/rocqmakefile` | ported (see Tools) |
| `tools/rocqtex.ml` | `src/tools/rocqtex` | ported (see Tools) |
| — (OCaml stdlib I/O) | `src/tools/sysio` | stdout/stderr, getcwd, system, temp files for the tools (see Tools) |
| — (browser) | `src/web`, `playground/` | web playground, not upstream (see Web playground) |
| other `plugins/` | — | not started |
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

Also ported: the bytecode VM (genlambda, vm*, vconv and the C interpreter
of kernel/byterun, see "Virtual machine" below) and the native compiler
(nativecode, nativelambda, nativevalues, nativeconv, nativelib), which
generates WebAssembly (see "Native compiler" below).

## Deliberate differences

### Whole port

- **Errors.** OCaml exceptions become MoonBit `suberror`s for errors that
  callers handle (`TypeError`, `InductiveError`, `UserError`,
  `NotConvertible`, ...). The rule follows `CErrors.noncritical`: every
  exception OCaml classifies as noncritical (`Not_found`, `Failure`,
  `Invalid_argument`, `Constr.DestKO`, `Exit`, user exceptions) is a
  catchable MoonBit error, since handlers (`with _`, `noncritical`
  guards, the tactic monad's `Goal.enter`/`tclTRY`/`tclORELSE`, the vernac
  toplevel which prints it and continues) observe it. Only critical ones
  become `abort`: anomalies (`CErrors.anomaly`, `assert false`,
  Match_failure-like impossible cases, `Option.get`, `CMap.get`), and the
  few sites where the noncritical exception provably cannot be raised
  (documented at the site). OCaml's `Failure msg` is MoonBit's builtin
  `Failure(msg)` (raised as `raise Failure(msg)`, not with `fail`, which
  adds a source location; it prints as OCaml's
  `Uncaught exception Failure("msg").`), `Invalid_argument msg` is
  `@clib.InvalidArgument(msg)`, `Not_found` is `@clib.NotFound`
  (re-exported as `@library.NotFound`), `Exit` is `@clib.Exit` (or a
  file-private suberror when it never escapes) and `Constr.DestKO` is
  `@kernel.DestKO` (re-exported as `@engine.DestKO`). A re-exported
  suberror is usable as a type and, when it has no payload, as a
  constructor; `@pretyping.InvalidArgument` is a type re-export only.
  The anomalies of the reduction machine, of the conversion and of
  `Reduction` on ill-typed terms are errors too (`@lib.Anomaly`): unification
  meets such terms, and upstream's tactics recover from them.
- **Located errors.** OCaml attaches a location to any exception through
  `Exninfo`; here `Loc::raise_with_loc` / `Loc::add_loc` store it in the
  error (`UserError`, `Anomaly`, `WarnError`) or wrap the error as
  `@lib.LocatedError(loc, e)`. A handler that OCaml writes on a bare
  exception which may be raised located therefore looks through the wrapper
  (`match @lib.Loc::strip(e) { ... }`, or a guard
  `e if @lib.Loc::strip(e) is ...`), runs its branch on the unwrapped
  error, re-raises the original (still located) error when it does not
  apply, and re-attaches the location (`loc?=@lib.Loc::get_loc(e)`) where
  OCaml re-raises with the same info. `CErrors` printers, `noncritical` and
  quickfix generators see the unwrapped error.
- **Timeouts.** There are no signals: `Control.timeout` (src/lib/control.mbt)
  is upstream's thread-based `windows_timeout` made cooperative:
  `Control.check_for_interrupt` reads the clock every 64 calls and raises
  `Break` when the deadline of a running timeout has passed, which that
  timeout turns into `Error`. It is called at upstream's interruption points
  (the Ltac interpreter, tacticals, `tclCHECKINTERRUPT`, rewriting, ...) and,
  since OCaml's signals interrupt any code, in the loops of the reduction
  machines (`CClosure`, thus the kernel's conversion, `Cbv`, `Cbn`,
  `Reductionops`, the VM). So these functions, and those that call them, can raise any
  error: a `catch` around them must pass on what it does not handle. A
  computation without such points cannot be interrupted; it is an `Error` if
  it ends after the deadline.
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
  Traversals visit subterms (and apply the binder function) in the order
  OCaml evaluates them, including OCaml's right-to-left evaluation of
  arguments (`f (g n) (f n acc t) c` folds `t` before applying `g`), and
  each keeps its own order: `Constr.map` visits a product's body before its
  type and a `Case` as parameters, matched term, indices, predicate,
  branches, unlike `map_with_binders`; the folds visit each fixpoint type
  followed by its body, the iterations all types then all bodies
  (src/kernel/traversal_order_test.mbt).
  **Exception: the scrutinee of a match on a tuple.** OCaml compiles
  `match e1, e2 with` (also `match (e1, e2) with`, and whatever the
  patterns) without building the tuple and evaluates `e1` first, left to
  right, in native code and bytecode alike; only a tuple *expression*
  (`let p = (e1, e2) in`, an argument) is evaluated right to left. A port
  that binds `e2` before `e1` to "keep OCaml's order" for a match is wrong
  (found 2026-12-17 through a MathComp `.glob` file: the order of the
  references of the ssreflect pattern `(X in X = _)`; fixed in
  ssrmatching, auto_ind_decl, zify/tify, ssrtacticals, ltac2's unify0,
  micromega's simplex and polynomial).
- **Optional arguments.** `?evars`, `?l2r` etc. become MoonBit optional
  arguments (`evars? : EvarHandler`), usually placed last.
- **Tail calls.** OCaml compiles every call in tail position into a jump,
  and the reduction machines rely on it to run in constant stack however
  many steps they make. MoonBit (moon 0.1.20261207, native) eliminates only
  the tail calls of a function to itself (top-level or local, raising or
  not, generic or not), not mutual ones, so a group of functions that call
  one another in tail position once per step uses one stack frame per step
  and overflows on a long reduction. The hot groups are restructured so
  that every per-step tail call is a self call or a loop iteration:
  `CClosure.knh`/`knht` (a loop, and `knht_step`, which returns the `knh`
  call it would make), `knr`/`knr_ret`/`kni`/`knit` and the rewrite-rule
  matcher (they return their tail call as a `Kn` step, run by `kn_run`;
  src/kernel/cclosure_kn.mbt), `Conversion.ccnv`/`eqappr`/`eqwhnf` (the
  tail calls of `eqwhnf` to `eqappr` and `ccnv` are inlined into calls of
  `eqwhnf` to itself) and `Cbv.cbv_stack_term`/`cbv_stack_value` (a loop).
  Bounded mutual tail calls (by the size of a pattern or a term) are left
  as they are. `src/kernel/long_reduction_test.mbt`,
  `src/pretyping/long_reduction_test.mbt` and the "long reductions" test
  of `src/vernac/vernac_e2e_test.mbt` make millions of steps on small terms
  and overflow the default 8 MiB stack without this.
- **Deep terms.** Upstream's term traversals recurse into every subterm,
  one OCaml frame per level, and a unary number or a list of a few
  thousand elements nests as deep (`S (S (...))`, the last argument of
  each application). The browser gives a Web Worker about 512 KB of stack,
  in which those recursions overflow at a few hundred levels. The
  traversals that such terms go through follow the last argument of an
  application by a loop instead, keeping the other arguments (and the
  head) recursive, in the same order, with the same side effects and
  sharing:
  - the helpers of src/kernel/constr.mbt, used where the case of
    applications is the generic one of a map, iteration, fold or equality
    (`map_e`, `iter_e`, `fold_e`, `map_constr`, `map_with_binders`,
    `compare_head_gen`, ...; each such case is marked "not in upstream:
    deep applications by a loop"): `map_app_spine` (and its variants
    `_pre`, `_if`, `_view`), `fold_app_spine` and `eq_app_spine` (the
    `eq_constr` family, `EConstr.eq_constr_universes_proj`); and
    `EConstr.map_e_whd`, a map that reduces each subterm first;
  - the kernel: `Typeops.execute`, `HConstr.of_constr`, the hash-consing
    `sh_rec`, the readback `kl`/`klt` (a loop with explicit frames, `kl_loop`),
    `CClosure.subst_constr`, `Genlambda.lambda_of_app` (VM and native
    compilers), `Conversion.eqwhnf`, which compares the arguments of two
    applications of the same constructor in a loop (`eqwhnf_step` leaves
    them in frames), `Conversion.compare_under`, the VM's `conv_val` and
    `eq_structured_values`;
  - `Cbv`: `norm_head`, `cbv_stack_term` and `cbv_stack_value` are one
    machine (`cbv_run`) whose continuations are on an explicit stack, and
    `cbv_norm_value` follows the last argument of constructors;
  - pretyping: applications (`default_pretype_app`, when the hook is the
    default one), `Typing.execute`, the number notations
    (`Primnotations`), `simpl`/`cbn` (`strongrec`), the VM and native
    readbacks (`nf_blocks`), `Termops` (the `occur_*` tests, `dependent`,
    `replace_term`, `ConstrData.compare`), `Patternops.pattern_of_constr`,
    `Constr_matching`, `Find_subterm.replace_term_occ` (`change`,
    `pattern`, `set`), unification's `aconstr_make`;
  - tactics: `Clenv.make_proof`, the `nf_betaiota` of `case`,
    `Equality.find_positions` and the discriminators and injectors of
    `discriminate` and `injection` (the continuations of the path are
    applied after a loop), the projections of `induction`, `congruence`
    (`decompose_term`, `add_aterm`, `ATerm.constr`); the native
    conversion (`Nativeconv.conv_val`) and readback (`nvalue_flat`).
  The branching recursions (a balanced tree, a deep `match` or binder
  nest) are unchanged; so `discriminate` on `5000 <> 4999`, whose
  discriminator nests one `match` per constructor of the position, still
  overflows the browser's stack.
- **Registration by top-level `let`.** OCaml runs every module-level
  `let x = register ...` when the module is linked. MoonBit (checked with
  moon 0.1.20261207, native, wasm-gc and wasm, debug and `--release`, main
  and test binaries) behaves differently:
  - A top-level `let` is evaluated only if it is reachable from live code:
    `fn main`, the test blocks of a test binary, or an `fn init` of a
    linked package, directly or through functions (including closures
    inside them) and other top-level `let`s. Otherwise it is dropped
    together with the side effects of its initialiser. Being `pub` does not
    help; being read by a function helps only if that function is itself
    reachable, and being read by another top-level `let` only if that one
    is. The compiler warns ("unused toplevel variable ... side effect will
    not happen") only for private `let`s that nothing reads.
  - The `fn init` blocks of every linked package run (transitively
    imported, even a package none of whose items is used), in dependency
    order of the packages. Within a package, the blocks of different files
    run in an unspecified order (currently reverse alphabetical order of the
    files), the blocks of one file in source order.
  - The reachable top-level `let`s that an `fn init` block needs (directly
    or through functions) and that are not evaluated yet are evaluated just
    before that block, dependencies first, otherwise in an unspecified
    order (not their source order, nor the order of the reads in the
    block); those needed only by `main` or a test after all the `fn init`s
    of all packages.
  - In release builds, `ignore(x)` or `let _ = x` of a top-level `let` is
    optimised away and no longer keeps `x` alive.

  Rule: a top-level `let` whose initialiser registers something global (a
  summary, a Goptions option or table, a warning or warning category, a
  library object or import category, a dynamic tag (`Genarg`, `Geninterp`,
  `Store`/`GramState` fields, focus kinds, grammar/entry commands), a
  scheme kind, a CDebug flag, a grammar entry, an observable, ...) is
  passed to `@clib.keep_alive` in the package's init_order.mbt (see
  "Initialisation order" below), whether or not something else already
  reads it. `keep_alive` appends the value, behind a trait object, to a
  growable array that every call reads and writes and that
  `@clib.keep_alive_count` reads, so the optimizer can neither drop a call
  nor treat the array as a write-only global (src/clib/keep_alive.mbt).
  The generated grammar files need none for their entries and `ARGUMENT
  EXTEND` values: these are used by the generated grammar functions.
  Hash-consing tables (`@clib.simple_hcons`) are left alone: a dropped
  table is never filled, so there is nothing to clear. Before this rule
  was applied, a program linking only its package missed 256 such
  registrations (e.g. the options `Fuzzy Search` and `Printing Compact
  Contexts`, the summaries `LIBRARY` and `LOADPATHS`, the library objects
  `REQUIRE` and `SCOPE`, the generic argument `unit`); the
  `registration_test.mbt` file of each package checks a sample of each
  kind without reading the `let`s (`Procq.parser_summary_tag`,
  src/parsing/procq_part2.mbt, was the first one found: the grammar was not
  part of the frozen synterp state in programs that never project it).
- **Initialisation order.** OCaml runs the module-level effects of a
  library in link order (the order of the modules in the `.mllib`/`.mlpack`
  if there is one; for the dune libraries of upstream, which have none,
  dune's order: a depth-first traversal of the modules in *reverse*
  alphabetical order, each preceded by its transitive dependencies
  (ocamldep), visited in alphabetical order), and those of a module in
  source order. The order is observable: `Print Tables` lists the tables in
  registration order, `Summary` and `Libobject` number their tags in
  registration order, `CErrors` tries the handlers most recent first, an
  append-only option captures its default when declared (`Debug` reads
  `CDebug.get_flags`, so it sees the flags of the modules linked before
  `Vernacentries`, not `Vernacinterp`'s), grammar files extend entries
  created by others (g_constr.mlg extends `Prim.name`, which g_prim.mlg
  creates). Rule: every package with more than one `fn init` (or any kept
  `let`) has exactly one file with `fn init` blocks, `init_order.mbt`,
  whose header gives the link order of the upstream library and how it was
  obtained. It holds, in link order (module order, then source order within
  each module), one block per registering top-level `let`
  (`@clib.keep_alive(x)`, one per block since the `let`s needed by one
  block are evaluated in an unspecified order) and one block per former
  `let () = ...`, whose body is a function `init_FILE` (`init_FILE_N` when
  a file has several) of the file of the module, called from the block.
  Grammar files generated with `coqpp --init NAME` are run by a block
  calling `NAME()` at the position of their module; a `let () = ...` code
  block of a grammar file is a function called just before or after it
  (after when it follows the first extension block). Modules of an earlier
  (resp. later) upstream library ported into a package come first (resp.
  last). Other files have no `fn init`. Across packages, MoonBit's
  dependency order of the packages stands for the order of the libraries.
  To compute the link order of a dune library: take its modules that have
  an implementation (`.ml`, or `.mlg`, minus the `(modules ...)`
  exclusions); the dependencies of a module are the modules of the library
  named in its `.ml`/`.mlg` and `.mli` (what `ocamldep -modules` reports:
  `M.x`, `open M`, `include M`, `module X = M`, functor arguments; for an
  `.mlg`, also the modules used by the code coqpp generates: `Vernacextend`,
  `Vernactypes`, `Attributes` for VERNAC COMMAND EXTEND, `Tacentries`,
  `Genarg`, `Geninterp` for TACTIC/ARGUMENT EXTEND, `Procq`, `Egramml` for
  GRAMMAR EXTEND, `Mltop` for DECLARE PLUGIN), closed transitively; then,
  for each module in reverse alphabetical order, emit (if not yet emitted)
  its dependencies in alphabetical order, each recursively preceded by its
  own, then the module (dune's `Modules.impl_only` and `Top_closure`). The
  orders of the existing packages were computed this way (with a script
  over .repos/rocq); they agree with the constraints that can be checked
  (g_prim before g_constr, `Vernacentries` before `Vernacinterp`); the
  `registration_test.mbt` files of pretyping and vernac check `Print
  Tables` and the order of summaries and library objects. A `let` that an
  earlier block reads (through a function) is still evaluated before that
  block, as a dependency.
- **Orders.** Sets and maps are `@immut/sorted_set`/`sorted_map`, which
  iterate in the `Compare` order of their keys, so `Compare` instances
  are chosen to reproduce OCaml's iteration orders. MoonBit's own `String`
  and `Array` orders are length-first; hand-written compares use
  `@clib.CString::compare` (OCaml's byte-lexicographic `String.compare`).
  - Types whose sets/maps are ordered (`Set.Make`/`CMap`) upstream have
    `Compare` = OCaml's `compare`: `Name`, `DirPath` (innermost-first),
    `MBId`, `ModPath`, `Inductive`/`Constructor` (index first),
    `Projection`, `UGlobal`, `Universe` (increments first), `UnivConstraint`
    (kind first), `QGlobal`, `QVar` (`Unif` by number first), `Quality`,
    `ElimConstraint`, `Sort`, `Recarg`, `FullPath`, `Notation`,
    `NotationWithOptionalScope`, option names.
  - Types whose sets/maps are `HMap`s upstream (clib/hMap.ml: `Level.Set`/
    `Map`, `KerName.Map`, `Cmap`, `Mindmap`, `PRmap`, `GlobRef.Map`,
    `ExtRefMap`, `Keymap`) have `Compare` = the HMap key order: OCaml's hash
    computed with 63-bit native integers (`T::ocaml_hash`, using
    `@clib.ocaml_int`/`Combine::*64`; `CString.hash` hashes UTF-8 bytes),
    then OCaml's `compare` (available as `T::raw_compare`, and used where
    upstream calls `Level.compare`, `KerName.compare`,
    `GlobRef.UserOrd.compare`, ... directly). `SortedSet`/`SortedMap`
    iteration, `fold`, `min` (= `HMap.choose`) therefore visit keys as the
    HMap does. `HMap.elements`/`bindings` return the REVERSE order (they
    prepend): use `level_set_elements`, `level_map_bindings`,
    `level_set_pr`, `level_map_pr` (or `.rev()`) where upstream calls them.
  - Remaining deviation: identifiers are `String` (`type Id = String`), so
    `Id.Set`/`Id.Map`/`String.Map` iterate length-first. Where the order is
    observable (printing, first error raised, bound-variable order,
    completions, `Print Scopes`, `Print Table`, registered references) the
    code uses `id_set_elements`/`id_map_bindings` (OCaml order); other
    iterations over identifier sets (building sets/maps, order-independent
    checks) keep the MoonBit order. Builtin `Map` (insertion order) is used
    for some private tables whose order is not observable.
- **Compiled libraries (.vo): `VoCodec` instead of `Marshal`.** Every
  value written to a .vo file is encoded by the trait `@clib.VoCodec`
  (src/clib/vo_codec.mbt: `vo_encode(Self, VoWriter)`, `vo_decode(VoReader)
  raise VoDecodeError`; call them as `@clib.vo_encode(x, w)` /
  `@clib.vo_decode(r)`, impl methods cannot be called with dot syntax).
  Consequences for code being ported (plugins, ssr, extraction, ...):
  - *Library objects.* `@library.declare_object`, `declare_object_full`,
    `declare_named_object`, `declare_named_object_full`,
    `declare_named_object_gen` require the payload type `A : VoCodec`: the
    declaration registers the decoder of the object under its name
    (`object_name`), and an object is written as its name then its payload
    (`obj_vo_encode`/`obj_vo_decode`). An object whose classification is
    `Dispose` or `Anticipate` is never written but its payload still needs
    an impl (write one that aborts, as Library's REQUIRE does, if the
    payload cannot be encoded). The decoder is found by name, so declare
    objects at top level (see *Registration by top-level `let`*): an object
    kind not registered in the reading process is the error "unknown
    library object NAME". Goptions' `declare_option*`, `make_table`,
    `make_ref_table` likewise require `VoCodec` on the value type.
  - *Dynamic values.* Generic arguments, generic constrs, generic tactics
    and user reduction expressions carry `Dyn` payloads: their creators
    register a codec per tag in a `@clib.VoDynCodecs` registry and require
    `VoCodec` on the stored levels: `Genarg::create_arg[R : VoCodec, G :
    VoCodec, T]`, `Genarg::make0`, `GenConstr::create`, `Gentactic::make`,
    `RedexprUser::create`, Tacentries' `argument_extend`, the
    `*_make0` helpers of stdarg/tacarg. Vernac-only arguments (their raw
    value is never stored: `vernac_argument_extend`) use
    `Genarg::create_arg_glob_only` (no raw codec). Tags are written by
    name (registry ids depend on the initialisation order). Writing a
    value whose tag has no codec aborts; reading one raises
    `VoDecodeError`, and so does reading a payload whose tag or level is
    not the one implied by the enclosing value
    (`VoDynCodecs::decode_expected`): a type indexed by a level whose
    values are stored (`GenericArgument[L]`, `UserRedExpr[L]`, Ltac's
    `GenTacticArg[..., L]`, ...) requires `L : @pretyping.GenLevel` in its
    `VoCodec` impl (`Name[L:@pretyping.GenLevel]` on the `// types:` line
    of a generated file).
  - *Writing impls.* Plain enums, structs and tuple structs get generated
    impls: `python3 scripts/gen_vo_codec.py PKG_DIR OUT_FILE TYPE...`
    writes them (constructor index then arguments, fields in declaration
    order; `Name[A:Compare]` adds bounds to a type parameter); each
    package has a `vo_codec_gen.mbt` whose `// types:` line lists its
    types, so after adding a type to that line (or changing a listed
    type) run `python3 scripts/gen_vo_codec.py --regen
    src/PKG/vo_codec_gen.mbt`. Write impls by hand for types with smart
    constructors or invariants (`KerName` and its cached hash, `Level`,
    hash-consed terms: src/kernel/vo_constr.mbt; `DAst`: src/lib/
    vo_codec.mbt) and for types holding closures (encode what the closure
    is built from, or abort if it is never stored). Every value must take
    at least one byte (a unit is one byte; generated impls of types without
    fields write one), and a decoder must raise `VoDecodeError`, never
    abort, on malformed input: check tags, indices and lengths
    (`VoReader::length` for collection sizes). Impls live in the
    package defining the type (orphan rule), so a package storing values
    in libraries imports `bobzhang/rocq/src/clib`.
  - *Format changes.* Changing a stored type (constructors, fields, their
    order) changes the encoding: increment `@lib.obj_vo_version` (the low
    half of "MB" + revision) so that older .vo files are rejected with
    "bad version number" instead of being misread.

### Kernel

- **Names.** `Constant.t` and `MutInd.t` are `KerPair` (`Names.KerPair`):
  a user name and a canonical name (`user`, `canonical`; `modpath`/`label`
  are the user's), built by `KerPair::make(knu, knc)` (a `Same` pair,
  `is_same`, when both are equal), `make1`, `make2`. The canonical name
  comes from the delta resolvers (`constant_of_delta_kn`,
  `mind_of_delta_kn`) and is stored in the declarations (`const_aliasing`,
  `mind_aliasing`; `Declareops.constant_of_decl`/`mind_of_decl`); the
  environment maps are keyed by the user name and `Environ.constant_of_kn`
  rebuilds the pair from a user name. Include and module aliases rely on
  it: `Abis.u` (included from `A`) is the pair (`Abis.u`, `A.u`), distinct
  in the environment and the Nametab from `A.u` but convertible with it.
  Instances: `Eq`/`Hash` are `CanOrd` (so `Constr` equality, `QGlobRef.equal`,
  ... compare canonical names, as upstream's default `equal`); `Compare` is
  the HMap order of `UserOrd` (the order of `Cmap`/`Mindmap`/`GlobRef.Map`
  and friends). `UserOrd.equal`/`hash`/`compare` are `user_equal`,
  `user_hash`, `raw_compare` (also on `Inductive`, `Constructor`,
  `ProjRepr`, `Projection`, `GlobRef`); `CanOrd.compare` is `can_compare`;
  `canonize` (on all of these) is `make1(canonical)`. The `Environ.Q*` maps
  (`QMap`) are sorted maps whose keys are canonized at every operation.
  Tables that upstream keys with `UserOrd` and hashes (`CClosure.KeyTable`
  via `TableKey::eq_key`, the caches of `Tacred`, `subst_mps_list`)
  compare user names. "Unchanged" checks after a substitution use
  `physical_equal`, never `==` (which would miss a change of the user part
  only). `Cpred` (`TransparentState.tr_cst`, the oracle, the never-unfold
  set of `ReductionBehaviour`) stays a `Pred[KerName]` of canonical names:
  callers pass `c.canonical`.
- **Cached hashes.** As in OCaml, `KerName` carries its hash (`refhash`,
  computed by `KerName::make`) and `Level` is a `RawLevel` (`LSet`,
  `LGlobal`, `LVar`, `LUnif`) embedded with its hashes (`Level::of_raw`,
  `make`, `make_var`, `make_unif`, `set`; match on `l.data`). Both are
  `pub struct`s with a private hash field, so they can only be built by
  these constructors. Deviation: `Level.make` does not hash-cons (the
  tables are strong, see below); levels are shared where `Level::hcons` is
  called, and `Level::set()`/`make_var(n < 20)` return shared values.
- **Hash-consing uses strong tables.** `clib/hashset.mbt` and
  `clib/hashcons.mbt` port `Hashset`/`Hashcons`, with the same hash
  formulas as OCaml computed on 32-bit `Int` (the HMap orders use the
  63-bit `ocaml_hash` variants, see *Orders*). MoonBit has no weak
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
  functions returning `(FConstr, Stack)?` (through a `Kn` step, see "Tail
  calls" above).
- **Conversion.** The universe-state parameter of `Conversion.generic_conv`
  is a type parameter `[S, E]`; the error payload is carried in a shared
  cell instead of an exception argument. The tail calls of `eqwhnf` to
  `eqappr` and `ccnv` are inlined (`eqappr_whd`; see "Tail calls" above).
- **Type errors** are specialised to kernel terms (OCaml parameterises them
  so the pretyper can reuse them with `EConstr`).
- **Casts.** `VMcast` uses the VM; `NATIVEcast` uses
  `Nativeconv.native_conv` (`nativeconv.mbt`), which runs the native
  compiler of src/nativecomp through `native_conv_hook` (see Native
  compiler) and, as upstream when the native compiler is disabled (or no
  WebAssembly engine is installed), falls back to the VM.
- **Opaque proofs.** `Opaqueproof.opaque` (an indirect handle into a
  per-library table, with delayed substitutions and discharges) is an
  `OpaqueProof` record (private universes, handle) whose `repr`
  (`OpaqueRepr`) is `Here(body, pristine)` for the proofs of the current
  library (the body in memory; `pristine` when it is the entry of its
  handle in the current opaque table), `Indirect(substs)` for the proofs
  of loaded libraries (upstream's `Indirect`: the entry of the handle in
  the opaque table of its library, the "opaques" segment of its .vo file,
  loaded on demand, then the delayed substitutions), or `Delayed(substs,
  base)` (a `Here` proof with delayed substitutions). `subst_opaque`
  delays the substitution as upstream, also on a proof not filled yet
  (`fill_opaque` writes the base record, read through the `Delayed` view;
  so are its private universes, `get_private_univs()`);
  `OpaqueProof::force(fetch)` (the
  indirect accessor fetching table entries) computes the body,
  `local_body()` that of a proof of the current library. Deviation:
  discharge is eager (the cooked body is a `Here` proof, stored in the
  "library" segment), so the delayed discharge of upstream's `Indirect`
  does not exist.
- **Primitive floats.** `Float64.of_string` is not ported yet; printing
  (`%h`, `%.17g`) and all arithmetic are bit-exact ports.
- **Opaque table in `safe_typing`.** Handles map to the `OpaqueProof`
  records they created (and the records derived from them by section
  discharge, with a closure re-cooking the filled body), so a delayed proof
  can be filled after its section is closed.
- **Library digests.** `vodigest` is an opaque string supplied by the
  library layer (the hexadecimal MD5 of the "library" segment of a .vo
  file); the kernel only compares digests.
- **Quality graph.** `QGraph` is built on `@lib.AcyclicGraph[Quality]` as
  upstream (`G = AcyclicGraph.Make`), so `repr`/`pr_qualities` show the
  equivalence classes as aliases (`α1 <-> Type`) and `QualityInconsistency`
  carries upstream's payload (printer option, kind, qualities, lazy
  explanation path), as does `UniverseInconsistency` (`Sorts.printer` is
  `@kernel.SortPrinter`, set by `UState.merge_univ_constraints`). The anomaly of `G` on an undeclared quality is an
  `abort`. `Sorts.Quality.printer` is `@kernel.QualityPrinter` (re-exported
  as `@engine.QualityPrinter`).
- **Template polymorphism.** The `default:Sorts.t -> template_univ` closures
  of `Inductive.param_univs` are `(Sort) -> TemplateUniv raise TypeError`.

### Virtual machine

The bytecode VM is ported in src/kernel (and `vnorm` in src/pretyping):
`genlambda.mbt` (the lambda IR shared with native compilers, generic in
the embedded values: `Lambda[V]`, the functor `Genlambda.Make` is the
record `GenlambdaVal[V]`), `vmlambda`, `vmbytecodes`, `vmerrors`,
`vmopcodes` (genOpcodeFiles.ml), `vmemitcodes`, `vmbytegen`, `vmvalues`,
`vminterp` (kernel/byterun: rocq_interp.c, rocq_memory.c, rocq_values.c,
rocq_fix_code.c, the uint63/float64 primitives), `vmsymtable`, `vm`,
`vmlibrary`, `vconv`; `src/pretyping/vnorm.mbt`. The VM is the
implementation of `vm_compute`, of `VMcast` in the kernel (Typeops,
hence the checker too) and in the pretyper (`<:`, `vm_infer_conv`), of
`vm_cast_no_check` (used by micromega/lia) and of the evaluation of number
and string notations (PrimNotations), all as upstream, under the typing
flag `enable_VM` (`-bytecode-compiler yes|no`).

- **Values.** No C: the interpreter is MoonBit, so it runs on every
  backend (native, wasm-gc, js). VM values are the enum `Value` of
  vmvalues.mbt; each case stands for one kind of OCaml block that the C
  interpreter reads, and the field numbering of upstream is kept
  (`vm_field`): immediates (`VInt`: constant constructors, uint63),
  structured blocks (`VBlock(tag, fields)`: constructors, products, the
  atoms of accumulators), closures (`VClos`: functions, partial
  applications, accumulators, cofixpoints), pointers to the functions of a
  mutual fixpoint block (`VFix(block, i)`: an infix pointer when `i > 0`;
  the block keeps code pointers, free variables and type codes apart, so
  fixpoints create no reference cycle), floats, strings, primitive arrays,
  code vectors and the opaque OCaml records of switches and annotations.
  Cofixpoints keep upstream's cycles (the forced value is stored in the
  accumulator); on the native backend they are not reclaimed.
- **Interpreter.** One loop over the words of a global code arena
  (`vm_code`; code pointers are indices; code is never freed, as the
  C-allocated bytecode of upstream) with upstream's registers (pc, sp,
  accu, env, extra_args) and one global stack growing downward that holds
  values, return addresses and saved `extra_args` interleaved, so frames
  are exactly upstream's (GRAB/GRABREC/RESTART partial applications,
  MAKESWITCHBLOCK's saved stack, PROJ/MAKESWITCHBLOCK forcing cofixpoints,
  ACCUMULATE/MAKEACCU). Each opcode transcribes its `Instruct` case; a
  `goto` is a re-dispatch. OCaml callbacks (CHECKCAMLCALL*: Parray and
  Pstring operations, SUBSTINSTANCE) are called directly. The interpreter
  polls `Control.check_for_interrupt` where upstream processes pending
  signals, and resets the stack on an interruption.
- **Code of constants.** Upstream compiles the code of a constant when
  it is declared (`const_body_code`) and stores it in the `vmlibrary`
  segment of .vo files. Here it is compiled on demand
  (`Vmlibrary.constant_body_code`), the first time the VM needs it, in the
  global environment with the typing flags of the declaration, and cached
  per declaration (user name and physical identity of the
  `ConstantBody`, which also keys the slot of its value in the global
  table, upstream's `Environ.constant_key`). So the .vo format is unchanged
  and the warning `bytecode-compiler-failed-compilation` is printed when
  the constant is first used by the VM rather than when it is declared.
  Consequences: `rocq check -bytecode-compiler yes` compiles with the
  checker's VM flag rather than the declaration's
  (`Vmlibrary.vm_compile_with_env_flag`; upstream recompiles every checked
  library, `Safe_checking.vm_library_of`); `Mod_typing.check_with_def`
  gives fresh `ConstantBody` records to the fields after the redefined
  one, so that code cached where that field has one body is not reused
  in the next `with Definition` of a chain (upstream: a fresh
  `constant_key` per `add_constant`); the compilation unfolds the private
  constants of a proof through the evar handler (upstream compiles them
  in the environment where the earlier ones are pushed).
- **Fixed upstream bug in `Vnorm.nf_cofix`.** Upstream reads the bodies
  of a cofixpoint with the types `cft.(i)` unlifted, although they are
  read under the cofixpoints pushed by `push_rec_types`; under outer
  binders the readback is ill-typed. With
  `CoInductive Stream (A : Type) := SCons : A -> Stream A -> Stream A.`,
  upstream's `Eval vm_compute in (fun (A : Type) (x : A) => cofix g (y : A)
  : Stream A := SCons A x (g y)).` prints `cofix Fcofix (x0 : x) : Stream
  A := SCons x x (Fcofix x0)` and `Definition t := Eval vm_compute in ...`
  fails ("The term x has type A which should be Set, Prop or Type"). The
  port reads the bodies with `lift (Array.length cft) t`, as `nf_fix`
  does, and prints the term that `cbv` gives.
- **Primitive arrays** are `VArray(Parray[Value])`, not OCaml blocks: the
  blocks built by `Genlambda.unsafe_mkPArray` with the layout of
  `Parray.t` are always followed by `CAML_Arraycopy`, which turns them
  into primitive arrays.
- **Uint63/Float64** operations reuse the kernel's Uint63/Float64 modules
  (whose results coincide with the C macros on every input).
- The lambda IR (`genlambda.mbt`) and the readback (`vnorm.mbt`) are
  separate from the bytecode: a backend embeds its own values `V` in
  `Lambda[V]` (`Lval`) and uses `get_alias` (which reads the argument
  masks of `constant_body_code`) as the VM does.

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
  (reserved words); there is no VM/native segment (VM code is compiled on
  demand). `Global.constant_of_kn`
  and `mind_of_kn` rebuild the user/canonical pair from the environment
  (as upstream, they abort if the name is not declared).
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
  `Exninfo.iexn` is `Error` (no backtrace info). `NonLogical.timeout` is
  `Control.timeout`, which is cooperative (see Lib); `alloc_limit` (and so
  `tclALLOCLIMIT`) cannot interrupt a computation.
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

Ported: every module of `pretyping/` (`vnorm.mbt` reads back the values
of the bytecode VM of src/kernel; `nativenorm.mbt` is described in Native
compiler), plus `tactics/indrec.ml`,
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
- **Casts.** `vm_infer_conv` uses the VM; `native_infer_conv` uses the
  native compiler (see Native compiler), or the VM fallback of
  `Nativeconv.native_conv_gen` when it is disabled or no WebAssembly engine
  is installed. `Genconv`'s functions may raise (the native compiler's
  errors).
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

### Interp

Ported: every module of `interp/`: constrexpr, notation_term, numTok,
constrexpr_ops, genintern, smartlocate, decls, dumpglob, reserve,
abbreviation, notationextern, notation_ops, notation, impargs,
implicit_quantifiers, modintern, primNotations, constrintern,
constrextern. Large modules are split into `foo.mbt`, `foo_part2.mbt`, ...
(`primNotations.ml` is `primnotations*.mbt`, `numTok.ml` is `numtok.mbt`).
All modules share one package, so private top-level items carry a module
prefix (`cops_`, `gint_`, `sloc_`, `decls_`, `dglob_`, `rsv_`, `abbr_`,
`next_`, `nops_`, `ntn_`, `imp_`, `iq_`, `mint_`, `prim_`, `cint_`,
`cext_`). Every file header lists its own deviations; the main ones are:

- **Constructor names.** Constrexpr and notation_term constructors keep
  their OCaml names (glob_term's live in src/pretyping, so they do not
  clash). Renamed because of a clash inside the package or with a MoonBit
  builtin name: Dumpglob `ref_type` (= Constrintern
  `var_internalization_type`) is `RefInductive | RefRecursive | RefMethod |
  RefVariable`; PrimNotations `target_kind` is `TargetInt | TargetUInt |
  TargetZ | TargetInt63 | TargetFloat64 | TargetNumber`,
  `string_target_kind` is `ListByte | ByteTarget | PString`, `option_kind`
  is `OptDirect | OptOption | OptError`; Impargs' private `on_trailing` is
  `ImpError | ImpInfo | ImpSilent`; Notation's private symbol tokens are
  `NtnWhiteSpace | NtnString`. Exceptions with payloads become suberrors
  over a `...Kind` enum (`InternalizationError(InternalizationErrorKind)`,
  `NotationAsReferenceError`, `PrimTokenNotationError`,
  `ModuleInternalizationError`); `No_match` is `NoMatch`.
- **Names.** CamelCase OCaml functions are snake_case (`mkAppC` is
  `mk_app_c`, `mkCLambdaN` is `mk_clambda_n`, ...).
  `Implicit_quantifiers.free_vars_of_constr_expr` is
  `implicit_quantifiers_free_vars_of_constr_expr` (Constrexpr_ops keeps the
  name). Abbreviation functions are in the namespace `Abbreviation::`
  (`Abbreviation::declare_`, `import_`, `find_interp`, ...). NumTok's
  submodules are the structs `UnsignedNat` and `NumUnsigned` (=
  `Unsigned.t`) and the tuple aliases `SignedNat` / `Signed` with top-level
  `signed_nat_*` / `signed_*` functions. `UState.gen_universe_decl` (only
  instantiated in src/engine) is the generic `GenUniverseDecl[Q, E, U, C]`.
- **Big integers.** Zarith's `Z.t` is `@bigint.BigInt`
  (moonbitlang/core/bigint); `Z.of_string` (which accepts a sign, the
  `0x`/`0o`/`0b` prefixes and ignores `_` separators) is
  `bigint_of_zarith_string`.
- **Non-regular type.** `'a notation_raw_type` has
  `NtnRawTypeVarList of ('a * 'a) notation_raw_type`; MoonBit monomorphises
  generics and the native linker does not terminate on such a type. It is
  made regular: the pairing moves to the leaves (`NotationRawLeaf[A] =
  NtnRawLeaf(A) | NtnRawPair(..)`), and `make_iterated_pairs` flattens the
  leaves.
- **String order.** MoonBit compares strings length-first. Where OCaml's
  order is observable, the lexicographic `String.compare` is reimplemented
  (`notation_compare`, `browse_notation`); fold orders over sorted maps of
  strings (scope listings, coqdoc uid numbering) follow MoonBit's order.
- **Floats.** Decimal float literals use `@string.parse_double`
  (`Float64.of_string` is not ported in the kernel).
- **No file I/O.** Dumpglob writes to output channels opened through the
  hook `set_glob_open_out` (default: an in-memory buffer per file name,
  `glob_buffer_contents`); the digest of `.v` files is the hook
  `set_glob_digest_file` (default aborts).
- **Hooks and forward references.** OCaml's own hooks are settable refs
  (`set_extern_reference`, `Reserve` installs the engine's reserved-name
  hook, ...). Forward references inside the package are direct calls
  (Modintern calls Constrintern; `intern_cases_pattern_fwd`).
  `Constrexpr_ops.is_constructor` cannot raise (its callers are
  error-polymorphic): `NotFound` is `false`, any other error from
  `Nametab.locate_extended` aborts.
- **Options.** The implicit-argument options ("Implicit Arguments",
  "Strict Implicit", ...) are declared in `vernac/vernacentries.ml`
  upstream, not here; Impargs exports their setters/getters. "Asymmetric
  Patterns" is declared by Constrintern; Constrextern's printing flags are
  those of `src/pretyping/printing_flags.mbt`.
- **Gramlib.** `Gramlib.Grammar.ParseError` cannot be constructed outside
  src/gramlib; Constrintern raises a private error with the same message.
- **Not present upstream.** This version of constrintern has no
  `interp_constr_judgment_evars`, `interp_sort_name` or
  `intern_uninstantiated_constr_pattern`.

### Parsing

Ported: tok, cLexer, procq (and the deprecated alias pcoq), extend,
notation_gram, notgram_ops, g_prim.mlg and g_constr.mlg (MoonBit code
blocks, `.mbt` generated by coqpp and checked by `uptodate_test.mbt`).

- **Typed grammar API.** OCaml types entries, symbols and rules with GADTs
  (`'a Entry.t`, `('self, 'trec, 'a) Symbol.t`,
  `('self, 'trec, 'f, 'r) Rule.t`). `Entry[T]` is a gramlib entry with a
  codec (injection of `T` into gramlib's universal `Obj` and back),
  `Symbol[S, T]` carries the projection of its value given the codec of the
  entry type `S` (for SELF/NEXT), `Rule[S, A, R]` converts a typed curried
  action `A` to gramlib's `Obj` action, and `Production[R]`/`Rules[R]` wait
  for the codec of the entry they extend. The `norec`/`mayrec` phantoms are
  not represented (gramlib checks SELF/NEXT dynamically); anonymous rules
  have the self type `Unit`. Names follow coqpp: `Procq.Entry.make` is
  `Procq::entry_make`, `Procq.Symbol.token` is `Procq::symbol_token`,
  `Procq.Lookahead.(>>)`/`(<+>)` are `Lookahead::seq`/`alt`.
- **Entries.** The entries of `Procq.Prim`, `Procq.Constr` and
  `Procq.Module` are top-level values with their OCaml names, except
  `Constr.ident` which is `constr_ident`. LIST0/LIST1 values are
  `@list.List`s.
- **Synchronized extensions.** `GrammarCommand`/`EntryCommand` tags carry
  their interpretation functions; the synchronized extensions of the state
  are erased records with closures comparing and replaying them.
  `GramState` (`Store.Make ()`) is a store keyed by `@clib.DynTag`s.
  Static extensions (`grammar_extend`, `Entry.make`, ...) cannot raise (they
  run from generated `fn init` code): a gramlib `Failure`, a bad keyword or
  the interp-phase anomaly aborts there; `extend_grammar_command`,
  `extend_entry_command` and `unfreeze` raise. Likewise `CLexer.terminal`
  is `CLexer::terminal_exn` (raises `Failure("empty token.")`) for tokens
  built at run time (notations), and `CLexer::terminal` (aborts on an
  empty token) for the generated static grammars.
- **Generic entries.** `Procq.Grammar` (`Genarg.Register`) is a table keyed
  by `ArgTAny` with conversions to and from raw generic arguments, so that
  `genarg_grammar` can rebuild a typed `Entry[R]` from the witness.
- **Lexer.** Character streams (`@gramlib.Stream[Unit, Char]`) yield
  Unicode characters rather than bytes, so the lexer does not decode UTF-8
  itself (each "utf8 block" is one character). Locations are nevertheless
  UTF-8 byte offsets, as upstream: the streams built by `Stream::of_string`
  (and `Stream::from_chars`, the `Stream.from` of a `char` stream) advance
  their `count` by the UTF-8 length of each character, so `bp`/`ep`,
  `bol_pos` and comment positions match upstream on non-ASCII input. Only
  element-indexed stream operations (`npeek`, `nth`, `njunk`) count
  characters: code that skips to a byte offset with `Stream.njunk` or
  slices the input string at one must convert it. The lexer error
  `Error.E` is `LexerErrorE`; its message is `LexerError::to_string`. As upstream, a `-`, `+`, `*` or `{` at the start
  of the input (between commands) lexes as a bullet/brace keyword.
- **Not ported.** `Util.protect_state`/`atomify` (no asynchronous
  exceptions). The message printers of vernac/himsg (`Syntax error: ...`)
  are not part of this package.
- **Run-time-length rules.** Egramrocq/Egramml build rules whose length
  is only known at run time, which the typed `rule_next` cannot express;
  `Procq::rule_next_with`, `Procq::rule_contramap` and `Procq::symbol_map`
  (procq_dynrule.mbt, not upstream) build them over the same erased
  representation.
- **Grammar printing.** Gramlib's `print_entry` (`Print Grammar`) builds a
  `@lib.Pp` document with upstream's boxes and breaks and renders it at
  Format's default geometry (margin 78, maximal indentation 68), sizing
  strings in bytes as `Format.pp_print_string` does. Upstream's
  `@[<hov 0>` boxes become `@lib.hov(0, _)`, which the Format engine runs as
  `@[<b 0>` boxes (the only hov box `Pp` has): the two differ only when a
  break follows, in the same box, a line indented deeper than the break
  would indent (an inline `[ ... ]` sub-rule that wraps before the end of
  its production); `Print Grammar constr` and the test-suite outputs are
  unaffected.
- **g_prim/g_constr.** Primed binders (`l'`) are renamed; `int_of_string`
  is `@string.parse_int` on 32-bit `Int` ("This number is too large." above
  2^31-1); `ldots_var` is `@interp.ldots_var`.

### Printing

Ported: ppextend, genprint, pputils, ppconstr, printer and
reversiblePrinting (`src/printing`; printer.ml is split into printer.mbt
for terms, global references and universes, and printer_context.mbt for
declarations, contexts, evars, assumptions and goals).

- **Exceptions.** Printers raise (`... raise`): OCaml printers propagate
  the exceptions of externalisation, of the name table and of the hooks
  they call, while the combinators of `@lib.Pp` take non-raising functions;
  `pp_raise.mbt` has error-polymorphic versions of `prlist_with_sep`,
  `pr_sequence`, `prvect_with_sep`, ... computing the same documents.
  `Not_found` of `Nametab.pr_global_env`/`Termops.pr_global_env` is
  `@library.NotFound` (caught where OCaml catches it);
  `Ppextend.find_notation_printing_rule` on an unknown notation raises
  `@library.NotFound`.
- **Evaluation order.** Where OCaml evaluates the operands of `++` (or the
  components of a tuple) right to left and both sides may have effects
  (reversible-printing warnings, errors), the right side is computed first
  (e.g. `print_hunks`, `pr_ljudge_env`, `pr_evars_int_hd`,
  `pr_assumptionset`, `Debug.pr_goal`).
- **Optional arguments.** `?(flags=current_combined ())` is `flags? : T`,
  resolved inside the function so that callers can forward `flags?`.
  `?priv` of the universe printers is `private_?` (`priv` is reserved).
- **Termops hook.** `Termops.Internal.set_print_constr` takes a non-raising
  printer: the registered `pr_leconstr_env` falls back to
  `Termops.Internal.debug_print_constr` when it raises.
- **Universe printers.** The MoonBit kernel/engine have no
  `UVars.Instance.pr`/`UContext.pr`/`AbstractContext.pr`/`PConstraints.pr`/
  `Univ.ContextSet.pr`, and their constraint printers lay out documents
  differently from OCaml; `univ_printers.mbt` ports the OCaml printers
  privately, as well as `UnivGen.pr_sort_context`.
- **Orders.** `Predicate.elements` (for `pr_transparent_state`) and the
  `ContextObjectMap` of `pr_assumptionset` use the OCaml orders
  (`String.compare`, `KerName.compare` with label first, `Ind.CanOrd`,
  `Projection.Repr.CanOrd`, `GlobRef.UserOrd`), ported as private compare
  functions, since the derived MoonBit orders differ. `axiom`,
  `context_object` and `theory_assumptions` are `Axiom`, `ContextObject`
  (with `Compare`/`Eq` = `OrderedContextObject.compare`) and
  `TheoryAssumptions`; `Debug.goal_repr`/`Debug.pr_goal` are
  `debug_goal_repr`/`debug_pr_goal`.
- **Generic printers.** `Genprint`'s `ValMap` is keyed by the unique id of
  value types; the print registries store erased printers on raw/glob
  generic arguments. `register_vernac_print0` takes a
  `GenargType[R, Empty, Empty]`.
- **Ppconstr.** `term_pr` is a record of closures (`TermPr`) in a settable
  ref; the private `pr_evar` of ppconstr is `pr_evar_expr` (the name is
  taken by `Printer.pr_evar` in the same package); `CompactedDecl` keeps
  the status and relevance of each name.
- **Reversible printing.** `kind`/`mode` are `ReversibleKind` (`RTerm`,
  `RType`) / `ReversibleMode`; `Util.try_finally` is `defer`;
  `checked_extern`'s `~extern` callback is `extern_` and takes the flags
  positionally.
- **Failures.** `CList.chop` with a negative `Hyps Limit` and
  `List.filter2` on lists of different lengths (uncaught `Failure` /
  `Invalid_argument` upstream) raise `Failure("List.chop")` /
  `@clib.InvalidArgument("List.filter2")`.
- **Not here.** `Vernacgoal.pr_open_subgoals` (goal display) is in
  src/vernac; the printing tests emulate it with
  `Printer.debug_goal_repr`, `pr_context_of` and `pr_letype_env`.

### Vernac
All of `vernac/` is ported into `src/vernac` (one package; large modules
are split into `foo.mbt`, `foo_part2.mbt`, ...; the grammar files
`g_vernac.mlg`, `g_redexpr.mlg`, `g_proofs.mlg`, `g_obligations.mlg` are
kept as `.mlg` with MoonBit code blocks and their generated `.mbt` files
are checked by `uptodate_test.mbt`). Each file header lists its deviations;
the ones that matter across modules:
- **Names.** Public functions keep their OCaml names as package-level
  functions, except where two vernac modules export the same name:
  `ComAssumption::declare_variable`, `DeclareInd::do_scheme_all`,
  `Synterp::get_default_proof_mode`, `Prettyp::inspect` (the plain name
  would shadow the builtin `inspect` of the tests), and Vernacentries'
  `ve_smart_global`, `ve_print_module`, `ve_print_modtype`,
  `ve_locate_file`. A submodule with a type `t` is a MoonBit type with
  methods (`Declare.Proof.t` is `DeclareProof`, `Vernacstate.LemmaStack.t`
  is `LemmaStack`, `Proof.proof_object` is `ProofObject`), a submodule
  without type an empty `pub enum` namespace (`Obls::`, `DeclareInternal::`,
  `DeclaremodsSynterp::`/`DeclaremodsInterp::`, `VernacstateSystem::`,
  `RecordInternal::`, `ComInductiveInternal::`, ...). The modules used by
  coqpp-generated code are namespaces fixed by src/coqpp (`Vernacextend::`,
  `Vernactypes::`, `Attributes::`, `Egramml::`, `Mltop::`). Constructors
  that would clash are prefixed (`EVernac*` for synterp entries, `EControl*`
  for control entries, `DeclareSchemes::{NoSchemes, DefaultSchemes}` for
  `None | Default`). Reserved words get a trailing underscore (`local_~`,
  `opaque_~`, `using_?`, `impl_~`, ...).
- **Typed vernac extensions.** `Vernacextend.ty_sig`/`ty_ml` and
  `Vernactypes.typed_vernac` (GADTs upstream) are generic types built by
  curried smart constructors (`ty_terminal`, `ty_non_terminal`, `vtdefault`,
  `vtmodifyproof`, ...) that erase to gramlib `Obj`s; `TyUserSymbol`
  carries its typed witness.
- **File system, channels, time.** No file I/O in MoonBit core: Loadpath
  reaches the file system through `set_file_system(FileSystem{...})`, Library
  writes and reads the bytes of compiled library files through
  `Library::set_library_store` (`LibraryStore{save, load}`; tests use the
  in-memory `LibraryMemStore`; see "Compiled libraries" below),
  `Load` reads sources through `set_source_file_reader`, `Redirect` and
  Print Universes to a file go through `set_output_file_system` /
  `set_dump_universes_writer` (all default to an abort). The needed parts of
  `System`/`CUnix` and the Unix `Filename` functions are private ports
  (Unix branches only); `Sys_error`/`Unix_error` are `SysError`/`UnixError`.
  OCaml out_channels and `Format` formatters of Topfmt are replaceable
  output functions (`OutChannel`, `Formatter` over src/lib's format engine);
  the default stdout/stderr are line-buffered `println`/`eprintln`.
  `Timeout` uses the cooperative `Control.timeout` (see Lib), the
  instruction counter reports "not supported", `Optimize Heap` does nothing
  (no GC control), NewProfile produces no events.
- **Plugins.** No dynamic linking: `Declare ML Module` loads statically
  linked plugins registered with `Mltop::declare_static_plugin` (Findlib is
  a registry of them).
- **No threads.** `Future` forcing an unassigned blocking
  delegate aborts (it would wait forever upstream); `CEphemeron` keys are
  plain values. `Exninfo` keeps only the stateid part and the location
  (`@lib.LocatedError`); Vernacinterp relocates errors as upstream
  (`real_error_loc`), and errors raised by Synterp reach
  `Vernacinterp.interp`'s caller unlocated, as upstream.
- **Orders.** GlobRef/ModPath sets in Assumptions are traversed in the
  derived MoonBit order (the printed result uses the OCaml order, see
  Printing); DeclareUniv's invented `u0`, `u1`, ... follow the sorted Level
  order where OCaml uses a hash set; identifier maps that are printed use
  `id_map_bindings`.
- **Formatting.** Topfmt's `set_margin` (option Printing Width) also sets
  the margin and maximal indentation of `string_of_ppcmds` (OCaml's
  `Format.str_formatter`, `@lib.str_formatter_geometry`): once the
  summaries are initialized, messages are printed with max indent 49 as
  upstream (e.g. the line break before the expected type in "should be a
  subtype of").
- **Tests.** The `*_test.mbt` files run in one process and share the global
  state (summaries, grammar, opaque table): tests start a fresh library
  (`start_library`, `OpaquesSummary::init()`) and restore the grammar
  (`Procq::freeze`/`unfreeze`) and the summaries (`freeze_full_state` /
  `unfreeze_full_state`) they extend. `vernac_e2e_test.mbt` parses real
  vernacular with `main_entry` and runs it through `Vernacinterp.interp`
  (Corelib's notations, Inductive/Record/Class/Instance, Fixpoint,
  Section/Variable, Module/Module Type/functors, Notation, Arguments, Hint,
  Scheme, Lemma/Qed/Defined/Admitted/Abort, Check/Print/About/Eval and
  error messages compared with upstream outputs). Tactic sentences need
  the Ltac plugin (not ported): proofs run tactics of src/tactics through
  `ComTactic.solve` (the entry point of Ltac's `VernacSolve`) with a tactic
  interpreter registered by the tests.
- **Compiled libraries.** `Library.save_library_to` writes and
  `Library.intern_from_file` reads .vo/.vos files as upstream
  (vernac/library.ml, lib/objFile.ml), with the bytes going through the
  library store:
  - *Layout* (src/lib/obj_file.mbt, `@lib.ObjFile`; integers big-endian):
    magic number `0x436F7121` ("Coq!", upstream's), int32 version
    (`obj_vo_version` = `0x4D420006`, "MB" + format revision, not
    `Coq_config.vo_version`, so a .vo written by OCaml Rocq is rejected),
    int64 position of the summary, the segments (each followed by its
    16-byte MD5), then the summary: int32 count and, per segment in name
    order, its name (int32 length + UTF-8), int64 position, int64 length,
    MD5. Segments: `summary` (`LibrarySummaryDisk`: name, dependencies
    with their digests, `md_ocaml` = "MoonBit", library attributes),
    `library` (`LibraryDisk`: the kernel's compiled library and the synterp
    and interp library objects) and `opaques` (`OpaqueDisk`); no `vm`
    segment. The digest of a library is the MD5 of its `library` segment
    (hexadecimal); compiling an unchanged library gives the same file.
  - *Segment encoding* (`VoWriter`/`VoReader`): a string table (each
    distinct string written once), named side tables, then the body.
    Integers are LEB128 varints (zigzag for signed); a unit is one byte, so
    every value takes at least one byte. Kernel terms go into
    the side table `constr` as a DAG (one entry per distinct node, children
    first), so shared subterms are written once; as upstream (Marshal
    preserves the sharing of the written value), the nodes are not
    hash-consed again on reading. An opaque proof whose body is the entry
    of its handle in an opaque table is written as upstream's `Indirect`
    (its delayed substitutions, each written once per segment in the side
    table `subst`, and its handle): its body is only in the `opaques`
    segment, of its own library or of the library it comes from, which
    Library reads when the proof is forced (`Opaqueproof.repr` gives the
    library and handle). A proof cooked by discharge is written with its
    body. Values that Marshal would write once because the objects of a
    segment share them, but that the generic encoders would copy, go to a
    `VoSharedTable` (one side table per kind, a value written once and
    referred to by index, decoded once and shared on reading): the delayed
    substitutions above and the scope class map of the arguments scope
    objects (`interp.scope_class_map`).
  - *Errors* as upstream: `System.with_magic_number_check` ("File F has bad
    magic number A (expected E). It is corrupted or was compiled with
    another version of Rocq.", same for the version), `error_corrupted`
    ("F: premature end of file. Try to rebuild it."; a segment whose MD5
    does not match its data, or which does not decode, is reported the
    same way), wrapped by Library into "Error when parsing .vo (from file
    F) for library D: ...", and "Compiled library D (in file F) makes
    inconsistent assumptions over library D'" for a dependency whose
    digest changed. The opaque table is decoded on first access
    (`ToFetch`/`Fetched`), but the file is read whole (the `opaques`
    segment is kept, and its MD5 checked when it is fetched); a table that does
    not decode is upstream's "The file F (bound to D) is corrupted, cannot
    load some opaque proofs in it." (raised by the opaque accessor of
    `Global`, whose functions raise `UserError`). The `Sys_error` of the
    library store (a file that cannot be read) is also a corrupted file
    ("F: MSG. Try to rebuild it."), as upstream's `ObjFile.open_in`.
  - *Robustness.* Upstream trusts `Marshal` to reject malformed data; here
    no malformed file may abort or be misread: `ObjFile.open_in` checks
    every count, position and length against the size of the file
    (comparisons by differences, which cannot overflow), the decoders
    reject overflowing varints, non-scalar code points, unknown
    constructors, string indices and side tables, and collection lengths
    larger than the bytes left (`VoReader::length`); the dynamic values
    (generic arguments, terms, tactics, user reductions) are decoded at the
    tag and level implied by the enclosing value (`decode_expected`; the
    level of `GenericArgument[L]` / `UserRedExpr[L]` comes from the trait
    `@pretyping.GenLevel` of `RLevel`/`GLevel`/`TLevel`), and the structure
    of a generic argument must be that of its type. Any violation is a
    `VoDecodeError`, i.e. a corrupted file (src/toplevel/vo_fuzz_wbtest.mbt
    truncates and changes the bytes of a real .vo file and of each of its
    segments). Semantic consistency of well-formed data (e.g. references
    to constants that do not exist) is not checked, as upstream.

### Tactics
All of `tactics/` is ported into `src/tactics` (one package; large modules
are split into `foo.mbt`, `foo_part2.mbt`, ...). Each file header lists its
deviations; the ones that matter across modules:
- **Tactics and failure.** A tactic is `@engine.Tactic[A]` (the Proofview
  monad). Tactic failure is a MoonBit error passed to `tcl_zero`; errors
  raised while running a tactic closure are caught by `Goal::enter` /
  `wrap_exceptions` exactly where OCaml catches exceptions, and
  `Proofview.apply` raises `TacticFailure(e)`. `Tacticals.FailError` is the
  suberror `FailError(level, () -> Pp)`; backtracking (`tcl_or`,
  `tcl_orelse`, `tcl_ifcatch`, `tcl_once`, `tcl_exactly_once`, ...) is the
  engine's stream-based backtracking. A handler that catches only some
  errors re-raises the others explicitly.
- **Names.** OCaml modules that would clash inside one package get a
  namespace or a prefix: `Strategies::`, `RewriteResult`, `RewriteInternal`,
  `RewRule::`, `TcSearch::`, `PropGlobal::`/`TypeGlobal::` (rewrite's
  `GlobalBindings` functor, written once with a `prop` flag); private
  helpers carry a per-module prefix (`tacl_`, `tac_`, `eq_`, `ind_`,
  `hints_`, `rew_`, `rew2_`, `arw_`, `inv_`, `eqdec_`, `ctac_`, ...).
  `Not_found` is an `Option` where it does not escape and
  `@library.NotFound` where callers catch it.
- **Discrimination nets.** `Dn` and `Btermdn` are generic structs
  (`Dn[Y, Z]`, `Btermdn[Z]`) instead of functors; `Z.compare` is the
  `Compare` instance. Btermdn's `compare_term_label` uses
  `GlobRef::raw_compare` / `ProjRepr::raw_compare`, and the
  `Stdlib.compare` fallback on labels follows OCaml's runtime
  representation order.
- **Hint databases.** `Hints` keeps the search table and the hint libobjects
  as `Summary` refs and eagerly registered libobjects; hint db names, hint
  lists and `Print HintDb` follow OCaml's `String.Map`/HMap orders. The
  `nelist` helper type is `@clib.NeList` (src/clib/nelist.mbt).
- **Hooks.** Hooks between tactics modules (`Tactics` ↔ `Equality`,
  `Rewrite`'s setoid reflexivity/symmetry/transitivity, `general_s_rewrite`,
  `intro_decomp_eq`) are direct calls inside the package, except
  `declare_intro_decomp_eq`, kept as a setter as upstream.
  `class_tactics` installs the typeclass resolution hooks
  (`@pretyping.set_solve_all_instances` / `set_solve_one_instance`) and
  `abstract` installs `@proofs.set_abstract_hook` in `fn init`.
- **Printers.** The error printers of `PretypeError`, `RefinerError` and
  unification errors are Himsg's (src/vernac): in src/tactics tests, where
  vernac is not linked, they print as an "Uncaught exception" anomaly
  (`RewriteFailure` prints "setoid rewrite failed: " followed by that), so
  these tests check the errors structurally.
- **Not here.** `add_morphism`/`add_setoid` live in
  `plugins/ltac/comRewrite.ml` upstream and are not part of this port.
  Tactic notations and Ltac interpretation (plugins/ltac) are not ported;
  `Gentactic`/`Stdarg` provide the generic-argument plumbing tactics need.
- **Tests.** `tactics_env_test.mbt` builds a small prelude (`tt_setup()`:
  nat, bool, list, True, False, eq, and, or, ex, sumbool, le, their schemes
  and the `Rocqlib` registrations) shared by the end-to-end tests of every
  module (intro/apply/destruct/induction/rewrite/inversion/auto/eauto/
  autorewrite/typeclasses/setoid rewriting/schemes/reduction).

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
type of each binder without GADTs); registrations run in functions called
from the package's init_order.mbt, and `ARGUMENT EXTEND` values are
top-level `let`s, so they are registered just before the first `fn init`
block that uses them rather than in file order (see "Registration by
top-level `let`"); a file using `ARGUMENT EXTEND a` declares the types
`Wit_a` and `Entry_a` in a code block.

MoonBit runs the `fn init` blocks of the files of a package in an
unspecified order, while OCaml initializes modules in link order. The
grammar files are therefore generated with `coqpp --init NAME`, which emits
the extension blocks as functions `NAME_0`, `NAME_1`, ... run in file order
by `fn NAME()`, and the package's init_order.mbt calls `NAME()` at the
position of the module in the link order (g_prim before g_constr, which
extends `Prim.name`, whose levels g_prim.mlg creates; see "Initialisation
order").

### Plugins

`plugins/ltac` is `src/plugins/ltac` (dune library `ltac_plugin`, findlib
name `rocq-runtime.plugins.ltac`), except `tauto.ml` (its own dune library
`tauto_plugin`), which is `src/plugins/tauto`; `plugins/syntax` (Number
Notation / String Notation, `rocq-runtime.plugins.number_string_notation`)
is `src/plugins/syntax`. Every module and grammar file is ported (the
`.mlg` files are next to their generated `.mbt`, checked by the
`uptodate_*_test.mbt` files).

- **Loading.** Each plugin declares itself to Mltop
  (`Mltop::declare_static_plugin`, standing for Findlib; tauto depends on
  ltac); its grammar rules, TACTIC EXTENDs and VERNAC EXTENDs are activated
  by `Declare ML Module "rocq-runtime.plugins.ltac"` (resp. `...tauto`,
  `...number_string_notation`, `...cc`, `...firstorder`) as upstream. A
  program must import the package for its initialisation to run; the
  driver links all of them. The driver is the library `src/rocqmain`
  (`@rocqmain.run()`), and `src/topbin` is the `rocq` executable that
  calls it, so a program in another module can link more plugins: its
  `main` package imports `bobzhang/rocq/src/rocqmain` and the plugin
  packages, and calls `@rocqmain.run()` (the port of coq-elpi does this). The core libraries of cc and
  firstorder (`cc_core_plugin`, `firstorder_core_plugin`), which have no
  extension point upstream, also declare themselves (without deps) so that
  Prelude.v's `Declare ML Module "rocq-runtime.plugins.cc_core"` (resp.
  `firstorder_core`) succeeds.
- **Initialisation order.** The grammar files are generated with
  `coqpp --init NAME_init`; `src/plugins/ltac/init_order.mbt` runs them,
  with the other initialisers of the plugin, in dune's link order of the
  library (documented there; `Profile_ltac_tactics` comes before
  `G_ltac`). The plugin grammar of the ARGUMENT EXTENDs (top-level `let`s,
  evaluated before the first block that uses them) and their Ltac
  quotations are deferred until g_ltac's grammar is registered
  (`ltac_plugin_defer_static`, src/plugins/ltac/ltac_plugin.mbt). The
  `let () =` blocks of the grammar files are functions run just after
  their file's extension blocks (coretactics', g_class's, g_rewrite's) or
  just before them (extraargs').
- **Ltac AST.** `Tacexpr`'s generic expressions take the ten type parameters
  of upstream's `'a gen_tactic_expr` record of types in a fixed order; the
  recursive `tacexpr` positions are the boxes `RTacexpr` / `GTacexpr`.
- **Exninfo.** The Ltac call trace that upstream attaches to exceptions
  (`ltac_trace_info`) is kept in a slot keyed by the identity of the error up
  to its location (`ltac_trace_info.mbt`); the toplevel printer
  (`Tactic_debug`'s additional error info) reads it and clears it once printed.
  `Proofview.apply` raises `TacticFailure e` located at `e`'s location (as
  OCaml's `Exninfo.iraise`), so its handlers look through `LocatedError`.
- **GADTs.** `Tacentries.ty_sig`, `ml_ty_sig`, `argument_intern/subst/interp`
  are structs of closures built by smart constructors with the types of
  the OCaml constructors (the coqpp API: `Tacentries::ty_arg`, ...); the
  Ltac value tags (`Taccoerce`, `Tacinterp`'s generic-argument registry) are
  checked through `Val` tags and `GenericArgument::view`.
- **Printing.** Printers raise; the extra genarg printers are curried as
  coqpp emits them. Odd spacings of upstream's printers (`rewrite H  at 1`,
  `auto  3`, `[>a | b ]`) are kept.
- **Shared names.** The Stdarg witnesses and Prim/Constr entries that the
  grammar files use unqualified are package aliases in `stdarg_aliases.mbt`;
  `Pltac.in_clause` is `pltac_in_clause` (extraargs' `ARGUMENT EXTEND
  in_clause` defines `in_clause`, the same entry); `Tacenv.register_ltac` is
  `tacenv_register_ltac`; `Taccoerce.pr_value` is `taccoerce_pr_value`.
- **Not available.** No signals (the debugger's SIGUSR1 break), no GC control
  (`Optimize Heap`, `optimize_heap` do nothing), no memprof (`alloc_limit`
  warns as without memprof-limits).
- **Pattern-matching e2e tests.** patterns_e2e_test.mbt (harness of
  src/plugins/ltac2_ltac1/ltac2_e2e_test.mbt) compiles Corelib/Init and
  the test-suite/prerequisite files it needs from the upstream sources
  into an in-memory store and runs, verbatim, the files of
  test-suite/success about pattern matching, parameters and implicit
  arguments in patterns (Case*.v, Cases*.v, CasesDep.v,
  PatternsInBinders.v, ImplicitArguments.v, implicit.v, ...: they must
  compile) and test-suite/output Cases, PatternsInBinders, Implicit,
  Record, RecordImplicitConfusion and bug_9403 (compared with their .out
  files); patterns_e2e_files_test.mbt is generated from them. The plugins
  that Init loads (number_string_notation, tauto, cc, firstorder) are test
  imports of the package. They run before coretactics_test.mbt and
  extraargs_test.mbt (moon runs the files in reverse alphabetical order),
  which leave the grammar of the Ltac plugin activated. As upstream, in
  the default (symmetric) mode a constructor pattern takes the
  inductive's parameters unless they are implicit (`Empty _`, not
  `Empty`, for `Inductive VarMap (A : Type) := Empty | ...`, whose
  parameter is explicit); they are omitted with "Asymmetric Patterns".
- **cc.** `plugins/cc` is `src/plugins/cc_core` (ccalgo, ccprojectability,
  ccproof, cctac) and `src/plugins/cc` (g_congruence.mlg). The term and
  signature `Hashtbl`s are only looked up, never iterated: they are a
  private `CcTbl` bucketing by the OCaml hash with the same equality
  (`find` returns the latest binding). `Int.Set`/`Int.Map`/`PacSet`/
  `PafMap` are sorted sets/maps with the OCaml orders (`PaConstructor`:
  cnode, arity, then `List.compare`), and `Int.Set.choose` is the minimum.
  The polymorphic variants are enums (`Litteral`, `ProofTarget`). OCaml's
  right-to-left evaluation is kept where an exception or a debug message
  can observe it (`lib_ref` lookups, `decompose_term`, the proof
  constructors, the `tclTHENS` lists, `f_equal`'s cuts). The test library
  of the e2e tests is named `Corelib.Init.Logic` for
  `check_required_library`.
- **firstorder.** `plugins/firstorder` is `src/plugins/firstorder_core`
  (formula, unify, sequent, rules, instances, ground) and
  `src/plugins/firstorder` (g_ground.mlg). `Heap.Functional` is
  `@clib.FunctionalHeap[A : Compare]` (src/clib/heap.mbt). The GADT-indexed
  `side`/`identifier`/`pattern`/`'a t` are plain enums and a `Formula`
  struct (combinations the OCaml type checker rules out abort);
  `Formula.Env` is a persistent map keyed by `ConstrData.compare` with a
  memo cell for the lazy normal form; `uid` is a physically compared
  `Ref[Unit]`. `History`, `IS` and the heap use wrapper types whose
  `Compare` is upstream's `Hitem.compare`, `OrderedInstance.compare` and
  the priority difference, so instance order and formula selection follow
  upstream. `Environ.QGlobRef.canonize` is the identity. Right-to-left
  evaluation is kept in `wrap` and in the `List.fold_right`s of
  `re_add_formula_list`/`extend_with_ref_list` (metavariable numbering,
  heap insertion order).
- **derive.** `plugins/derive` is `src/plugins/derive` (derive.ml,
  g_derive.mlg; findlib `rocq-runtime.plugins.derive`, no plugin
  dependency). Derive starts its proof through `DeclareProof::start_derive`
  with the telescope of the derived definitions; Corelib's derive/Derive.v
  activates the VERNAC EXTEND, the `SuchThat` keyword and the warning
  `deprecated-derive-suchthat`. The `Vernacentries.DefAttributes` parser
  of the rules is the package-level `gderive_def_attributes` (coqpp
  `--qualid Vernacentries.DefAttributes=gderive_`). OCaml's right-to-left
  `List.map2 ... @ [make ...]` makes the lemma's `CInfo` first. The e2e
  tests run upstream's test-suite/success/Derive.v and the Derive bug
  tests (`Declare ML Module` for `Require`, `O`/`S O` for numerals); the
  driver compiles Corelib's Derive.v and test-suite/success/Derive.v as
  they are.
- **btauto.** `plugins/btauto` is `src/plugins/btauto` (refl_btauto.ml,
  g_btauto.mlg; depends on ltac). The submodules are namespaces
  (`RocqList`, `RocqPositive`, `BtEnv`, `BtBool`, `Btauto`; `Btauto.tac` is
  `Btauto::tac()`). `Env`'s `ConstrData` hashtable is a `@hashmap` (its
  order is not observable, `to_list` sorts by index). OCaml's right-to-left
  evaluation is kept in `Bool.quote` (it numbers the atoms, hence the order
  of the counterexample) and in term construction. The lazy counterexample
  message is a memoised closure; an error raised while computing it is
  printed as the message.
  Stdlib's Btauto theory is not available: the e2e tests define a stand-in
  (Stdlib's `formula`/`formula_eval` and `Register` names, a truth-table
  decision procedure, an axiomatic soundness lemma), so which
  counterexample is printed is not compared with upstream.
- **rtauto.** `plugins/rtauto` is `src/plugins/rtauto` (proof_search,
  refl_tauto, g_rtauto.mlg; depends on ltac). `Int.Map`/`Int.Set`/`Fmap`
  are sorted maps/sets; `Form`'s `Compare` is upstream's `FOrd.compare`, so
  the proof search (which hypothesis is chosen, the order of the
  alternatives, I_Or_r before I_Or_l) and the state printer follow
  upstream. The search's `Not_found` is `@clib.NotFound`; `Search` is the
  `search_*` functions. The reflexive term is built right to left as OCaml
  evaluates it, so a missing `Register` is reported as upstream. Stdlib's
  theory is not available: the e2e tests define Bintree/Rtauto inline (same
  `Register` names, `Reflect` an axiom with Stdlib's statement), so Qed
  checks the reflexive proofs; the unit is named `Stdlib.rtauto.Rtauto` for
  `check_required_library`.
- **ring.** `plugins/ring` is `src/plugins/ring` (ring_ast; ring, split
  into ring.mbt and ring_part2.mbt (fields); g_ring.mlg; depends on ltac).
  The carrier tables are summaries keyed by `Termops.ConstrData::compare`
  (Print Rings/Fields list structures in upstream's order); the theories
  are `global_object_nodischarge` objects ("tactic-new-ring-theory",
  "tactic-new-field-theory", payloads `RingInfo`/`FieldInfo` with generated
  codecs) with substitution; the module-level `add_map` /
  `declare_reduction` effects are `init_ring_1..4` in init_order.mbt.
  Renamed: the field `subst_th` is `subst_field_th`, `error` is
  `ring_error`. Stdlib's ring theories and Ltac (`ring`, `field`,
  `ring_simplify`) are not available: the e2e tests compile minimal
  `Stdlib.setoid_ring.{Ring_base, InitialRing, Field_tac}` stand-ins (with
  the `Register` lines and stand-in `ring_lemmas`/`field_lemmas` Ltac)
  into an in-memory library store and check Add Ring/Field with every
  modifier, the errors, Print Rings/Fields, the arguments ring_lookup /
  field_lookup pass to their continuation, protect_fv, simpl_field_expr and
  functor substitution; actual ring normalisation is not exercised.
- **nsatz.** `plugins/nsatz` is `src/plugins/nsatz_core` (utile, polynom,
  ideal, nsatz, plus q.mbt, the subset of Zarith's `Q`/`Z` it uses) and
  `src/plugins/nsatz` (g_nsatz.mlg). The functor `Polynom.Make(C)` is the
  trait `Coef` and the generic `Poly[C]` (functions `Poly::name`);
  `Ideal.Make(P)` is generic functions over the trait `PolynomS`, which
  `Poly[C]` implements. nsatz's `BigInt` is `impl Coef for
  @bigint.BigInt`, with `Big_int_Z`'s Euclidean `div`/`mod`
  (`z_ediv`/`z_erem`). `NotInIdealUpdate` carries a generic value, so
  `test_dans_ideal`/`pbuchf` return `Result` where upstream raises it.
  `Poly.equal` raises `Invalid_argument` on arrays of different lengths as
  upstream; `Ideal.equal` catches it, so the `Hashpol` tables are
  `@hashmap.HashMap`s with unobservable hashes. Right-to-left evaluation is
  kept for the `Rocqlib.lib_ref` lookups. The smart constructors
  `const`/`pow`/`add`/`mul` are `term_*` (`const` is a keyword). Stdlib's
  Nsatz.v is not available: the e2e tests define lists, positive/N/Z and
  `PExpr` inline with their `Register` names and call `nsatz_compute` on
  hand-reified problems, checking the certificates.
- **micromega, zify.** `plugins/micromega` is three packages, as its
  three dune libraries: `src/plugins/micromega_core` (micromega.ml, the
  extracted checker, ported mechanically with the naming scheme in the
  header of micromega.mbt; numCompat, mutils, sos_types, sos_lib, sos, and
  csdpcert's prover functions), `src/plugins/micromega` (vect, itv,
  polynomial, linsolve, simplex, certificate, persistent_cache,
  coq_micromega, g_micromega.mlg) and `src/plugins/zify` (zify,
  g_zify.mlg). `src/zarith` is the subset of Zarith they use (`Z` as
  `@bigint.BigInt` functions `z_*` with Zarith's rounding: `z_div`/`z_rem`
  truncate, `z_ediv`/`z_erem` Euclidean, `z_fdiv`/`z_cdiv`; nonnegative
  `z_gcd`/`z_lcm`; and `Q` with its special values 1/0, -1/0, 0/0 and
  Zarith's printing). Upstream modules are namespace types (`Vect`,
  `Simplex`, `Certificate`, `McHash` for `Mutils.Hash`, ...); names that
  clash take their module as prefix. Deviations: no process can be
  spawned, so `csdpcert` is not an executable and the CSDP-based tactics
  (sos, psatz) look up `.csdp.cache` first and otherwise fail with
  upstream's "Skipping the rest of this tactic: ... CSDP" message (Sos'
  calls to `csdp` go through settable hooks that fail by default);
  persistent caches use VoCodec instead of Marshal and the file
  operations of `set_pcache_file_system` (installed by `src/rocqmain`; the
  default has none, so the provers run uncached): records are appended and
  read under a `lockf` lock, as upstream, since compilations running at the
  same time (`make -j`) share the files. The
  options and the plugin declarations are registered in init_order.mbt
  (dune link order). Stdlib's micromega theory is not available: the e2e
  tests (micromega_e2e_test.mbt) define Stdlib's syntax types, evaluation
  functions and `Register` names inline, with the checkers
  `ZTautoChecker`/`QTautoChecker` and their computation as axioms, and
  run `lia`, `nia`, `lra` (`xlia zchecker`, ...) to `Qed`, the witness
  generators and the options; the certificates are checked against the
  extracted checker by unit tests.
- **rocq-micromega-plugin.** The opam package rocq-micromega-plugin
  (github rocq-prover/micromega-plugin, master c5a80bb191, LGPL-2.1; a
  copy of Rocq's micromega made independent of Stdlib: theories with the
  logical name `micromega_plugin`, tactics `mp_lia`, `mp_wlia`, ...,
  and `tify`) is not part of Rocq; its two dune libraries are
  `src/plugins/micromega_plugin` (findlib `rocq-micromega-plugin.plugin`)
  and `src/plugins/micromega_tify` (`rocq-micromega-plugin.tify`), declared
  to Mltop under these names (deps: ltac) and linked by `src/rocqmain`, so
  that the package's theories (`Declare ML Module
  "rocq-micromega-plugin.plugin"` / `".tify"`) load them; Rocq's own
  micromega and zify plugins are untouched and can be loaded together with
  them, as upstream (distinct plugin names, options, registered
  references, summaries, CDebug flags). Upstream's modules identical to
  Rocq's (vect, itv, polynomial, linsolve, simplex, micromega, mutils,
  numCompat, sos, sos_lib, sos_types; csdpcert is not linked) are reused
  from `micromega`/`micromega_core` (`reuse.mbt`); what differs is ported:
  coq_micromega (options prefixed with "Micromega", references
  `micromega_plugin.*` for the syntax types and `rat.Q.type`/`Qmake`,
  tactics renamed `mp_*`), persistent_cache (version 15585, hash mask
  0x3FFFFFFF), certificate (only its option "Micromega Dump Arith": [lia]
  and [nlia] are `@micromega.Certificate::lia_dumped_to`/`nlia_dumped_to`
  applied to it), g_micromega.mlg (through coqpp), and tify.ml (zify.ml
  with a target type and scored operator matching; ppx_optcomp's branches
  for Rocq > 9.3) and g_tify.mlg (deprecation warnings for the `Zify`
  forms). `coq_micromega*.mbt`, `persistent_cache.mbt` and `tify*.mbt` are
  copies of the ports of Rocq's coq_micromega and zify, regenerated with
  upstream's changes by `scripts/micromega_plugin_copies.py` (re-run it
  after changing the originals). Module-level state of the reused modules:
  Simplex's `profile_info` ("Show Lia Profile") is per plugin, as upstream
  (`@micromega.Simplex::with_profile_info`, made current by the plugin's
  `lia`/`nlia` and its profile printer, `micromega_plugin/simplex.mbt`);
  Polynomial's `MonT` and `max_nb_cstr` are reset by every prover
  (`develop_constraints`), `nb_pivot` by every `integer_solver`, so sharing
  them is unobservable; Certificate's counter naming the "Dump Arith" files
  and the file operations of the persistent caches
  (`@micromega.pcache_file_system`) are shared. Initialisation
  (init_order.mbt): link order of the built `.cma`s (Certificate,
  Coq_micromega, G_micromega; Tify, G_tify); as for every statically linked
  plugin, the options, summaries and warnings exist from startup rather
  than from `Declare ML Module`. Verification:
  `scripts/micromega_plugin_cmp.py` (paths of this machine: the package
  in `~/.cache/rocq-mbt/micromega/up`, its oracle build in `.../oracle`)
  compiles the package's 16
  theories (`-R theories micromega_plugin`, dependency order), its
  test-suite (witness_tactics.v) and extra tests
  (`scripts/micromega_plugin_extra`: more
  witnesses, options, "Show Lia Profile" with both plugins, tify with and
  without Stdlib, `Print ML Modules`) with upstream Rocq (the oracle plugin
  on OCAMLPATH) and with topbin, each in its own copy: all identical
  (exit codes, messages, .glob) except the value printed by `Test
  Micromega Lia Depth` (OCaml's `max_int`, 2^62-1, is 2^31-1 here, as for
  Rocq's micromega).
  Regression check of Rocq's own micromega/zify:
  `scripts/micromega_stdlib_cmp.py` runs Stdlib's test-suite/micromega/*.v
  and output/InfoMicromega.v twice each (the second run reads the
  persistent caches) with both Rocqs: 78/78 runs identical.
- **extraction.** `plugins/extraction` is `src/plugins/extraction` (one
  package; init_order.mbt in dune link order: Miniml, Table, Mlutil,
  Common, Scheme, Modutil, Ocaml, Json, Haskell, Extraction, Extract_env,
  G_extraction). The naming convention for names that clash between
  upstream modules is in the header of miniml.mbt (the later module in link
  order takes its module name as prefix: `mlutil_type_expand`,
  `extraction_extract_inductive`; the backends prefix every item with their
  module name except `ocaml_descr`, `haskell_descr`, `scheme_descr`,
  `json_descr`). Table's options, summaries and 12 superglobal library
  objects ("Extraction Inline", "Extraction Lang", "ML extractions", ...;
  payloads with generated codecs) are kept-alive top-level `let`s in
  table.ml's source order; the output directory goes through vernac's
  output file-system hook (`system_mkdir`, `system_output_directory`);
  `Hook.make` is a cell set by the Extraction block of init_order.mbt
  (`init_extraction`); OCaml `==` on kill reasons and the Smart maps is
  `physical_equal`; native chars and strings are `Byte`/`Bytes`. In
  extraction.mbt the private exceptions `I` and `NotDefault` are an early
  return and an option result; right-to-left evaluation is
  kept where meta numbering or table caches observe it. The backends are
  line-for-line ports; the printers raise, so they use private Pp list
  combinators taking raising closures (pp_raise.mbt), and the `++` operands
  with side effects (`pp_global`, `pp_modname` update the renaming tables)
  are computed right first. Upstream quirks are kept (OCaml files start
  with an empty line, JSON doubles `"` inside strings, Scheme's
  `force`/`letrec` breaks are always line breaks). backends_wbtest.mbt
  checks the printers against upstream's Extraction*.out,
  extraction_projection.out, bug7348.out, bug_20711.out, bug_17369.out and
  bug_19806.out. Extract_env writes the extracted files through the
  toplevel's output file-system hook (`@vernac.system_open_out`), so the
  tests use an in-memory file system; Modutil's iteration callbacks cannot
  raise, so Extract_env collects the references first and then adds them.
  `Extraction TestCompile` cannot run `ocamlfind` (no process spawning): it
  extracts into the temporary files and raises the warning
  `extraction-test-compile-skipped` instead of printing "Extracted code
  successfully compiled". extraction_e2e_test.mbt runs upstream's
  test-suite/output Extraction_infix, Extraction_matchs_2413,
  extraction_projection, EmptyExtraction, Extraction_callback_regressions,
  bug7348, Extraction_ffi and Qf_extraction against their .out files (with
  in-memory .vo libraries; adaptations documented there), plus snapshots of
  success/bugs files, the four languages, the file-writing commands and the
  tables. `scripts/corelib_plugins.sh` compiles Corelib/Init, then
  derive/Derive.v, extraction/Extraction.v, ExtrOcamlBasic.v and
  ExtrHaskellBasic.v in dependency order, all OK; with the driver, the
  output of those upstream test files matches their .out files except for
  the TestCompile line and the `./output/` path prefix. Known limitation,
  outside extraction: constants reached through `Include` or a module alias
  raise a kernel anomaly ("Constant ... does not appear in the
  environment"), which blocks test-suite extraction_dep.v and bug_20989.v.

- **ssreflect.** `plugins/ssrmatching` is `src/plugins/ssrmatching`
  (ssrmatching.ml in ssrmatching{,_part2,_part3}.mbt; g_ssrmatching.mlg;
  plugin `rocq-runtime.plugins.ssrmatching`, depending on ltac),
  `plugins/ssr` is `src/plugins/ssr` (one package: ssrast, ssrprinters,
  ssrcommon, ssrview, ssrvernac.mlg, ssrtacticals, ssrbwd, ssrelim,
  ssrequality, ssripats, ssrfwd, ssrparser.mlg, ssrtacs.mlg; large modules
  split into `_part2`/`_part3` files; plugin
  `rocq-runtime.plugins.ssreflect`, declared in ssr_plugin.mbt) and
  `plugins/ssrrewrite` is `src/plugins/ssrrewrite` (ssrrewrite.mlg; plugin
  `rocq-runtime.plugins.ssreflect_rewrite`). Each package has an
  init_order.mbt in dune link order; the module-level effects (`let _ =
  add_internal_name ...`, `Tacenv` registrations, `register_ssrtac`,
  grammar extensions) are `init_*` functions or kept-alive registering
  `let`s. Names that clash between modules of the ssr package take a module
  prefix (`ssrv_`, `ssrip_`, `ssrf_`, ...; documented in each file header);
  the entries and witnesses shared by the three .mlg files are aliased in
  ssr_aliases.mbt. Library objects: `VIEW_ADAPTOR_DB` (ssrview, payload
  `(AdaptorKind, GlobConstr)`) and `SsrGrammar` (ssrparser, payload
  `TacticGrammarObj`, the `register_ssrtac` aliases), plus the ML-tactic
  cache objects of `Mltop`. The raw/glob types of the ARGUMENT EXTENDs
  have generated codecs (vo_codec_gen.mbt); `Cpattern` (ssrmatching),
  `AdaptorKind`, `AstGlobEnv`, `AstClosureTerm` and `TacticGrammarObj`
  have hand-written ones (a closure's interpretation, when present, is not
  storable: encoding it aborts, and decoding gives `None`). The private
  exceptions (`NoMatch`, `FoundUnif`, `NotEnoughProducts`, ...) are private
  suberrors or option results; `List.memq`/`==` on terms and tuples are
  `physical_equal` or structural equality as documented per file;
  `Environ.QConstant/QGlobRef/QProjection.equal` are `==` (canonical
  names). The TACTIC EXTEND `WARN` closure of ltac (`Tacentries`) may
  raise, as ssrtacs needs. Tests: registration tests, white-box tests of
  the printers, intro patterns and parsers, ssr_e2e_test.mbt (41 tests:
  test-suite/output ssr_clear, ssr_error_multiple_intro_after_case,
  ssr_explain_match and ssr_under against their .out files, and about 40
  test-suite/ssr scripts) and ssrrewrite_e2e_test.mbt (13 tests:
  warn_ssr_rewrite.out and the scripts that use ssreflect's `rewrite`),
  with a prelude of Init and the verbatim ssrmatching.v, ssrclasses.v,
  ssrunder.v, ssreflect_rw.v (and ssreflect.v) sentences.
  `scripts/corelib_ssr.sh [ROCQ_SOURCES [WORKDIR]]` compiles Init, the
  Program/Relations/Classes files they need, then ssrmatching/ssrmatching.v
  and ssr/{ssrclasses, ssrunder, ssreflect_rw, ssreflect, ssrfun, ssrbool,
  ssrsetoid}.v in dependency order: all 8 compile. With the driver, the 95
  files of test-suite/ssr compile (after test-suite/prerequisite's
  ssr_mini_mathcomp.v and ssr_ssrsyntax1.v and Corelib's Setoids), and the
  output of test-suite/output ssr_clear, ssr_error_multiple_intro_after_case,
  ssr_explain_match, ssr_multirule_universes, ssr_pred, ssr_under and
  warn_ssr_rewrite matches their .out files (run from the test-suite
  directory for the `./output/` prefix).
- **Ltac2.** `plugins/ltac2` is `src/plugins/ltac2` (one package, dune
  library `ltac2_plugin`, plugin `rocq-runtime.plugins.ltac2` declared in
  ltac2_plugin.mbt: tac2expr, tac2qexpr, tac2types, tac2dyn, tac2bt,
  tac2val, tac2env, tac2ffi, tac2print, tac2subst, tac2syn,
  tac2typing_env, tac2externals, tac2extffi, tac2match, tac2quote,
  tac2core, tac2tactics, tac2stdlib, tac2interp, tac2intern, tac2entries,
  tac2extravals and g_ltac2.mlg; large modules split into `_partN` files)
  and `plugins/ltac2_ltac1` is `src/plugins/ltac2_ltac1` (tac2quote_ltac1,
  tac2stdlib_ltac1, tac2core_ltac1, g_ltac2_ltac1.mlg; plugin
  `rocq-runtime.plugins.ltac2_ltac1`). Each package has an init_order.mbt
  in dune link order (one `fn init` per registering `let` or former `let
  () = ...`). Public names that clash between modules take the module name
  without `tac2` as a prefix (`quote_of_int`, `typing_env_unify`,
  `entries_register_notation`, `core_map_repr`, ...) and private items a
  `t2foo_` prefix (conventions in tac2expr.mbt's header; each file header
  lists its deviations). Main representation choices: Ltac2 closures are
  n-ary MoonBit functions (`Closure { arity, frame?, f }`, partial and
  over-application in `Tac2val.apply`); `Exninfo` (the Ltac2 backtrace and
  the fatal flag attached to an exception) is emulated by a table of the
  recent errors and their `ExnInfo` (tac2bt.mbt: `exninfo_record`,
  `exninfo_info`, `exninfo_iraise`, `tcl_zero_info`; `Exninfo.reify` is
  `exninfo_null`), and the additional error info is not printed for
  `TacticFailure e`, whose handler prints `e` with the same info; `('a, 'b)
  Arg.tag` is `ArgTag[A, B]` (two `Dyn` tags sharing a name, payloads
  erased as `RawExt`/`GlbExt`, stored in libraries through per-tag codecs);
  `ValStr` is a `FixedArray[Byte]` and Ltac2's `int` is a 32-bit `Int`;
  `Tac2syn`'s typed syntax classes are `Syntax[A]`/`SyntaxSeq[A]` records
  of a marshallable representation and a projection (`SyntaxSeq::erase`
  replaces the existential of the "seq" class); Tac2quote's `wit_ident` and
  `wit_reference` are `quote_wit_ident`/`quote_wit_reference` (the Stdarg
  ones are used unqualified by g_ltac2.mlg). Library objects (tactic,
  type, constructor, notation, abbreviation, redefinition, scope objects)
  have generated codecs (vo_codec_gen.mbt). `scripts/ltac2.sh
  [ROCQ_SOURCES [WORKDIR]]` compiles Init, then the 43 files of
  theories/Ltac2 (`-boot -noinit -R <Corelib> Corelib -R . Ltac2`, the
  flags of its _CoqProject/dune) in dependency order: all 43 compile. With
  the driver (Ltac2 in user-contrib of a `-coqlib`), the 54 files of
  test-suite/ltac2 compile (with Corelib's Setoid, PrimInt63, PrimArray
  and BinNums) and the output of the 14 test-suite/output/ltac2*.v files
  matches their .out files. Tests: registration and uptodate tests,
  tac2bt_test.mbt (the `Exninfo` emulation, `unify0`), and
  ltac2_e2e_*test.mbt in src/plugins/ltac2_ltac1 (72 tests: the 54 files of
  test-suite/ltac2 must run without error, the 14 test-suite/output
  ltac2*.v files must print their .out file, 4 regression tests: user-name
  equality of constants, inductives, constructors, projections and case
  infos under Include and module aliases, byte-string keys of `FSet`/`FMap`,
  `clear_err_info` dropping the location, intern error locations and
  orders; the harness emulates the
  STM's `Undo` and the command location of unlocated warnings), which
  first compile Corelib/Init, the Corelib files the tests need and the
  whole Ltac2 library from the upstream sources into an in-memory library
  store. The web playground loads Ltac2 (`-Q /ltac2 Ltac2`).
- **funind.** `plugins/funind` is `src/plugins/funind` (one package, dune
  library `funind_plugin`, plugin `rocq-runtime.plugins.funind` declared
  in funind_plugin.mbt with its dependencies ltac and extraction):
  indfun_common, glob_termops, glob_term_to_relation, recdef,
  functional_principles_types, functional_principles_proofs,
  gen_principle, invfun, indfun and g_indfun.mlg (large modules split into
  `_partN` files). init_order.mbt runs the registrations in dune's link
  order (Indfun_common, Recdef, Invfun, Indfun, Glob_termops,
  Glob_term_to_relation, Functional_principles_proofs,
  Functional_principles_types, Gen_principle, G_indfun; the computation
  is in its header): Indfun_common's summaries, options and the
  superglobal `FUNCTIONS_DB` object (payload `FunctionInfo`, generated
  codec), Gen_principle's warnings, then G_indfun's extension blocks one
  by one (its `let () =` vernac printer of `function_fix_definition` is
  `init_g_indfun`). The exceptions `Building_graph`, `Defining_principle`,
  `ToShow` are suberrors carrying the wrapped error and are matched through
  `@lib.Loc::strip`; the printers of the ARGUMENTs use raising copies of
  the Miscprint printers (pp_raise.mbt). Names that clash between modules
  take a module prefix (`gtr_`, `gp_`, `invfun_`, `indfun_`, `gind_`, ...;
  documented in each file header). OCaml's `DirPath.make` takes the
  identifiers innermost first, the port's outermost first: the paths of
  `find_reference`, `tauto` and `ltof` are given in the port's order.
  Deviation: maps keyed by constants
  iterate in the `KerPair` order of the port (the user order) instead of
  `Cmap`'s canonical order. Corelib has no funind directory (FunInd.v,
  Recdef.v and Wf_nat.v are in Stdlib, not in the sources), so
  `scripts/corelib_funind.sh [ROCQ_SOURCES [WORKDIR]]` compiles Init,
  extraction/Extraction.v and test-suite/prerequisite's funind.v and
  vector.v in dependency order, then the upstream test files that use the
  plugin (test-suite/success has none in this version): bugs/bug_4250,
  bug_4502, bug_5372, bug_6719, bug_11846, bug_12417, bug_12713,
  bug_21513 and output/bug_16565 (compared with its .out file).
  All 9 compile (the output of bug_16565 matches its .out file). Tests:
  registration and uptodate tests and funind_e2e_test.mbt (24 tests: the 8
  bugs files must compile, bug_16565 must print its .out file, and the
  examples of doc/sphinx/using/libraries/funind.rst plus scripts for each
  command, structural, measure and wf `Function`, functional
  induction/inversion, Generate graph, Functional Case and the errors,
  against transcripts of the port, with the emulated `Reset` of the STM),
  which first compiles Corelib/Init,
  Extraction.v, the prerequisites and stand-ins of Stdlib.Arith.Wf_nat and
  Stdlib.funind.Recdef (the modules the well-founded `Function` needs,
  proved with Corelib alone) into an in-memory library store.

### Extraction to MoonBit

Not a port of upstream: `src/plugins/extraction_moonbit` is a new backend
of `plugins/extraction` (plugin `rocq-runtime.plugins.extraction_moonbit`,
depending on the extraction plugin; init_order.mbt declares it and calls
`register_language(External("MoonBit"), moonbit_descr)`; linked into
src/topbin and src/web). `plugins/extraction` is unchanged apart from
helpers made `pub` and one hook (below). `Extraction Language MoonBit`
selects it.

- **Functor applications.** As Haskell and Scheme, MoonBit has no
  functors: extract_env expands a functor application `F(X)` into the
  signature computed by the kernel (`expand_mexpr`). Upstream, for a
  functor with an opaque signature (`Module F (X : S) : T. .. End F`,
  e.g. CompCert's `UnionFind.UF` or Kildall's `Backward_Dataflow_Solver`),
  that signature is `T`, whose constants have no body: the application
  is extracted as aborting axioms (upstream's Haskell and Scheme
  extractions have the same gap; OCaml keeps `F(X)` and runs the code of
  `F`). The MoonBit backend registers its language with
  `register_implementation_expansion` (extract_env.mbt, not upstream):
  for such languages, the functor at the head of the application is
  given its implementation as signature in the environment of the
  expansion (`implementation_env`), so the application is extracted from
  the code of the functor, as for a functor with a transparent signature
  (`<:`). OCaml, Haskell, Scheme and JSON are unchanged. Only a functor
  defined interactively is handled (`mod_expr = Struct`): an alias of
  such a functor, or one defined by an application
  (`Module G := F`, `Module F (X : S) : T := H(X)`), still gives axioms.
  A `Parameter t : Type` of `T` implemented by an inductive is the
  inductive in the expansion while code outside it may refer to the
  constant `t` (as in a non-functor module with an opaque signature).

- **Typed mode (default).** Inductive types become `pub(all) enum`s
  (records with all fields named become `pub(all) struct`s, built with
  `T::{ f: .. }` and matched with `{ f: p }`), constructors are always
  qualified (`List::Cons`), type variables are uppercase, functions are
  `pub fn[A, ..]` with typed parameters. Calls are uncurried up to the
  arity of the definition (min of its lambdas and the arrows of its type;
  for axioms and `Extract Constant`, the arrows of the type): saturated
  `f(a, b)`, over-application `f(a, b)(c)`, partial application an eta
  `fn(x) { f(a, x) }`, whose arguments are evaluated once, before the
  closure (`{ let a__1 = e; fn(x__2) { f(a__1, x__2) } }`). Local `MLlam`s
  are curried closures. With `Extraction Conservative Types`, the logical
  arguments that patterns and constructor applications keep (upstream's
  OCaml output has the same mismatch) are dropped according to
  `extracted_constructor_mask` (a helper added to plugins/extraction). A constant of
  arity 0 that is a fixpoint, polymorphic, raises (`MLexn`, axioms) or has
  an enumeration type (also an `Extract Constant`) is a thunk `name()` (top-level `let`s are evaluated
  eagerly in dependency order; the enumeration case works around a moonc
  wasm-gc linker crash, Key_not_found, when such a `let` is used from
  another package). Local fixpoints are local `fn`s, mutual ones
  `letrec f = fn .. and g = fn ..`. Singleton inductives become type
  aliases; aliases of a bare type variable (`sig`, which MoonBit rejects)
  are expanded. Coinductive types are `RocqLazy[T]` (memoized, aborting on
  reentrant forcing), constructors `RocqLazy::make(fn() { .. })`, matches
  force. Tunknown is `RocqObj`; logical types and `__` are `Unit`;
  unrealized axioms abort.
  The universal version (`RocqObj::Lz`) of a typed lazy value of a type
  without parameters keeps a way back to it (`back`, through a typed cell
  as for customs), so converting back and forth gives the same value
  instead of one more layer of conversion: CompCert's extracted Menhir
  interpreter converts its token stream at each step, which was quadratic
  (parsing qsort.c: 7.3 s, now 0.1 s).
- **Universal mode.** A declaration that the type system cannot express
  (it contains `MLmagic`, uses a nested/non-regular inductive, or calls a
  universal declaration without facade) is printed over the universal
  type `RocqObj` (`Con0(tag)` .. `Con8(tag, a, ..)`, `Fun`, `Lz`, boxes of custom types:
  `B I L D Z S C By U Opt PA Tup`) as `name__u`, followed by a typed facade
  `name` converting arguments and result when its type is closed (no type
  variables). Every typed inductive then has `t__to_obj`/`t__of_obj`
  conversions (taking both conversions of each parameter). A fixpoint
  group is universal as a whole. `Set Extraction MoonBit Universal`
  (goptions) prints every declaration this way. A custom inductive whose
  MoonBit type has no box is an error in universal code.
- **Universal contagion** (not in upstream). Converting a value of a
  recursive inductive type (a list, a tree) between the typed and the
  universal representations copies it, so a typed caller threading such a
  value through a universal function converted it at every call. A typed
  declaration that passes a variable of a recursive type to a universal
  one with facade is therefore universal too (forward, in the collect
  pass). Conversely, the typed declarations of the same structure that
  universal code calls with such a variable, whose result has a recursive
  type, or that are constants of a recursive type, become universal
  (backward, iterated to a fixed point). CompCert's extracted Menhir
  interpreter (`step`, `parse_fix`, `state_of_stack`, `prod_rhs_rev`) no
  longer converts its stack at each step (parsing 2.2x faster), nor its
  register-allocation validator its sets (`EqSet`). Test: corpus
  contagion.v.
- **Customs.** Types: a string with `$0..` for the arguments, or the
  arguments appended in brackets. Constructors: `""` is a tuple, an
  identifier is a constructor (usable in patterns), anything else is
  applied (then a match function is required: `(m)(f1, .., fn, x)`, with
  `fn(_) { .. }` for constant constructors). ExtrMoonBitBasic, Nat, Z
  (positive/N/Z as BigInt, floor division as Rocq), Int63 (Int64 masked to
  63 bits), Floats (Double), PArray (`RocqPArray`, copy-on-write) and String
  (PrimString as Bytes) are in theories/. Primitive types found by the
  retroknowledge print as Int64, Double, Bytes, `RocqPArray[A]` without
  customs; the literals are printed accordingly.
  A constant extracted inline as `"(&&)"` or `"(||)"` (andb and orb in
  ExtrMoonBitBasic, as `(&&)`/`(||)` in upstream's ExtrOcamlBasic) is
  printed infix when applied to two arguments, so its right operand is
  evaluated only when needed (CompCert's Selection relies on it); partly
  applied, it is a closure.
- **Evaluation order** (moonbit_expr.mbt, "Evaluation order"). ocamlopt
  evaluates the arguments of an application (then the function, then the
  calls, also for an over-application), of a constructor, the components
  of a tuple and the fields of a record right to left; MoonBit left to
  right, the function first, and `f(a)(b)` calls `f(a)` before `b`.
  Extracted code calls effectful foreign functions (Jasmin's fresh
  variables), so when two components are not effect-free (syntactically,
  or calls of constants whose bodies call no custom constant, no variable
  and nothing over-applied: a greatest fixpoint per printed structure), or
  one, and the function or an intermediate call is effectful, they are
  bound with `let` right to left first: `{ let o__1 = e2; let o__2 = e1;
  C(o__2, o__1) }` (`o__N`: a counter of their own, so that the other
  generated names do not change). The code is unchanged otherwise.
  Exception, as in OCaml: the scrutinee tuple of a `match` with several
  branches is evaluated left to right (extraction prints a single-branch
  match as `let (x, y) = (e1, e2) in`: right to left). corpus/evalorder.v
  checks the order against upstream's OCaml extraction of the same file.
- **Files.** Names are MoonBit identifiers by an injective encoding
  (after an underscore, `_` is written `U_` and `U` is `UU`; `'` is `__q`;
  other characters `__u<hex>_`), so the generated names, which all contain
  `__` (`x__1`, `f__u`, `t__to_obj`), never capture or clash with Rocq
  names; keywords and prelude names are renamed with a digit. `Extraction "f"` and Recursive
  Extraction append the runtime (only the parts the text uses) to the
  file. `Separate Extraction`/`Extraction Library` (modular) write one
  MoonBit package: one .mbt per Rocq file, items prefixed by their module
  (`datatypes_app`, `Datatypes_List`), one shared `rocq_runtime.mbt`, and an
  empty `moon.pkg` if absent.
- **Tests.** moonbit_e2e_test.mbt (in-process, reviewed snapshots of the
  printed code, the file-writing commands and the errors);
  `scripts/extraction_moonbit.sh WORK` compiles Corelib and the support
  files, extracts each corpus file (corpus/: lists and sorting, binnums,
  records with Type fields, sigma, dependent if, mutual inductives and
  fixpoints, streams, primitives, strings, peano, separate, conservative
  types, review: regressions of the agy review, and functors: patterns
  of CompCert, i.e. applications of functors with opaque signatures,
  nested match/if, polymorphic local functions; evalorder: OCaml's order
  of evaluation; closed: shared terms and constants; effects: regressions
  of the second agy review; corners: of the last ones; primops: the primitive operations, with the
  values computed by upstream's Rocq) in typed and
  universal mode into a fresh MoonBit module with a `main`, runs it on
  native, wasm-gc and js and compares with NAME.expected; then compiles
  (`moon build`) what the upstream test-suite extraction files without
  Stdlib or OCaml customs extract (env: TARGETS, MODES, ONLY, UPSTREAM,
  ROCQ_NATIVE_MODE). The playground example "Verified function extracted
  to MoonBit" (web_smoke.mjs checks it) uses ExtrMoonBitBasic/Nat, which
  scripts/build_web.sh compiles and packs.
- **Copies of inductives.** An expanded module that is a copy of another
  (`Module L := LAT` in Kildall's `Dataflow_Solver`, applied to
  ValueDomain's `VA`) contains copies of its inductives, whose canonical
  kernel name is the original (upstream's core records that in
  `ind_equiv` for OCaml only, printed `type t = M.t = ..`). The backend
  reads it from the kernel name: a copy is printed as an alias of the
  original (`pub type L_t = VA_t`), and its constructors, record fields
  and conversions are those of the original, when that one is extracted
  (`mb_equivs`, `mb_canon`); otherwise the copy is printed as usual.
  Singletons (a type alias anyway), inductives represented by `RocqObj`
  and custom inductives are always printed as usual. Unlike OCaml, the original
  is not added to the extracted code: two copies of an inductive that is
  not itself extracted are distinct MoonBit types.
- **Customs in the universal representation.** A custom type without a
  box of its own (not Bool, Int, ..., tuples) and without parameters
  (`Extract Constant Cabs.loc => "GlueCabsLoc"`, CompCert's verified
  parser) is boxed as `RocqObj::Foreign`, a closure that puts the value in
  the cell of its type (`rocq_foreign_to_obj` / `rocq_foreign_of_obj`, the
  classic universal type by closures and references: typed, on every
  target). The cells (`rocq_foreign_cell__T`) are printed after the
  runtime of a file, or, in a modular extraction, one file per type
  (`rocq_foreign_T.mbt`) so that all the files of the package share them.
  A custom type with parameters still has no universal representation: in
  the conversions of an inductive, which a modular extraction prints for
  every inductive (another file may use them), it converts by aborting;
  universal code that uses one directly is an error.
- **Closed terms** (moonbit_consts.mbt). ocamlopt compiles a constructor
  term without variables to static data; moonc generates the code of its
  allocations at each occurrence, run at each use. Each distinct closed
  term of a file (of a type without parameters, or universal) is
  therefore printed once, as a top-level constant `PREFIX___kN`; so are the
  conversions of such constants. (A conversion from `RocqObj` aborts on a
  value of another type, which an absurd branch may contain: it is computed
  at its first use, by a function, not when the program starts,
  `mb_share_conv`.) Fiat-Crypto: 1.38 million constructor
  applications become 0.2 million, and 2.6 GB of generated C 0.65 GB (with
  universal mode, below).
- **Constants printed as functions** (`thunk`: enumerations, coinductive
  constants, constants that may abort) are computed once, at the first
  use, in a cell `NAME__cell` (a polymorphic one is computed at each use).
  The cell does not mention the function: MoonBit rejects a `let` that
  depends on itself.
- **Options and pairs in universal code** (`mb_direct_custom`) are built
  and matched as `RocqObj::Opt` / `RocqObj::Tup2`, without a detour by the
  typed representation.
- **Layout of universal values.** Allocation and reference counting
  dominate the running time, so a constructor is one object:
  `Con2(tag, a, b)` (up to 8 arguments, then `ConN(tag, [..])`; `Tup2`,
  `Tup3`, `TupN`); closed ones are static data in native code. The first
  layout, `Con(tag, Array)`, was three objects. Functions of two or three
  parameters are `Fun2`, `Fun3`, applied by `rocq_app2`, `rocq_app3`
  (`mb_ulam`, `mb_uapp`), which also accept the other arities. Fiat-Crypto:
  p256_64 in 2.3 s instead of 5.0 (OCaml: 0.7), memory halved, and the
  native build in 80 s instead of 9 min. Tried without gain: one variant per
  small tag (5% on arithmetic only), `#unsafe_cycle_free`. Code
  written by hand builds and inspects values of any size by `rocq_con`,
  `rocq_tup` and `rocq_fields`.
- **Which mode?** Typed code is readable and is the default. A development
  with casts nearly everywhere (Fiat-Crypto) is universal anyway, and its
  few typed functions cost a conversion of their arguments at each call:
  `Set Extraction MoonBit Universal` halves the code.
- **Name spaces that MoonBit merges.** In a modular extraction a local
  variable `datatypes_negb` would capture the calls of `negb` of
  Datatypes: a variable that starts with the prefix of a file gets the
  suffix `__v` (`mb_local`). A type variable `A` would hide an extracted
  type `A`: it gets the suffix `__t` (`mb_fresh_tvar`). `b_c` of the file A
  and `c` of the file A_b would both be `a_b_c`: the second one printed gets
  the suffix `__m` (`mb_own_name`).
- **Tables.** What the backend knows of the constants and the inductives
  (`mb_ginfo`, `mb_inds`, ..) is kept between the files of one output
  directory only (`mb_start_output`): a file must not refer to an
  inductive that an earlier command printed elsewhere.
- **Syntax.** A `match` or an `if` that is the subject of a `match` or
  the condition of an `if` is parenthesized (MoonBit rejects it bare).
- **Local functions.** MoonBit does not generalize local definitions, and
  a local function that is polymorphic in Rocq may be used at several
  types (CompCert: `let x := fun A => list_eq_dec A in ..`); its type
  arguments may have been removed by the optimizations. Without types to
  tell, the typed printer inlines every `let` whose definition is a
  function (`MLletin(_, MLlam(..), _)`, by `ast_subst`): a function is a
  value, so the meaning is unchanged, at the cost of duplicated code
  (exponential in the worst case: nested local functions each using the
  previous one twice; CompCert's extraction is fine). So is a constructor
  applied to values, one of which abstracts a type. A local `cofix` without
  parameter is one value, kept in a local cell, as OCaml's `let rec`.
- **Limitations.** No type reconstruction: polymorphic recursion and
  polymorphic local fixpoints, which MoonBit cannot generalize, are not
  detected (the generated code then fails to type-check; universal mode
  is the fallback). Submodules are flattened (clashing names are renamed by the
  usual renaming: `t`, `t0`); module types and unapplied functors are
  discarded, so code using functors is not extracted. The universal facade is omitted for polymorphic types.
  `Extract Callback`/`Extract Foreign Constant` are OCaml-only upstream.
  A polymorphic constant that is not a function is computed at each use
  (OCaml: once). A fixpoint that returns functions
  (`fix f n := match n with .. | S n => fun b => f n b end`) runs in
  constant stack in OCaml, but MoonBit's js and wasm-gc backends do not
  make its calls tail calls: a long loop overflows the stack there. A
  polymorphic function that universal code calls is itself universal; a
  typed caller that uses it on a custom type without a universal
  representation (`FixedArray[$0]`) is then rejected, with an error.

### Boot and sysinit

`src/boot` ports boot/ (env, path, util, usage) and config/coq_config
(the values of a relocatable Unix installation of 9.4+alpha, with
`caml_version = "MoonBit"`, `native_compiler = NativeOn(ondemand=true)`
(see Native compiler) and no dynlink), plus the
parts of OCaml's Stdlib that boot and sysinit use (`Filename`, `exit`/
`at_exit`, `Sys.executable_name` = the first command-line argument).
`src/sysinit` ports sysinit/ (coqargs, coqinit, coqloadpath) and
lib/envars.ml, lib/rocq_package.ml (which depend on boot, ported above
src/vernac for the file system).

- **OS access.** File-system queries go through `@vernac.set_file_system`
  and `@boot.Util::set_file_reader`; `Sys.getenv` is `@env.get_env_var`.
  `expand_path_macros`'s `~user` raises `NotFound` (no password database).
- **Not available.** `init_ocaml` does nothing (no GC parameters, no
  signals); `-m` prints a heap size of 0; `-profile` records the file name
  only (no profiler); `Findlib.init` is a no-op and `Rocq_package.resolve`
  sees only the packages declared with `RocqPackage::declare_findlib_package`
  (no META files); the statically linked plugins are not findlib packages.
- **Exits.** `error_wrong_arg` and friends print to stderr and call
  `@boot.exit(1)`, which runs the `at_exit` functions then the exit hook
  (replaceable by tests).
- **Integers.** `int_of_string` follows OCaml's syntax, but the result must
  fit MoonBit's 32-bit `Int` (the type of Goptions' integer options).

### STM

`src/stm` ports stm.ml (split into async_opts, stm_vcs, stm_state,
stm_reach, stm), dag.ml, vcs.ml, proofBlockDelimiter.ml and stmargs.ml.

- **No workers.** asyncTaskQueue.ml, workerPool.ml, tQueue.ml, spawned.ml,
  partac.ml, the worker side of `ProofTask`/`QueryTask` and CoqworkmgrApi
  are not ported (no processes, threads or marshalling); partac.ml is
  ported with its tasks run in the main process. The task queue of
  `Slaves` is the one upstream creates with 0 workers: proofs are built
  lazily in the main process, whatever `-async-proofs-j` says, but as a
  worker would (`proof_as_worker`: under a name of its own,
  `proofworker:0:n`, and restoring the state of the main process, which
  upstream with 0 workers does not: "Missing opaque with identifier 0"
  when the proof uses `abstract`). A query that reads a pending proof
  computes it (`write_opaque`, as the bodies are read in the kernel's
  records). In a `VosDoc` the delegated tasks are enqueued instead, and
  dumped by `snapshot_vos` (forcing one aborts); `par:`
  (`Partac.enable_par`) runs the task of each goal on the state frozen
  when it starts, restored after each task, under the name of a worker of
  its own (`tactic:0:0`, …; upstream has two for all the goals), so that
  the universes of two goals have different names, and reports a failed goal as
  upstream (`RemoteException`, "(for goal N)"); `stop_worker` does nothing; the private
  `extra-env=` flag is parsed and ignored. Aux_file hints are not recorded
  by the STM.
- **Exceptions.** `Vcs_aux.Expired` is the suberror `VcsExpired`; its
  handlers look through `LocatedError` (`@lib.Loc::strip`), as OCaml's
  location lives in the exninfo. The state ids attached by `Stateid.add`
  are read with `@vernac.FutureIExn::capture(e).state_id`.
- **Nested documents.** `Stm::save_globals`/`restore_globals` (not
  upstream) save the VCS and the per-document globals (doc type, `ldir`,
  current state, hints, task queue), for the on-demand compilation of
  dependencies (below).

### Toplevel and driver

`src/toplevel` ports toplevel/ (vernac, load, coqrc, colors, coqcargs,
common_compile, ccompile, coqc, coqtop, coqloop, g_toplevel.mlg) and the
writing side of lib/aux_file.ml. Not ported: workerLoop.ml (no workers),
memtrace_init (no memtrace; `Memtrace_init.init` is not called). The
REPL reads the standard input with `read(2)` and writes prompts and errors
unbuffered (os_stubs.c: chdir, getcwd, isatty, strerror, read, write);
there are no signals (Ctrl-C does not interrupt), and Coqtop's
`at_exit flush_all` is registered by `start_coq`.

- **OS hooks.** `install_os_hooks()` (os_hooks.mbt) installs, on
  moonbitlang/x/fs (native target), the hooks of the lower layers whose
  defaults abort: the file system (`Sys.getcwd/file_exists/is_directory/
  readdir`, `Unix.stat`, with C stubs for `chdir`/`getcwd`), the source
  reader of `Load`, Util's file reader, the output files (Redirect,
  `.aux`, `.glob`, `Print Universes` to a file), the MD5 digest of
  Dumpglob, the terminal style test (`isatty`) and the library store.
  Output channels are buffered and flushed at exit.
- **Compiled libraries (.vo).** As upstream, `rocq compile X.v` writes
  `X.vo` (`-vos`: `X.vos`; `-vok` writes nothing, the build system touches
  the .vok file) in the format described in Vernac, "Compiled libraries",
  and `Require` loads the file Loadpath finds, without recompiling
  anything (a stale .vo is loaded as upstream). The library store of
  os_hooks.mbt writes and reads the files (moonbitlang/x/fs; a failed
  write removes the file). A library whose .vo file does not exist is not
  found, as upstream ("Unable to locate library L (while searching for a
  .vos file)." from Require, "Cannot find library L in loadpath" from
  Loadpath's other entry points): the dependencies of a file must be
  compiled first, in dependency order (scripts/corelib_init.sh does it
  for Corelib/Init; tests compile their dependencies before the files
  that require them). An earlier version of the port compiled a missing
  library in the same process instead; it was removed because the virtual
  .vo files it showed shadowed real ones, made lookups ambiguous, leaked
  into `Locate File`/`Extra Dependency`, and the nested compilation could
  not be isolated from the outer one as a separate process is.
- **System errors.** `Sys_error` messages are OCaml's: the file name, then
  `strerror(errno)` (os_hooks.mbt recovers the errno of the
  moonbitlang/x/fs errors), without masking errors other than ENOENT
  (e.g. "Not a directory"). Output files opened without truncation
  (`Redirect`'s second phase) are written from their start, as OCaml's
  `open_out_gen` without `Open_append`.
- **Driver.** `src/topbin` (executable `rocq`, native only; build with
  `moon build --target native --release src/topbin`, binary
  `_build/native/release/build/src/topbin/topbin.exe`) ports topbin/rocq.ml
  and the query handling of tools/rocqshim: `rocq compile|c ARGS` is
  `coqc` (Coqc's custom toplevel), `rocq repl|top ARGS` is `coqtop`;
  the queries `-v`, `-where`, `-config`, `-print-version` and `-h` are
  answered as by rocqshim (`Rocqshim.init` runs before `compile` and
  `repl`: with a query, they only answer it). `check` (rocqchk), `votour`,
  `dep` (rocqdep), `doc` (rocqdoc), `wc` (rocqwc), `tex` (rocqtex) and
  `makefile` (rocq_makefile) run the programs ported in src/checker and
  src/tools in this process, after the OS hooks are installed, instead of
  exec'ing them (see Checker and Tools); the programs that print their own
  name are given `argv0 ^ " " ^ subcommand`. The other subcommands
  (`native-precompile`, `preprocess-mlg`, `find`, `workmgr`,
  `timelog2html`, `repl-with-drop`, `print-mod-uid`) print "Error: the
  subcommand X is not available in the MoonBit port of Rocq." and exit
  with 1. It links ltac, ltac2 (with ltac2_ltac1), tauto, syntax, cc,
  firstorder, derive, extraction, funind, btauto, rtauto, ring, nsatz,
  micromega (with micromega_core), zify, ssrmatching, ssreflect and
  ssreflect_rewrite. Example:
  `cd theories/Corelib && rocq compile -boot -noinit -R . Corelib
  Init/Logic.v`; `printf 'Check 1.\n' | rocq repl -boot -R . Corelib`.
  `rocq repl` loads the .vo (.vos) files of the libraries it requires
  (the prelude included), which must have been compiled.
- **Corelib/Init milestone.** `scripts/corelib_init.sh [ROCQ_SOURCES
  [WORKDIR]]` builds the driver, copies `theories/Corelib/Init` of the
  Rocq sources (default `.repos/rocq`) to a scratch directory (outputs are
  written next to the sources) and compiles every file in dependency
  order with `rocq compile -boot -noinit -R . Corelib Init/F.v`, as dune
  does for Corelib, printing OK or the first error lines of each file
  (`ROCQ_ERR_LINES`, default 6). All 17 files (Notations, Ltac, Logic,
  Datatypes, Equality, Specif, Decimal, Hexadecimal, Number, Nat, Byte,
  Peano, Wf, Tactics, Tauto, Sumbool, Prelude) compile; each invocation
  loads the .vo files of its dependencies written by the previous ones:
  about 4.5 s for the whole run with the release build (Byte.v about 3 s,
  Prelude.v 0.03 s).
- **All of Corelib.** `scripts/corelib_all.sh [ROCQ_SOURCES [WORKDIR]]`
  copies `theories/Corelib`, orders its 68 files by their `Require`s
  (every file outside Init also depends on Init/Prelude, as in dune) and
  compiles them with dune's flags (`-boot -R . Corelib -w +default -q -w
  -deprecated-native-compiler-option -native-compiler off`, plus
  `-noinit` in Init), printing OK/FAIL, the time and the first error
  lines of each file and a per-directory summary (`ROCQ_NATIVE_MODE`
  selects the build). All 68 files compile, without warnings (about 14 s).
- **Accept/reject tests.** `scripts/testsuite_regressions.sh` compiles the
  files of test-suite that the port once failed and that need only
  Corelib/Init (in CI). All of failure, success, bugs, modules, primitive,
  stm, ltac2, ssr and coqchk (2,405 files) give upstream's verdicts, for
  `rocq compile` and for `rocq check`.
- **Output tests.** `scripts/output_tests.sh WORKDIR [PATTERN...]` runs
  test-suite/output as test-suite/Makefile does: Corelib (corelib_all.sh)
  and Ltac2 (ltac2.sh) are installed in a `-coqlib` under WORKDIR, the
  prerequisites are compiled, and each `output/F.v` is compiled with
  `-q -R prerequisite TestSuite -test-mode -async-proofs off` and its
  `coq-prog-args`; the output, filtered as upstream, is compared with
  `F.out` (`.out.real` and `.diff` are left next to it). 363 of the 367
  tests match; the others need ocamlfind (`Extraction TestCompile`:
  EmptyExtraction, Extraction_callback_regressions, bug7348) or dynamic
  plugin loading (interleave_options_bad_order).
- **Stack.** OCaml 5's stack grows up to 1 GiB; the stack of the main
  thread of a native program is fixed when it starts (RLIMIT_STACK,
  usually 8 MiB). `rocq` raises the soft limit to 1 GiB (or the hard
  limit) and re-executes itself (`@toplevel.os_grow_stack`, os_stubs.c;
  the environment variable `ROCQ_STACK_REEXEC` marks the re-executed
  process), so deep recursions (e.g. test-suite/primitive/*/specs.v) do
  not overflow. On macOS the hard limit is 64 MiB, far below OCaml's
  1 GiB: recursions that are deep in OCaml as well (e.g. the conversion
  of two unary numbers, one level per `S`) overflow sooner. Long
  reductions do not depend on it: the reduction machines run in constant
  stack (see "Tail calls").

### Native compiler (native_compute)

Upstream's native compiler (`kernel/nativecode.ml` and friends) compiles
terms to OCaml, runs `ocamlfind ocamlopt` and loads the result with
Dynlink. The port keeps its structure and semantics but generates
WebAssembly (GC and tail calls) and runs it with a WebAssembly engine.

- **Packages.** `src/nativecomp` (all targets) ports
  `kernel/nativelambda.ml` (the `Genlambda` instance, `NValue` for
  structured constants), `kernel/nativecode.ml` (the `mllambda` IR, its
  optimisations, the compilation of constants, inductives and their
  dependencies, `mk_norm_code`/`mk_conv_code`), `kernel/nativevalues.ml`
  (the host side: `NQuery`, `kind_of_value`, `atom_of_accu`, ...),
  `kernel/nativeconv.ml` (`conv_val`/`conv_accu`/`conv_atom`/`conv_fix`,
  generic in the universe state as upstream) and `kernel/nativelib.ml`
  (`compile`, `execute_library`, `get_prefix`, the session symbol table).
  `nativewasm.mbt` replaces the printing of OCaml code (`pp_global`): it
  translates the `mllambda` globals to a WebAssembly text module, which is
  parsed, validated and encoded with `Milky2018/wasm_core`.
  `runtime.wat` is the runtime (`nativevalues.ml`'s OCaml code and the
  primitive operations of `kernel/uint63`, `float64`, `pstring`, `parray`),
  written in WebAssembly text; `scripts/gen_native_runtime.py` expands its
  macros and embeds it (`runtime_wat.mbt`; re-run it after editing
  runtime.wat). `src/pretyping/nativenorm.mbt` ports
  `pretyping/nativenorm.ml` (readback, the options `NativeCompute Timing`,
  `NativeCompute Profiling` and `NativeCompute Profile Filename`, the
  error "Native_compute reduction has been disabled.").
- **Engines.** `@nativecomp.NativeRunner` abstracts the engine
  (`instantiate(name, bytes)`, `call(instance, export, args)`):
  - native driver: Wasmoon (`Milky2018/wasmoon` and `wasmoon_jit` 0.23.0,
    with `Milky2018/wasm_core` 0.23.0 for the text format and validation;
    added with `moon add`; chosen because it is the WebAssembly engine
    written in MoonBit, supports Wasm GC and tail calls, and compiles to
    native code with a JIT). `src/nativewasmoon` wraps it (one store and
    linker per session, JIT at opt level 1, a 1 GiB fiber stack for the
    evaluation, export lookup). It runs in a separate worker process,
    `src/nativeworker` (executable `nativeworker.exe`), driven over two
    pipes by `src/nativepipe` (C stubs: `posix_spawn`, `read`, `write`;
    protocol in `nativecomp/nativeproto.mbt`): linked into `src/topbin`,
    Wasmoon adds about 85 MB of generated C, and the release build's
    single C file (already 1.7 GB) then exceeds clang's limit ("translation
    unit is too large for Clang to process"). The worker is found at
    `$ROCQ_NATIVE_WORKER`, else next to the driver (`rocq-native-worker`)
    or in the build tree (`../nativeworker/nativeworker.exe`); the scripts
    build it with the driver (`moon build --target native src/topbin
    src/nativeworker`); the driver's real path (`_NSGetExecutablePath`,
    `/proc/self/exe`) is tried before `argv[0]`. It is started by the first
    query; if it dies, the query fails with an error and the next one
    starts a new worker (the session's compiled code is forgotten,
    `reset_session`, which also resets the engine through
    `NativeRunner.reset`). The worker exits when its parent is no longer
    the driver (a watchdog thread compares `getppid()` with the pid passed
    in `ROCQ_NATIVE_PARENT`), so a killed driver leaves no computation
    running.
  - browser: the JavaScript engine's WebAssembly, through
    `playground/rocq-native.js` (synchronous `WebAssembly.Module`/`Instance`
    in the worker; the WebAssembly build imports the functions as
    `rocq_native`, the JavaScript build calls `globalThis.__rocq_native`;
    see `src/web/native_runner*.mbt`). A stack overflow (`RangeError`) or a
    trap is reported as an error of the sentence; the handles of an
    interrupted readback are released when the document goes back
    (`rocq_edit_at`). A query's module is dropped once initialised, and
    kept for the imports of later modules only if it defines linked
    constants or inductive types (`NativeRunner.done`). The runner probes Wasm GC and tail
    calls (`WebAssembly.validate`); without them the native compiler is
    disabled. The computation runs on the worker's stack (about 1 MB in
    browsers and Node.js): recursions of some 10^4–10^5 calls work (e.g.
    the unary `fact 8`), deeper ones are reported as "Stack overflow in
    native_compute". Rocq itself handles unary numbers of several thousand
    there (see "Deep terms").
  Without an engine (e.g. the tests of the libraries, or a driver whose
  worker is missing), the native compiler is disabled as if configured off
  (below).
- **Modules.** One canonical recursive type group (closures `$clK` by
  arity, partial applications, accumulators, blocks, boxed Uint63/Float64,
  strings, persistent arrays, products, universes, lazy values) is shared by
  all modules (identical rec groups are the same types across modules).
  The runtime is a module of its own (`rocq_rt`, instantiated by the first
  query); each query or set of dependencies compiled on demand is a module
  `Rocq_native<n>` that imports the runtime functions it calls, the result
  globals, and the globals (constants, inductives) of the earlier modules,
  as upstream's `.cmxs` files refer to each other through the link
  information. Its `init` computes its values (the query's results end in
  the runtime's `rt1`/`rt2`). Values are read back through handles into a
  table of the runtime (`rt_mark`/`rt_release` around a query).
- **Code generation.** Known functions with exact arity are called
  directly (`call`/`return_call`), other calls go through `$apply1..6`
  (fast path for exact arity) and `$apply_gen` (accumulators, partial and
  over-application); tail calls are `return_call`, so recursion in tail
  position runs in constant stack. Functions take at most 6 arguments plus
  the closure (more are passed in an array: a Wasmoon bug breaks tail calls
  to functions of 8 or more parameters,
  https://github.com/Milky2018/wasmoon/issues/700). Constructors are `i31` (constant)
  or `$block` (tag, fields), with upstream's tags (constant constructors
  from 0, blocks from 1, `mk_bool` as in OCaml).
  Structured constants (`NValue`) of more than 64 nodes, e.g. unary
  natural numbers, are built by flat code on a value stack of the runtime
  (`vs_push`/`vs_block`/`vs_pop`) instead of nested `struct.new`
  expressions, which the text parser and the JIT handle slowly.
- **Deviations.**
  - The link information (`lk_info` in the declarations) is a side table
    of src/nativecomp (`link_table`), keyed by the constant/inductive and
    the physical identity of its body, instead of mutable fields of the
    kernel's declarations (`register_native_file`, `update_locations`).
  - Checked primitives test all their arguments with one condition
    (`MLif(Is_int a && Is_int b, opt, naive)`) instead of nested ones.
  - The recursive positions of a fixpoint accumulator are a symbol
    (`SymbRecPos`, `Get_rec_pos`), as values cannot embed OCaml arrays.
  - No hash-consing of the generated globals across queries (upstream
    shares identical code through `Hashtbl` on `global`).
  - `-native-compiler yes` (compile each library ahead of time when its
    .vo is written, `rocq native-precompile`, `nativelibrary.ml`) is not
    implemented: `yes` behaves as `ondemand`, and the code compiled on
    demand is cached for the session only (by the link table: each
    constant and inductive is compiled once per session).
  - A failure of the native code (a trap, a stack overflow, a dead
    worker process) is a user error, also in the kernel's `NATIVEcast`
    check (upstream raises the errors of the OCaml compiler and of the
    loaded code there too).
  - Upstream bugs fixed (each marked "Deviation (upstream ...)" in the
    code; `diff.v` has regression tests): `native_conv_gen` compares from
    level `nb_rel env` instead of 0 (open terms of `native_infer_conv`
    were confused with the binders met during the comparison);
    `compile_deps` looks up a free `Rel n` under `lvl` binders at `n - lvl`,
    and follows the expanded `match` (let-ins of the contexts) and the
    instances of evars; the definitions of section and rel-context
    variables are compiled outside the universe abstraction of a
    polymorphic constant (with the global instance); the readback of a
    cofixpoint lifts the types of the bodies over the pushed cofixpoints
    and returns the type of the applied cofixpoint; a nested primitive
    returning an array element (`get`, `default`), which may be an
    accumulator, is bound to a checked variable. The identical definitions
    of a context variable compiled for several functions are emitted once
    (OCaml shadows them; Wasm rejects duplicates).
  - The code of a constant of an open section (non-empty `const_hyps`) is
    not reused by later queries: it depends on the bodies of the section
    variables in the environment of the query (`clearbody` in a proof
    makes a let-in an assumption). Upstream shares this weakness: the link
    information is a mutable field of the declaration, which `clearbody`
    does not change.
  - A primitive reached through an alias (e.g. `Module M := A`, where
    `M.add` is strengthened to an alias of the primitive `A.add`) is
    applied by Genlambda through the alias (`lambda_of_prim` gets the
    constant as written, as upstream); `compile_deps` also compiles the
    alias (upstream refers to it without compiling it).
  - An inconsistency met while generating a module is a `NativeError`
    (a user error), not an abort.
  - `Set Debug "native-compiler"` prints the text of each generated module
    (upstream keeps the generated OCaml files).
  - Timings use the wall clock (`NativeCompute Timing`); profiling is
    reported as unsupported (upstream supports `perf` on Linux only).
- **Configuration.** `Coq_config.native_compiler` is
  `NativeOn(ondemand=true)` (upstream's configure default is `NativeOff`,
  as it needs an OCaml toolchain at run time; here nothing external is
  needed). Without an engine, `Coqinit` disables the native compiler in the
  typing flags and `-native-compiler yes|ondemand` warns as upstream does
  when configured off; `-native-compiler no` disables it, and then
  `native_compute` warns ("native-compiler-disabled") and uses
  `vm_compute`, and the kernel and `native_infer_conv` warn and use the
  VM conversion, as upstream (`src/kernel/nativeconv.mbt`, which holds
  `w_native_disabled`, upstream's wrapper `native_conv` and the fallback;
  src/nativecomp installs the compiler in `Nativeconv.native_conv_hook`).
  Consequently `rocq makefile` does not print "native compilation is
  globally deactivated by the configure flag" for `-native-compiler
  yes|ondemand` in a project file.
- **Trust.** Wasmoon is young and unaudited, so it is kept out of the
  default kernel path: it is used only by explicit `native_compute`,
  `Eval native_compute`, `native_cast_no_check` and `<<:` casts, exactly
  where upstream uses its native compiler; the checker (`rocq check`) never
  uses it (as upstream's checker, it disables the native compiler, so
  `NATIVEcast` is checked by the VM). Every generated module is validated before it is run, and
  the engine runs in a separate process.
- **Tests.** `src/nativecomp` (runtime and empty module valid, protocol),
  `src/nativewasmoon` (instantiation and readback with Wasmoon);
  `scripts/native_compute.sh WORKDIR [diff] [suite] [bench]` runs the
  differential tests of `scripts/native_compute/diff.v` (native_compute
  against lazy and cbv: inductive types, mutual and nested fixpoints,
  accumulators, cofixpoints, primitive records, universe polymorphism,
  section variables, sorts and products, Uint63, Float64, arrays,
  strings, binary integers, native casts), the test-suite files using
  native_compute or `<<:`, and the timings of
  `scripts/native_compute/bench.v`; the playground has a native_compute
  example checked by `scripts/web_smoke.mjs`.

### Checker

`src/checker` ports checker/: checkFlags, checkInductive, checkLibrary,
mod_checking, safe_checking, check_stat and coqchk_main (rocqchk.ml and
coqchk.ml only call `Coqchk_main.main`), and votour.ml. `rocq check ARGS`
runs `@checker.rocqchk_main(args)` (exits as upstream: 0, or the error's
exit code after "Fatal Error: ..."); tests use `rocqchk_capture(args)`,
which resets the checker state and returns the output.

- **Validation.** Upstream unmarshals each segment with its own reader
  (analyze.ml) and checks its shape against the type descriptions of
  values.ml (validate.ml) before trusting it. Here segments are
  VoCodec-encoded and their decoders check every tag, index, length and
  string and build only well-typed values, so decoding IS the validation:
  values.ml, validate.ml and analyze.ml have no counterpart. A segment
  whose MD5 does not match is the "Corrupted file" user error; a segment
  that does not decode is `Failure "Validation failed: MSG"` (MSG is the
  decoder's message). The declarations are then re-checked by the kernel,
  as upstream.
- **Kernel interface.** The checker calls the port's kernel as upstream
  calls its own: `Indtypes.check_inductive` on the entry rebuilt from the
  declaration (with template parameters rebuilt as in the kernel's
  template substitution), `Typeops`, `Subtyping.check_subtypes`, `Modops`,
  `Safe_typing.import`-like environment building. `mind_reloc_tbl` (VM)
  does not exist in the port, so it is not compared; upstream's private
  `Partial_subst` of the rewrite-rule checker is a local write-once table.
  As upstream, the "opaques" segment of each library is read, decoded and
  registered in the opaque tables (`opaque_tables`), where the indirect
  accessor fetches the proofs (with their delayed substitutions); a proof
  cooked by discharge (eager in the port) has its body in the declaration. Their private
  universes are one context set (empty for upstream's
  `PrivateMonomorphic ()`): a monomorphic constant with non-empty ones is
  upstream's `assert false` (an abort). Declarations are compared with the
  kernel's equalities (`Constr.equal`, `Context.Rel.equal
  Sorts.relevance_equal Constr.equal`), not the derived `==`.
- **Command line.** All of upstream's options (`-Q`/`-R` with `Coq`
  mapped to `Corelib`, `-package`, `-coqlib`, `-boot`, `-admit`,
  `-norec`, `-o`, `-axiom-free`, `-silent`, `-impredicative-set`,
  `-indices-matter`, `-bytecode-compiler`, `-d`, `-debug`, `-where`, `-v`,
  `-h`); the usage text is upstream's. Deviations: `-profile` only records
  the file (no NewProfile), `-m` prints a heap size of 0,
  `-bytecode-compiler yes|no` sets the flag (`VMcast`s are checked with
  the VM when it is set, as upstream); the warning
  `bytecode-compiler-disabled` is not declared again (src/sysinit already
  declares it and `Coq_config.bytecode_compiler` is true).
  OCaml-only
  exceptions (`Out_of_memory`, `Stack_overflow`, ...) are not catchable
  here. Exit codes and fallback printing are those of upstream's rocqchk,
  which links only boot and kernel (vernac's error handlers are in the
  same program here): exit code 1 for user errors and warnings as errors
  only, 129 for the kernel's errors and anything else, which the last
  case of `explain_exn` prints as an anomaly ("Uncaught exception E.",
  E being the MoonBit error's `to_string`).
- **Summary.** check_stat's "CONTEXT SUMMARY" as upstream; the axioms are
  listed in `KerName.Set.elements` order, which follows the port's
  KerName order (see Orders).
- **votour.** Upstream walks the raw Marshal representation of a segment
  (blocks, tags, words). The port's segments are not self-describing, so
  `rocq votour FILE` tours the port's own format with upstream's screens
  and commands (`<n>`, `u`, `s`, `x`, `h`; `l` redisplays the node): the
  segments (name, position, size in bytes, MD5), then for a segment its
  string table, side tables and body; the bodies of "summary", "library"
  and "opaques" are decoded and shown as named fields (library name and
  dependencies, the compiled module with its constants, inductive blocks,
  modules, rewrite rules, universes, retroknowledge, library objects as
  opaque nodes, opaque proofs); terms are leaves printed with
  `Constr.debug_print`. Sizes are the bytes of each node's VoCodec
  encoding (upstream: words). As upstream, the header and segment
  summaries are read directly, in file order (by name, as
  `ObjFile.close_out` writes them), without checking the magic and version
  numbers (the file's version is printed), and a segment is toured
  without checking its digest. The arguments are handled as `Arg.parse`
  does, left to right (`-help`/`--help`; another `-...` is an unknown
  option: usage on the standard error, exit code 2); the program name in
  that message is `votour`.
- **Tests.** src/toplevel/checker_wbtest.mbt compiles libraries in
  process and checks them: sound libraries (inductives, fixpoints, opaque
  proofs, modules, functors, module types, universe polymorphism, records,
  coinductives, axioms) are accepted with the -o summary and the
  -axiom-free failure; tampered library segments (with a re-computed MD5)
  are rejected by the kernel (a constant whose body's type changed:
  "Type error: ActualType"; a constructor argument in a larger universe);
  a changed segment without a new MD5 is "Corrupted file"; a dependency
  recompiled after its client is an inconsistent assumption; a truncated
  segment fails validation; a non-.vo file has a bad magic number; library
  names, logical prefixes and `-Q`/`-R` logical paths must be
  identifiers (`Id.of_string`'s user errors). src/checker/checker_wbtest.mbt
  unit-tests the term and context equalities (floats: 0 and -0 differ, NaN
  is NaN; binder names inside terms are ignored), the private universes
  of monomorphic opaque proofs, the rewrite-rule holes' errors, the exit
  codes, and votour's `int_of_string`, `String.escaped` and segment
  summaries.
  `scripts/corelib_check.sh [ROCQ_SOURCES [WORKDIR]]` compiles
  Corelib/Init (scripts/corelib_init.sh) and runs `rocq check -silent
  -boot -Q WORKDIR Corelib -o` on every .vo file found: the 17 Init
  libraries check; all 68 libraries of theories/Corelib (compiled with the
  port) check in about 0.4 s, with the expected axioms (primitive
  integers, floats, arrays, strings).

### Tools

The command-line tools of tools/ are ported in src/tools (native only),
and the `rocq` driver runs them in process (see Toplevel and driver).
`src/tools/sysio` holds the OCaml I/O they need beyond the OS hooks of
src/toplevel: standard output and error, `Sys.getcwd`/`chdir`,
`Unix.isatty`, `Sys.command` (via `system(3)`), temporary files
(`mkstemps`), reading the standard input (whole, or by line), reading a
file as `open_in` then `input` do (`read_file`: the bytes, or OCaml's
`Sys_error` message, "f: strerror(errno)" when `open(2)` fails, e.g. no
such file, not a directory, permission denied, and "strerror(errno)" when
reading fails, e.g. "Is a directory") and `Sys.readdir` (`read_dir`, also
used by src/toplevel: `read_dir` of moonbitlang/x/fs 0.5.10 counts the
entries, then reads them again, and writes out of its array when another
process has added a file in between, as `make -j` does), with C stubs
(sysio_stubs.c).

#### rocq dep

Faithful port of tools/coqdep/lib (args, common, dep_info, error,
file_util, fl, lexer, loadpath, makefile, rocqdep_main, coqdep) plus a
private copy of lib/coqProject_file.ml. Entry point:
`@coqdep.coqdep_main(args)` (`main` is reserved), to be called after
`@toplevel.install_os_hooks()`; tests use `rocqdep_run`, which returns the
exit code and resets per-process state.
- lexer.mll is hand-written with ocamllex semantics (longest match,
  earliest rule, `Failure "lexing: empty token"`, fast_skip_to_dot
  rescanning).
- OCaml's channel buffering (std_formatter flushed per file, buffered
  `eprintf`, Feedback on err_formatter) is emulated in io.mbt, so outputs
  under `2>&1` are byte-identical to upstream's expected files.
- Findlib is a minimal reimplementation (findlib.mbt): search path = `-I`
  dirs @ OCAMLPATH @ runtimelib/..; META / META.p files with predicates,
  `directory`, `requires`. No findlib.conf, no `^`/`+` prefixes.
  `-package` (`Rocq_package.resolve`) goes through it: the packages and
  their `requires`, those with a `rocqpath` field mapped as
  `-Q DIR/rocq.d ROCQPATH`. Packages
  linked into the binary (rocq-runtime.* libraries, zarith, unix, str,
  threads, findlib, Mltop-registered plugins such as
  rocq-runtime.plugins.ltac) produce no dependencies; without a
  rocq-runtime META the worker is the running executable.
- Warnings already created by linked packages (unknown-option,
  cannot-open-dir, boot-ignored-coqlib) are shared, not re-created.
- Tests: upstream misc/coqdep-*, deps-order*, DistinctRoot, external-deps,
  7393 and coq-makefile findlib-local / coqdep-attribute /
  expand-directories2 pass byte-for-byte, plus inline tests for the lexer,
  -sort, -vos, -dyndep, META plugins, warnings and errors.

#### rocq doc

`src/tools/coqdoc` ports all of tools/coqdoc: alpha, cmdArgs, common,
fileUtil, glob_file, index, latexCompiler, output (split into output /
output_latex / output_html / output_others), tokens, cpretty.mll
(cpretty + cpretty_rules) and rocqdoc_main. The entry point is
`@coqdoc.rocqdoc_main(prog~, args)` (`main` is reserved in MoonBit).
- Strings are byte strings (one char per byte), so lexing, escaping and
  the MD5 anchors of `sanitize_name` behave as upstream on UTF-8 input.
- cpretty.mll is a hand-written state machine over a small ocamllex engine
  (ocaml_lexing.mbt: longest match, earliest rule, `eof`,
  "lexing: empty token"); mutually tail-calling entries are states of one
  loop. Str regexps are hand-written matchers with Str's semantics,
  quirks included.
- OCaml's `Hashtbl` iteration order (seeded `caml_hash`, bucket order,
  resizing) is emulated (ocaml_hashtbl.mbt) because it shows in the index;
  OCaml's `Arg` (messages, `Arg.current`, `align`, `-help`) is in
  ocaml_arg.mbt.
- coqdoc.css/coqdoc.sty are embedded (checked identical to upstream by a
  test). Without `--coqlib` the embedded copy is written (upstream exits if
  `Boot.Env` finds no installed Rocq); with `--coqlib` the installed file is
  copied when present.
- Output channels are buffered and flushed at exit, as OCaml's.
- Tests: test-suite/coqdoc 42/42 byte-identical (14 files x
  html/latex/alectryon, using .glob files from our compiler),
  test-suite/misc/coqdoc-options 15933 identical, plus index/toc, raw,
  LaTeX, command-line and option smoke tests.

#### rocq wc

`src/tools/rocqwc` ports tools/rocqwc.mll (coqwc.ml, the `main`, is the
driver's call of `@rocqwc.rocqwc_main(args)`; MoonBit reserves `main`).
- **Lexer.** The ocamllex entries are written by hand: at each position
  every rule's match length is computed and the longest wins (earliest rule
  on ties), on the bytes of the input. Entries that end in a tail call are
  states of a loop; `comment` and `skip_comment` recurse on nesting. The
  quirks are kept: `dot` and `proof_end` consume newlines without counting
  them, a character literal may contain a newline, keywords match inside
  identifiers.
- **I/O.** Files are read whole with `@sysio.read_file`, stdin with
  `@sysio.read_stdin_all`, output through @sysio (hooks replaceable by
  tests). Sys_error messages are OCaml's (`open_in`'s "f: No such file or
  directory", "f: Not a directory", "f: Permission denied", ...; a
  readable directory gives "Is a directory"). Usage exits through
  `@boot.exit(1)`.
- **Tests.** The test-suite/coqwc cases (inline copies) give the expected
  output byte for byte, plus option, error and lexer edge cases.

#### rocq makefile

`src/tools/rocqmakefile` ports tools/rocqmakefile.ml and
lib/coqProject_file.ml (private to the package, only the API rocq makefile
uses; src/tools/coqdep has its own copy). Entry:
`@rocqmakefile.rocqmakefile_main(prog=[argv0, "makefile"], args)`.
- **Template.** Upstream reads `rocq-runtime/tools/CoqMakefile.in` from the
  installation (`Boot.Env.tool env ""`). The port uses that file when it
  exists, otherwise the copy embedded in the executable
  (coq_makefile_in.mbt, generated by `scripts/rocqmakefile_template.sh`,
  checked identical to .repos/rocq/tools/CoqMakefile.in by a test). The
  `@...@` substitutions are literal replace-alls, in upstream's order.
- **Environment.** `Boot.Env.init_with ~coqlib` needs a coqlib with
  theories/Init/Prelude.vo and plugins/ (`-coqlib`, ROCQLIB, or the
  relocated default), as upstream; `print_config` writes COQMF_* through
  an @vernac.OutChannel on a buffer. `CUnix.canonical_path_name` and
  `Path.exists` use the file system installed by
  `@toplevel.install_os_hooks()`.
- **Other.** Str regexps (META fields, windrive) are hand-written; no
  Feedback feeder (nothing emits feedback); output files are buffers
  written on `close_out`; directory expansion sorts with
  `@clib.CString::compare`; `assert false` aborts.
- **Files.** Read with `@sysio.read_file`, so `open_in`'s errors are
  OCaml's (no such file, not a directory, permission denied) and reading
  a directory is `Sys_error "Is a directory"`. The files that are copied
  (META.*.in, an installed CoqMakefile.in) keep any byte: they are decoded
  losslessly (valid UTF-8 as characters, any other byte b as the lone
  surrogate U+DC00 + b) and encoded back on output (files and standard
  output). The project file is decoded as UTF-8 (coqProject_file.mbt).
- **Tests.** Generated Makefile and Makefile.conf for the test-suite
  `arg` project; the expand-directories / expand-directories2 expectations;
  -destination-of, META generation (legacy and --rocq-package),
  emptyprefix, parsing errors, bytes of copied files, `open_in` errors.
  Running the generated Makefile with make is not tested.

#### rocq tex

`src/tools/rocqtex` ports tools/rocqtex.ml. Entry:
`@rocqtex.rocqtex_main(prog=argv0 + " tex", args)`.
- **Image.** Upstream's default image is `coqtop`, found by rewriting
  `Sys.executable_name`, with a warning. Here the default runs this
  executable's REPL in a subprocess: `'<argv0>' repl`, with no warning.
  `-image CMD` overrides it as upstream. The image runs through
  `@sysio.command` (`/bin/sh`: `IMAGE < input.v > output 2>&1`, temp files
  from `@sysio.temp_file`); the command flushes stdout first, so "Error: "
  (bad image) comes before the image's output.
- **Arg / exceptions.** `Arg.parse_argv` is ported (unknown, missing,
  wrong-argument and -help messages are OCaml's). Exceptions that escape
  upstream's main (Arg.Bad/Help, Sys_error, End_of_file, Assert_failure)
  are reported as the OCaml runtime does ("Fatal error: exception ...",
  exit 2).
- **I/O.** Files are read with `@sysio.read_file` (`open_in`'s errors are
  OCaml's; a directory is `Sys_error "Is a directory"`); lines are handled
  as bytes; Str regexps (`begin_coq`, `end_coq`,
  `any_prompt`, TeX delimiters) are hand-written; output files are written
  on close or when an exception escapes (OCaml flushes channels at exit).
- **Tests.** Arg messages, matchers, extract/insert against recorded REPL
  output, and an end-to-end run through `topbin.exe repl -boot -R
  <corelib> Corelib` (skipped when the driver or the compiled Corelib is
  absent).

### Web playground

Not a port of an upstream file: a static site running the port in the
browser (the role of jsCoq/vscoqtop for upstream), deployed to GitHub Pages
by `.github/workflows/pages.yml`.

- **Entry.** `src/web` is a `foreign_library` package for the `js` and
  `wasm-gc` targets (`use-js-builtin-string`). It does not link
  src/toplevel (moonbitlang/x/fs and C stubs): it does what `rocq repl`
  does before its loop (`Coqtop.init_toplevel`, `Coqtop.init_document`)
  directly on src/stm and src/sysinit, links the same plugins as src/topbin,
  and installs the OS hooks of the lower layers (`@vernac.set_file_system`,
  the library store, the output files, ...) on an in-memory file system
  (`memfs.mbt`, the counterpart of `os_hooks.mbt`; there is no MD5 in the
  browser, so the Dumpglob digest is a placeholder, unused without
  compilation). No existing package is changed. The exported functions
  (`api.mbt`) take and return strings (JSON replies): `rocq_add_file`
  (the .vo files, before `rocq_init`), `rocq_init` (the `rocq repl`
  options, e.g. `-boot -R /corelib Corelib`; the prelude is required as
  usual), `rocq_add` (parse the first sentence of a text with
  `Stm.parse_sentence` on a state and `Stm.add` it), `rocq_exec`
  (`Stm.observe`; after an error the document goes back to the state
  before the sentence with `Stm.edit_at`, as `Vernac.process_expr` does),
  `rocq_edit_at`, `rocq_set_margin`, `rocq_version`. Replies carry the
  feedback messages of the call (level, text rendered with the margin,
  location), the goals printed by `pr_open_subgoals` and the files written
  (e.g. `Extraction "f.ml"`). Locations are converted from the byte offsets
  of the lexer to UTF-16 offsets (JavaScript strings).
- **Page.** `playground/` (plain HTML/CSS/JS): `rocq-backend.js` (loading
  either build), `rocq-doc.js` (the document model: executed sentences,
  next/back/backTo), `worker.js` (a module Web Worker), `app.js` (editor,
  goals and messages), `examples.js`. The editor is described below.
  `scripts/build_web.sh` builds the
  native driver, compiles Corelib's Init, derive and extraction
  (`scripts/corelib_plugins.sh`), then ssrmatching and ssr with their
  Program/Relations/Classes dependencies (`scripts/corelib_ssr.sh`), builds `src/web` for both targets in
  release mode and assembles `site/` (gitignored), with the .vo files in one
  `corelib.pack`. Serve it with `python3 -m http.server -d site 8000`.
  `node scripts/web_smoke.mjs site` (Node.js 22+) runs every example with
  both builds through the same modules as the worker and checks their
  output.
- **Editor.** `codemirror.js` and `codemirror.css` are built files from
  https://github.com/bobzhang/codemirror.mbt (a MoonBit port of
  CodeMirror 5, MIT license; the revision is at the top of each file): its
  package `editor/embed`, which has the editor core and the Rocq mode. To
  update them, run `moon build --target js --release editor/embed` there,
  minify `_build/js/release/build/bobzhang/codemirror/embed/embed.js` with
  `esbuild --minify --charset=utf8`, copy `editor/css/codemirror.css`, and
  keep the license at the top of both. `app.js` marks each executed
  sentence, the pending part and the error in the editor; the colours are
  in `style.css`.
- **Targets.** The page uses the WebAssembly GC build when the browser has
  WebAssembly GC and the JS string builtins (probed with a tiny module), and
  the JavaScript build otherwise (`?backend=js|wasm` forces one). Measured
  with Node.js 22 on an Apple M-series laptop (release builds, December
  2026): wasm-gc 11.6 MB after Binaryen's `wasm-opt -O2` (3.8 MB
  gzipped; `WASM_OPT=none` skips it), instantiation 0.15 s, prelude
  0.09 s, the six examples (about 180 sentences) 0.2 s; js 67 MB (4.8 MB
  gzipped; minified by `esbuild` when it is on the PATH), module load
  0.7 s, prelude 0.17 s, examples 0.4 s. WebAssembly is about twice as
  fast and uses about half as much stack.
- **Limitations.** The browser's stack (about 1 MB; 0.5–0.7 MB in a Web
  Worker) is much smaller than a native one. Deep applications are
  traversed by loops (see "Deep terms"): with a 0.7 MB stack, `Check`,
  `Compute`, `cbv`, `lazy`, `simpl`, `cbn`, `vm_compute`,
  `native_compute`, `reflexivity`, `subst`, `destruct`, `induction`,
  `inversion`, `injection`, `change`, `congruence` and `firstorder` work on
  the unary 5000 (the release build, December 2026); other deep nestings
  (of `match`es, binders, balanced trees) still overflow it, e.g.
  `discriminate` on `1000 <> 999`. The JavaScript `RangeError` is reported as an error of the
  sentence and the document goes back to the previous state with
  `rocq_edit_at`, which has been enough to keep the session usable in the
  tests. A computation cannot be interrupted except by terminating the
  worker (the page's Stop button restarts Rocq).

