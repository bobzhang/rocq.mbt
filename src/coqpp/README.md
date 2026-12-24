# coqpp: the `.mlg` preprocessor

Port of `coqpp/` (Rocq's grammar/extension preprocessor). Rocq's grammar
rules and command/tactic extensions are written in `.mlg` files using the
`GRAMMAR EXTEND`, `VERNAC COMMAND EXTEND`, `TACTIC EXTEND`,
`ARGUMENT EXTEND`, `VERNAC ARGUMENT EXTEND`, `DOC_GRAMMAR`,
`DECLARE PLUGIN` and `IGNORE KEYWORDS` constructs. The MoonBit port keeps
that exact syntax, except that every `{ ... }` code block contains MoonBit
instead of OCaml. A `foo.mlg` file lives next to the `foo.mbt` file
generated from it.

```
moon run src/coqpp -- [-o out.mbt] [--api Module=prefix]... [--qualid Module=prefix]... [--init NAME] foo.mlg
```

writes `foo.mbt` (or `out.mbt`). Errors are reported as upstream does
(`File "f", line l, characters b-e:` / `Error: msg`, exit code 1; exit
code 2 for what is an uncaught exception in OCaml).

## Packages

| Path               | Contents |
|--------------------|----------|
| `src/coqpp`        | the executable (`main.mbt`, port of `coqpp_main.ml`'s `main`) |
| `src/coqpp/lib`    | `ast.mbt` (`coqpp_ast.mli`), `lexer.mbt` (`coqpp_lex.mll`), `parser.mbt` (`coqpp_parse.mly`, `coqpp_parser.ml`), `gen.mbt` (`coqpp_main.ml`) |
| `src/coqpp/e2e`    | end-to-end test: `arith.mlg` → `arith.mbt`, run with gramlib through a reference implementation of the targeted `Procq` API (`procq.mbt`, `tok.mbt`) |
| `src/coqpp/uptodate` | checks that every committed generated `.mbt` file is the output of coqpp on its `.mlg` file |

The lexer and the parser are hand-written (moon no longer runs moonlex /
moonyacc automatically, and code-block extraction is context-sensitive
anyway). The parser is a recursive-descent transcription of the ocamlyacc
grammar, rule by rule, producing the same AST.

Code blocks are delimited by balanced braces, skipping the MoonBit lexical
constructs that can contain unbalanced braces: string literals (with
`\{ ... }` interpolation, scanned recursively), character literals, `//`
comments and `#|` / `$|` multi-line strings. OCaml comments `(* ... *)`
are only comments outside code blocks.

## The emitted API

See the header of `lib/gen.mbt` for the full convention. In short:

* OCaml module `M` → prefix configurable with `--api M=prefix`; defaults are
  namespace types of the package porting `M`'s directory
  (`Procq` → `@parsing.Procq::`, `Vernacextend` → `@vernac.Vernacextend::`,
  `Tacentries` → `@ltac.Tacentries::`, `Genarg` → `@pretyping.Genarg::`, ...;
  gramlib enums are used directly: `@gramlib.Position::First`).
* `M.Sub.f` → `M::sub_f`; constructors → snake-case smart constructors
  (`Tok.PKEYWORD` → `Tok::pkeyword`, `Vernacextend.TyTerminal` →
  `Vernacextend::ty_terminal`); module-level values → zero-argument
  functions; `~l:v` → `l=v`, `?l:v` → `l?=v`.
* OCaml closures → curried MoonBit lambdas
  (`fun y _ x loc -> e` → `(y) => (_) => (x) => (loc) => { e }`). Currying
  lets the typed rule builders (`Procq::rule_next : (Rule[S, A, R],
  Symbol[S, B]) -> Rule[S, (B) -> A raise, R]`) give every binder of an
  action its type, without GADTs; see `e2e/procq.mbt` for how this erases
  to gramlib's `Obj`-based productions.
* `.mlg` qualified identifiers (`Prim.ident`) → `prim_ident`, or
  `prefix` + `ident` with `--qualid Prim=prefix`.
* MoonBit runs the `fn init` blocks of a package's files in an unspecified
  order (OCaml runs module initializers in link order). With `--init NAME`
  the extension blocks become functions `NAME_0`, `NAME_1`, ... run in file
  order by `fn NAME() -> Unit`, which the package calls explicitly (in
  link order) from a single `fn init`; `src/parsing` uses it so that
  g_constr.mlg extends `Prim.name` after g_prim.mlg created its levels.

| `.mlg` construct          | generated MoonBit |
|---------------------------|-------------------|
| `{ code }` at top level   | the code, after a `//# line "file"` comment |
| `GRAMMAR EXTEND`          | `fn init { let local = Procq::entry_make(..); Procq::grammar_extend(e, Procq::fresh(pos, levels) / Procq::reuse(lvl, prods), ignore_kw=..) }` (`Egramml::grammar_extend(.., plugin_uid=(..))` in plugins) |
| `VERNAC EXTEND`           | `fn init { Vernacextend::static_vernac_extend(plugin=.., command=.., classifier=.., ignore_kw=.., entry?=.., [Vernacextend::ty_ml(depr, sig, body, classifier), ..]) }` |
| `TACTIC EXTEND`           | `fn init { Tacentries::tactic_extend(plugin, name, level=.., [Tacentries::ty_ml(clause, (x) => .. (ist) => body), ..]) }` |
| `VERNAC ARGUMENT EXTEND a`| `let coqpp_arg_a : (Wit_a, Entry_a) = Vernacextend::vernac_argument_extend(..)`, `pub let wit_a`, `pub let a` |
| `ARGUMENT EXTEND a`       | `let coqpp_arg_a : (Wit_a, Entry_a) = Tacentries::argument_extend(..)`, `pub let wit_a`, `pub let a` |
| `DECLARE PLUGIN`, `IGNORE KEYWORDS` | no code (generator state) |

Top-level MoonBit values need type annotations, which coqpp cannot infer:
a file declaring `ARGUMENT EXTEND a` (or `VERNAC ARGUMENT EXTEND a`) must
define the type aliases `Wit_a` and `Entry_a` in one of its code blocks
(`type Wit_a = ...`).
If `a` is a reserved word of MoonBit (`ARGUMENT EXTEND test` in
extratactics.mlg), the entry is `pub let a_` (the witness keeps its name
`wit_a`).

## Differences with upstream

* Generated code is MoonBit; there are no `# line "file"` directives in
  MoonBit, so locations only appear as comments for top-level code blocks.
* The CLI accepts `-o`, `--api`, `--qualid` and `--init`.
* Lexer messages say "MoonBit code"/"MoonBit string" instead of
  "OCaml code"/"OCaml string".
* String literals of the `.mlg` layer are re-escaped when printed (upstream
  prints them raw, which breaks on embedded double quotes).
