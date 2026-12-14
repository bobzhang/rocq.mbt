# rocq.mbt

A port of the [Rocq Prover](https://rocq-prover.org) (formerly Coq) from OCaml
to [MoonBit](https://www.moonbitlang.com).

The port follows the layout of the upstream sources (`clib`, `kernel`,
`library`, `engine`, `pretyping`, ...) and proceeds bottom-up, starting with
the trusted kernel. CoqIDE is out of scope.

## Status

Work in progress. See `PORTING.md` for the module-by-module status.

## Web playground

`scripts/build_web.sh` builds a static site (`site/`) that runs the port in
the browser (WebAssembly GC, with a JavaScript fallback); see PORTING.md,
"Web playground".

## License

LGPL-2.1, like upstream Rocq.
