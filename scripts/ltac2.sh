#!/bin/sh
# Ltac2 milestone: compile the Ltac2 standard library (theories/Ltac2/*.v
# and theories/Ltac2/Compat/*.v) with the MoonBit driver (`rocq compile`),
# after Corelib/Init, and report which files succeed and the first error
# lines of the others.
#
# Usage: scripts/ltac2.sh [ROCQ_SOURCES [WORKDIR]]
#   ROCQ_SOURCES  the Rocq source tree (default: .repos/rocq)
#   WORKDIR       scratch directory (default: a fresh temporary directory);
#                 Corelib/Init is compiled into WORKDIR/Corelib/Init (with
#                 scripts/corelib_init.sh, unless CORELIB_DIR is set) and
#                 theories/Ltac2 is copied to
#                 WORKDIR/Ltac2, where its outputs are written.
# The driver is built with `moon build --target native --release src/topbin`
# (and the worker process of native_compute, src/nativeworker).
# ROCQ_NATIVE_MODE=debug uses a debug build of the driver instead. With
# CORELIB_DIR set to a directory holding a compiled Corelib/Init (e.g. the
# work directory of scripts/corelib_plugins.sh), Init is not recompiled and
# that Corelib is used.
#
# The flags are those of theories/Ltac2 (its _CoqProject: `-Q . Ltac2
# -arg -noinit`; its dune file: theories Corelib, plugins ltac2 and
# ltac2_ltac1): -boot -noinit -R <Corelib> Corelib -R <Ltac2> Ltac2.
# Each invocation is a separate process and the files are compiled in
# dependency order (as dune does), so the dependencies of a file are loaded
# from the .vo files written before (a missing .vo is an error).
set -u
ROOT=$(cd "$(dirname "$0")/.." && pwd)
SRC=${1:-$ROOT/.repos/rocq}
WORK=${2:-$(mktemp -d)}
export PATH="$HOME/.moon/bin:$PATH"
MODE=${ROCQ_NATIVE_MODE:-release}
if [ "$MODE" = release ]; then MFLAG=--release; else MFLAG=; fi
mkdir -p "$WORK"
if [ -n "${CORELIB_DIR:-}" ]; then
  CORELIB=$(cd "$CORELIB_DIR" && pwd)
  (cd "$ROOT" && moon build --target native $MFLAG src/topbin src/nativeworker >/dev/null 2>&1) || {
    echo "build failed"; exit 2; }
  echo "OK    Corelib/Init (using $CORELIB)"
else
  CORELIB=$WORK/Corelib
  mkdir -p "$CORELIB"
  # builds the driver and compiles Init in dependency order into
  # $WORK/Corelib/Init
  sh "$ROOT/scripts/corelib_init.sh" "$SRC" "$CORELIB" >"$WORK/init.log" 2>&1 || {
    echo "Corelib/Init failed:"; cat "$WORK/init.log"; exit 2; }
  echo "OK    Corelib/Init (scripts/corelib_init.sh)"
fi
ROCQ=$ROOT/_build/native/$MODE/build/src/topbin/topbin.exe
rm -rf "${WORK:?}/Ltac2"
cp -R "$SRC/theories/Ltac2" "$WORK/Ltac2"
cd "$WORK/Ltac2" || exit 2
# dependency order (Require commands of the files)
FILES="Init Bool Message Control Int Array Char Compat/Coq819 Compat/Coq818
Constant Ind Constr Constructor Std Env Evar FSet FMap Float List Fresh Ident
Ref Lazy Ltac1 Ltac1CompatNotations Meta Module Option Pattern Notations
Printf Proj RedFlags Scheme String TransparentState Uint63 Unification Ltac2
Pstring Reference Rewrite"
ok=0; ko=0
start=$(date +%s)
for f in $FILES; do
  out=$("$ROCQ" compile -boot -noinit -w -deprecated-native-compiler-option \
    -R "$CORELIB" Corelib -R . Ltac2 "$f.v" 2>&1)
  code=$?
  if [ $code -eq 0 ]; then
    ok=$((ok+1)); echo "OK    Ltac2/$f.v"
  else
    ko=$((ko+1)); echo "FAIL  Ltac2/$f.v (exit $code)"
    echo "$out" | grep -v '^ *$' | head -${ROCQ_ERR_LINES:-6} | sed 's/^/      /'
  fi
done
echo "$ok succeeded, $ko failed in $(( $(date +%s) - start )) s (work directory: $WORK)"
[ $ko -eq 0 ]
