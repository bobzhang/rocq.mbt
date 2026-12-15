#!/bin/sh
# Corelib/Init milestone: compile each file of Rocq's theories/Corelib/Init
# with the MoonBit driver (`rocq compile`), as dune does for Corelib
# (-boot -noinit -R <Corelib> Corelib), and report which files succeed and
# the first error of the others.
#
# Usage: scripts/corelib_init.sh [ROCQ_SOURCES [WORKDIR]]
#   ROCQ_SOURCES  the Rocq source tree (default: .repos/rocq)
#   WORKDIR       scratch directory where Corelib/Init is copied (default:
#                 a fresh temporary directory); the .vo, .glob and .aux
#                 files are written there.
# The driver is built with `moon build --target native --release src/topbin`
# (and the worker process of native_compute, src/nativeworker).
# ROCQ_NATIVE_MODE=debug uses a debug build of the driver instead (cheaper
# to compile: the generated C file is ~1.5 GB, see .github/workflows/pages.yml).
#
# Each invocation is a separate process; the files are compiled in
# dependency order (as dune does), so the dependencies of a file are loaded
# from the .vo files written by the previous invocations (as upstream, a
# library whose .vo file is missing is not found).
set -u
ROOT=$(cd "$(dirname "$0")/.." && pwd)
SRC=${1:-$ROOT/.repos/rocq}
WORK=${2:-$(mktemp -d)}
export PATH="$HOME/.moon/bin:$PATH"
MODE=${ROCQ_NATIVE_MODE:-release}
if [ "$MODE" = release ]; then MFLAG=--release; else MFLAG=; fi
(cd "$ROOT" && moon build --target native $MFLAG src/topbin src/nativeworker >/dev/null 2>&1) || {
  echo "build failed"; exit 2; }
ROCQ=$ROOT/_build/native/$MODE/build/src/topbin/topbin.exe
rm -rf "$WORK/Init"
mkdir -p "$WORK"
cp -R "$SRC/theories/Corelib/Init" "$WORK/Init"
cd "$WORK" || exit 2
FILES="Notations Ltac Logic Datatypes Equality Specif Decimal Hexadecimal
Number Nat Byte Peano Wf Tactics Tauto Sumbool Prelude"
ok=0; ko=0
start=$(date +%s)
for f in $FILES; do
  out=$("$ROCQ" compile -boot -noinit -R . Corelib "Init/$f.v" 2>&1)
  code=$?
  if [ $code -eq 0 ]; then
    ok=$((ok+1)); echo "OK    Init/$f.v"
  else
    ko=$((ko+1)); echo "FAIL  Init/$f.v (exit $code)"
    echo "$out" | grep -v '^ *$' | head -${ROCQ_ERR_LINES:-6} | sed 's/^/      /'
  fi
done
echo "$ok succeeded, $ko failed in $(( $(date +%s) - start )) s (work directory: $WORK)"
[ $ko -eq 0 ]
