#!/bin/sh
# Corelib/ssr milestone: compile theories/Corelib/ssrmatching and
# theories/Corelib/ssr of the Rocq sources with the MoonBit driver
# (`rocq compile`), as dune does for Corelib (-boot -R <Corelib> Corelib),
# after their dependencies (Corelib/Init, compiled with -noinit, and the
# files of Corelib/Program, Relations and Classes that ssrsetoid.v needs),
# and report which files succeed and the first error of the others.
#
# Usage: scripts/corelib_ssr.sh [ROCQ_SOURCES [WORKDIR]]
#   ROCQ_SOURCES  the Rocq source tree (default: .repos/rocq)
#   WORKDIR       scratch directory where theories/Corelib is copied
#                 (default: a fresh temporary directory); the .vo, .glob
#                 and .aux files are written there.
# The driver is built with `moon build --target native --release src/topbin`
# (and the worker process of native_compute, src/nativeworker).
# ROCQ_NATIVE_MODE=debug uses a debug build of the driver instead (cheaper
# to compile: the generated C file is ~1.5 GB, see .github/workflows/pages.yml).
#
# Each invocation is a separate process; the files are compiled in
# dependency order (as dune does), so the dependencies of a file are loaded
# from the .vo files written by the previous invocations (as upstream, a
# library whose .vo file is missing is not found). Only the ssrmatching and
# ssr files are counted; a failure of a dependency is reported as such.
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
mkdir -p "$WORK"
for d in Init Program Relations Classes ssrmatching ssr; do
  rm -rf "$WORK/$d"
  cp -R "$SRC/theories/Corelib/$d" "$WORK/$d"
done
cd "$WORK" || exit 2
INIT="Notations Ltac Logic Datatypes Equality Specif Decimal Hexadecimal
Number Nat Byte Peano Wf Tactics Tauto Sumbool Prelude"
DEPS="Program/Basics Program/Tactics Relations/Relation_Definitions
Classes/Init Classes/RelationClasses"
SSR="ssrmatching/ssrmatching ssr/ssrclasses ssr/ssrunder ssr/ssreflect_rw
ssr/ssreflect ssr/ssrfun ssr/ssrbool ssr/ssrsetoid"
start=$(date +%s)
for f in $INIT; do
  out=$("$ROCQ" compile -boot -noinit -R . Corelib "Init/$f.v" 2>&1) || {
    echo "FAIL  (dependency) Init/$f.v"
    echo "$out" | grep -v '^ *$' | head -${ROCQ_ERR_LINES:-6} | sed 's/^/      /'; }
done
for f in $DEPS; do
  out=$("$ROCQ" compile -boot -R . Corelib "$f.v" 2>&1) || {
    echo "FAIL  (dependency) $f.v"
    echo "$out" | grep -v '^ *$' | head -${ROCQ_ERR_LINES:-6} | sed 's/^/      /'; }
done
ok=0; ko=0
for f in $SSR; do
  t0=$(date +%s)
  out=$("$ROCQ" compile -boot -R . Corelib "$f.v" 2>&1)
  code=$?
  if [ $code -eq 0 ]; then
    ok=$((ok+1)); echo "OK    $f.v ($(( $(date +%s) - t0 )) s)"
  else
    ko=$((ko+1)); echo "FAIL  $f.v (exit $code)"
    echo "$out" | grep -v '^ *$' | head -${ROCQ_ERR_LINES:-6} | sed 's/^/      /'
  fi
done
echo "$ok succeeded, $ko failed in $(( $(date +%s) - start )) s (work directory: $WORK)"
[ $ko -eq 0 ]
