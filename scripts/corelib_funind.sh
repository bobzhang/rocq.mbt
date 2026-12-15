#!/bin/sh
# Funind milestone: compile, with the MoonBit driver (`rocq compile`), the
# Rocq files that load the functional induction plugin
# (rocq-runtime.plugins.funind): Corelib has no funind directory (FunInd.v
# and Recdef.v are in Stdlib), so these are test-suite/prerequisite's
# funind.v (TestSuite.funind: [From Corelib Require Extraction] and
# [Declare ML Module "rocq-runtime.plugins.funind"]) and the upstream
# test-suite files that use Function / Functional Scheme / functional
# induction. Every dependency is compiled first, in dependency order, each
# in its own process: Corelib/Init (scripts/corelib_init.sh), Corelib's
# extraction/Extraction.v, then the prerequisites funind.v and vector.v,
# so that the dependencies of a file are loaded from the .vo files written
# before (as upstream, a library whose .vo file is missing is not found:
# a failure of a dependency is reported as such). The output of the
# test-suite/output files is compared with their .out file.
#
# Usage: scripts/corelib_funind.sh [ROCQ_SOURCES [WORKDIR]]
#   ROCQ_SOURCES  the Rocq source tree (default: .repos/rocq)
#   WORKDIR       scratch directory (default: a fresh temporary directory);
#                 Corelib is copied to WORKDIR/Corelib, the prerequisites
#                 to WORKDIR/TestSuite and the test files to WORKDIR/bugs
#                 and WORKDIR/output; the outputs are written there.
# The driver is built with `moon build --target native --release src/topbin`
# (and the worker process of native_compute, src/nativeworker).
# ROCQ_NATIVE_MODE=debug uses a debug build of the driver instead.
set -u
ROOT=$(cd "$(dirname "$0")/.." && pwd)
SRC=$(cd "${1:-$ROOT/.repos/rocq}" && pwd)
WORK=${2:-$(mktemp -d)}
export PATH="$HOME/.moon/bin:$PATH"
mkdir -p "$WORK/Corelib"
# builds the driver and compiles Init in dependency order into
# $WORK/Corelib/Init
sh "$ROOT/scripts/corelib_init.sh" "$SRC" "$WORK/Corelib" >"$WORK/init.log" 2>&1 || {
  echo "Corelib/Init failed:"; cat "$WORK/init.log"; exit 2; }
echo "OK    (dependency) Init (scripts/corelib_init.sh)"
MODE=${ROCQ_NATIVE_MODE:-release}
ROCQ=$ROOT/_build/native/$MODE/build/src/topbin/topbin.exe
rm -rf "$WORK/Corelib/extraction" "$WORK/TestSuite" "$WORK/bugs" "$WORK/output"
cp -R "$SRC/theories/Corelib/extraction" "$WORK/Corelib/extraction"
mkdir -p "$WORK/TestSuite" "$WORK/bugs" "$WORK/output"
cp "$SRC/test-suite/prerequisite/funind.v" "$SRC/test-suite/prerequisite/vector.v" \
  "$WORK/TestSuite/"
cd "$WORK" || exit 2
FLAGS="-boot -R Corelib Corelib -R TestSuite TestSuite"
dep() {
  out=$("$ROCQ" compile $FLAGS "$1" 2>&1) || {
    echo "FAIL  (dependency) $1"
    echo "$out" | grep -v '^ *$' | head -${ROCQ_ERR_LINES:-6} | sed 's/^/      /'
    return 1; }
  echo "OK    (dependency) $1"
}
dep Corelib/extraction/Extraction.v
dep TestSuite/funind.v
dep TestSuite/vector.v
# the upstream test files using the plugin (test-suite/bugs and
# test-suite/output; test-suite/success has none in this version)
BUGS="bug_4250 bug_4502 bug_5372 bug_6719 bug_11846 bug_12417 bug_12713
bug_21513"
OUTPUT="bug_16565"
ok=0; ko=0
start=$(date +%s)
for f in $BUGS; do
  cp "$SRC/test-suite/bugs/$f.v" bugs/
  out=$("$ROCQ" compile $FLAGS "bugs/$f.v" 2>&1)
  code=$?
  if [ $code -eq 0 ]; then
    ok=$((ok+1)); echo "OK    bugs/$f.v"
  else
    ko=$((ko+1)); echo "FAIL  bugs/$f.v (exit $code)"
    echo "$out" | grep -v '^ *$' | head -${ROCQ_ERR_LINES:-6} | sed 's/^/      /'
  fi
done
for f in $OUTPUT; do
  cp "$SRC/test-suite/output/$f.v" "$SRC/test-suite/output/$f.out" output/
  "$ROCQ" compile $FLAGS -test-mode "output/$f.v" >"output/$f.log" 2>&1
  code=$?
  if [ $code -eq 0 ] && diff -u "output/$f.out" "output/$f.log" >"output/$f.diff"; then
    ok=$((ok+1)); echo "OK    output/$f.v (output matches $f.out)"
  else
    ko=$((ko+1)); echo "FAIL  output/$f.v (exit $code)"
    head -${ROCQ_ERR_LINES:-6} "output/$f.diff" "output/$f.log" | sed 's/^/      /'
  fi
done
echo "$ok succeeded, $ko failed in $(( $(date +%s) - start )) s (work directory: $WORK)"
[ $ko -eq 0 ]
