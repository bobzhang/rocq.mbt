#!/bin/sh
# native_compute tests: the differential tests of scripts/native_compute/
# diff.v (native_compute against lazy and cbv), the files of Rocq's
# test-suite that use native_compute or native casts (<<:), and optionally
# the timings of scripts/native_compute/bench.v.
#
# Usage: scripts/native_compute.sh WORKDIR [diff] [suite] [bench]
#   WORKDIR   scratch directory; Corelib is compiled there by
#             scripts/corelib_all.sh (unless WORKDIR/Corelib/Init/Prelude.vo
#             exists) and Ltac2 by scripts/ltac2.sh (for the test-suite
#             files that need it); default steps: diff suite.
# Environment: ROCQ_SOURCES (default .repos/rocq), ROCQ_NATIVE_MODE as in
# the other scripts, ROCQ_TIMEOUT (default 600) seconds per file.
#
# Each test-suite file runs from a copy as upstream's test-suite does
# (`rocq c -q -R prerequisite TestSuite F`); a file passes when the
# driver exits with 0 (test-suite/bugs and success semantics).
set -u
ROOT=$(cd "$(dirname "$0")/.." && pwd)
[ $# -ge 1 ] || { echo "usage: $0 WORKDIR [diff] [suite] [bench]"; exit 2; }
WORK=$(mkdir -p "$1" && cd "$1" && pwd); shift
STEPS=${*:-diff suite}
SRC=${ROCQ_SOURCES:-$ROOT/.repos/rocq}
MODE=${ROCQ_NATIVE_MODE:-release}
if [ "$MODE" = release ]; then MFLAG=--release; else MFLAG=; fi
export PATH="$HOME/.moon/bin:$PATH"
(cd "$ROOT" && moon build --target native $MFLAG src/topbin src/nativeworker >/dev/null 2>&1) || {
  echo "build failed"; exit 2; }
ROCQ=$ROOT/_build/native/$MODE/build/src/topbin/topbin.exe
if [ ! -f "$WORK/Corelib/Init/Prelude.vo" ]; then
  sh "$ROOT/scripts/corelib_all.sh" "$SRC" "$WORK" >"$WORK/corelib.log" 2>&1 || {
    echo "Corelib failed (see $WORK/corelib.log)"; exit 2; }
fi
TIMEOUT=${ROCQ_TIMEOUT:-600}
run() { # run DIR FILE ARGS...: compile FILE in DIR with a time limit
  d=$1; shift
  (cd "$d" && perl -e 'alarm shift; exec @ARGV' "$TIMEOUT" \
    "$ROCQ" compile -boot -R "$WORK/Corelib" Corelib -Q "$WORK/prerequisite" TestSuite \
    -R "$WORK/Ltac2" Ltac2 -w -deprecated-native-compiler-option "$@")
}
status=0
for step in $STEPS; do
  case $step in
  diff)
    mkdir -p "$WORK/native_diff"
    cp "$ROOT/scripts/native_compute/diff.v" "$WORK/native_diff/"
    if out=$(run "$WORK/native_diff" diff.v 2>&1); then
      echo "OK    diff.v ($(grep -c '^Goal True' "$WORK/native_diff/diff.v") differential tests)"
    else
      echo "FAIL  diff.v"; echo "$out" | tail -8 | sed 's/^/      /'; status=1
    fi ;;
  suite)
    if [ ! -f "$WORK/Ltac2/Ltac2.vo" ]; then
      CORELIB_DIR=$WORK/Corelib sh "$ROOT/scripts/ltac2.sh" "$SRC" "$WORK" >"$WORK/ltac2.log" 2>&1
    fi
    mkdir -p "$WORK/prerequisite" "$WORK/native_suite"
    if [ ! -f "$WORK/prerequisite/sint63.vo" ]; then
      cp "$SRC/test-suite/prerequisite/sint63.v" "$WORK/prerequisite/"
      run "$WORK/prerequisite" sint63.v >/dev/null 2>&1
    fi
    ok=0; ko=0
    for f in $(cd "$SRC/test-suite" && grep -rlE "native_compute|<<:" primitive success bugs ltac2 output | grep '\.v$' | sort); do
      cp "$SRC/test-suite/$f" "$WORK/native_suite/"
      b=$(basename "$f")
      start=$(date +%s)
      if out=$(run "$WORK/native_suite" "$b" 2>&1); then
        ok=$((ok+1)); echo "OK    $f ($(( $(date +%s) - start )) s)"
      else
        ko=$((ko+1)); echo "FAIL  $f"; echo "$out" | grep -v '^ *$' | tail -4 | sed 's/^/      /'
      fi
    done
    echo "test-suite: $ok succeeded, $ko failed"
    [ $ko -eq 0 ] || status=1 ;;
  bench)
    mkdir -p "$WORK/native_bench"
    cp "$ROOT/scripts/native_compute/bench.v" "$WORK/native_bench/"
    run "$WORK/native_bench" bench.v 2>&1 | grep -E "^Finished|Error" ;;
  *) echo "unknown step $step"; exit 2 ;;
  esac
done
exit $status
