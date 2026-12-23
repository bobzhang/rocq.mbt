#!/bin/sh
# Files of upstream's test-suite that the port once failed: compile each one
# with the MoonBit driver, on the Corelib/Init compiled by corelib_init.sh
# (run it first; it also builds the driver).
#
# Usage: scripts/testsuite_regressions.sh WORKDIR [ROCQ_SOURCES]
#   WORKDIR       the scratch directory given to corelib_init.sh
#   ROCQ_SOURCES  the Rocq source tree (default: .repos/rocq)
# ROCQ_NATIVE_MODE is as in corelib_init.sh; ROCQ overrides the driver.
set -u
ROOT=$(cd "$(dirname "$0")/.." && pwd)
WORK=$(cd "${1:?WORKDIR}" && pwd) || exit 2
SRC=$(cd "${2:-$ROOT/.repos/rocq}" && pwd) || exit 2
ROCQ=${ROCQ:-$ROOT/_build/native/${ROCQ_NATIVE_MODE:-release}/build/src/topbin/topbin.exe}
OUT=$WORK/testsuite
mkdir -p "$OUT"
# options and tables, Timeout in the kernel's conversion, anomalies raised by
# the kernel's reduction, delegated proofs, coercions in bindings
FILES="success/GenerateGoalNames success/QualifiedGoalNames bugs/bug_21637
success/UnfoldDepHeuristic success/UnfoldHeightHeuristic
bugs/bug_18206
bugs/bug_6366_async stm/abstract stm/arg_filter_1
stm/delayed_restrict_univs_9093 stm/worker_global_univs
bugs/bug_22723"
ok=0; ko=0
for f in $FILES; do
  n=$(basename "$f")
  cp "$SRC/test-suite/$f.v" "$OUT/$n.v" || exit 2
  args=$(sed -n 's/.*coq-prog-args: (\([^)]*\)).*/\1/p' "$OUT/$n.v" | tr -d '"')
  # shellcheck disable=SC2086 # the options are words
  if out=$("$ROCQ" compile -boot -q -R "$WORK/Init" Corelib.Init $args "$OUT/$n.v" 2>&1); then
    ok=$((ok+1)); echo "OK    $f"
  else
    ko=$((ko+1)); echo "FAIL  $f"
    echo "$out" | grep -v '^ *$' | tail -6 | sed 's/^/      /'
  fi
done
echo "$ok succeeded, $ko failed"
[ $ko -eq 0 ]
