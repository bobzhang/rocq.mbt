#!/bin/sh
# Files of upstream's test-suite that the port once failed: compile each one
# with the MoonBit driver, on the Corelib/Init compiled by corelib_init.sh
# (run it first; it also builds the driver); and two files of our own.
#
# Usage: scripts/testsuite_regressions.sh WORKDIR [ROCQ_SOURCES]
#   WORKDIR       the scratch directory given to corelib_init.sh
#   ROCQ_SOURCES  the Rocq source tree (default: .repos/rocq)
# ROCQ_NATIVE_MODE is as in corelib_init.sh; ROCQ overrides the driver.
# shellcheck disable=SC2086 # the options are words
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
  if out=$("$ROCQ" compile -boot -q -R "$WORK/Init" Corelib.Init $args "$OUT/$n.v" 2>&1); then
    ok=$((ok+1)); echo "OK    $f"
  else
    ko=$((ko+1)); echo "FAIL  $f"
    echo "$out" | grep -v '^ *$' | tail -6 | sed 's/^/      /'
  fi
done
# not in upstream's test-suite: a query on a delegated proof computes it, and
# Timeout stops every reduction
cat >"$OUT/pending_proof.v" <<'EOF'
Axiom ax : False.
Lemma l : 1 = 2. Proof. abstract (destruct ax). Qed.
Print Assumptions l.
EOF
cat >"$OUT/timeout_reductions.v" <<'EOF'
Fixpoint fact (n : nat) := match n with O => 1 | S n => (S n) * fact n end.
Fail Timeout 1 Eval cbv in fact 12.
Fail Timeout 1 Eval lazy in fact 12.
Fail Timeout 1 Eval simpl in fact 12.
Fail Timeout 1 Eval cbn in fact 12.
Fail Timeout 1 Eval vm_compute in fact 12.
Check eq_refl : fact 5 = 120.
EOF
extra() {
  if out=$("$ROCQ" compile -boot -q -R "$WORK/Init" Corelib.Init $2 "$OUT/$1.v" 2>&1) &&
    echo "$out" | grep -q "$3"; then
    ok=$((ok+1)); echo "OK    $1"
  else
    ko=$((ko+1)); echo "FAIL  $1"; echo "$out" | tail -6 | sed 's/^/      /'
  fi
}
extra pending_proof "-async-proofs on" "^ax : False"
extra timeout_reductions "" "fact 5 = 120"
echo "$ok succeeded, $ko failed"
[ $ko -eq 0 ]
