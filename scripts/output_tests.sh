#!/bin/sh
# Output tests: run files of Rocq's test-suite/output with the MoonBit
# driver as upstream's test-suite/Makefile does, and compare their output
# with the .out files.
#
# Usage: scripts/output_tests.sh WORKDIR [PATTERN...]
#   WORKDIR   a directory where scripts/corelib_all.sh compiled Corelib
#             (WORKDIR/Corelib); it is compiled there first if
#             WORKDIR/Corelib/Init/Prelude.vo does not exist.
#   PATTERN   shell globs of test names relative to test-suite/output
#             (default: *, every output/*.v file).
# Environment: ROCQ_SOURCES (default .repos/rocq), ROCQ_NATIVE_MODE as in
# the other scripts, ROCQ_DIFF_LINES (default 20) lines of diff shown per
# failing test.
#
# Setup, as upstream's test-suite with an installed Rocq:
#   - WORKDIR/coqlib is the -coqlib: theories -> WORKDIR/Corelib, and
#     user-contrib/Ltac2 compiled by scripts/ltac2.sh (for the ltac2 tests);
#     WORKDIR/rocq-runtime/plugins is the (empty: plugins are linked
#     statically) runtime library that Envars looks for next to it;
#   - test-suite is copied to WORKDIR/test-suite and its prerequisite/*.v
#     files are compiled in dependency order with
#     `rocq c -q -R prerequisite TestSuite F`;
#   - each test runs from the test-suite directory as
#     `rocq c -q -R prerequisite TestSuite -test-mode -async-proofs off
#      output/F.v ARGS` (ARGS from the file's `coq-prog-args: (...)`),
#     followed by "coqc exited with code N" on failure; lines containing
#     "Welcome to Rocq", "[Loading ML file", "Skipping rcfile loading" and
#     lines starting with "<W>" are removed, and the result is compared
#     with output/F.out by `diff -a -u --strip-trailing-cr`.
set -u
ROOT=$(cd "$(dirname "$0")/.." && pwd)
[ $# -ge 1 ] || { echo "usage: $0 WORKDIR [PATTERN...]"; exit 2; }
WORK=$(mkdir -p "$1" && cd "$1" && pwd); shift
SRC=${ROCQ_SOURCES:-$ROOT/.repos/rocq}
MODE=${ROCQ_NATIVE_MODE:-release}
ROCQ=$ROOT/_build/native/$MODE/build/src/topbin/topbin.exe
if [ ! -f "$WORK/Corelib/Init/Prelude.vo" ]; then
  sh "$ROOT/scripts/corelib_all.sh" "$SRC" "$WORK" >"$WORK/corelib.log" 2>&1 || {
    echo "Corelib failed (see $WORK/corelib.log)"; exit 2; }
else
  export PATH="$HOME/.moon/bin:$PATH"
  if [ "$MODE" = release ]; then MFLAG=--release; else MFLAG=; fi
  (cd "$ROOT" && moon build --target native $MFLAG src/topbin src/nativeworker >/dev/null 2>&1) || {
    echo "build failed"; exit 2; }
fi
mkdir -p "$WORK/coqlib/user-contrib" "$WORK/rocq-runtime/plugins"
ln -sfn "$WORK/Corelib" "$WORK/coqlib/theories"
if [ ! -f "$WORK/coqlib/user-contrib/Ltac2/Ltac2.vo" ]; then
  CORELIB_DIR=$WORK/Corelib sh "$ROOT/scripts/ltac2.sh" "$SRC" \
    "$WORK/coqlib/user-contrib" >"$WORK/ltac2.log" 2>&1 ||
    echo "warning: Ltac2 failed (see $WORK/ltac2.log)"
fi
COQC="$ROCQ c -coqlib $WORK/coqlib -q -R prerequisite TestSuite"
prog_args() {
  sed -n 's/^.*coq-prog-args:[[:space:]]*(\([^)]*\)).*/\1/p' "$1"
}
if [ ! -d "$WORK/test-suite" ]; then
  cp -R "$SRC/test-suite" "$WORK/test-suite"
  cd "$WORK/test-suite" || exit 2
  # prerequisites, in dependency order (Require of TestSuite.X)
  PRE=$(python3 -I - <<'EOF'
import os, re
fs = sorted(f[:-2] for f in os.listdir("prerequisite") if f.endswith(".v"))
deps = {}
for f in fs:
    t = open("prerequisite/%s.v" % f, encoding="utf-8").read()
    deps[f] = [g for g in fs if g != f and
               re.search(r"\bTestSuite\.%s\b|From TestSuite Require[^.]*\b%s\b"
                         % (g, g), t)]
order = []
def visit(f):
    if f in order: return
    for g in deps[f]: visit(g)
    order.append(f)
for f in fs: visit(f)
print(" ".join(order))
EOF
)
  for f in $PRE; do
    # the arguments are shell words, as in upstream's Makefile
    eval "$COQC \"prerequisite/$f.v\" $(prog_args "prerequisite/$f.v")" \
      >"prerequisite/$f.log" 2>&1 || echo "prerequisite $f.v failed"
  done
fi
cd "$WORK/test-suite" || exit 2
[ $# -eq 0 ] && set -- '*'
ok=0; ko=0; failed=""
for pat in "$@"; do
  for v in output/$pat.v; do
    [ -f "$v" ] || continue
    t=${v%.v}
    { eval "$COQC -test-mode -async-proofs off \"$v\" $(prog_args "$v")" 2>&1
      R=$?; [ $R = 0 ] || printf '\ncoqc exited with code %s\n' "$R"
    } | grep -a -v "Welcome to Rocq" | grep -a -v "\[Loading ML file" \
      | grep -a -v "Skipping rcfile loading" | grep -a -v "^<W>" \
      >"$t.out.real"
    if diff -a -u --strip-trailing-cr "$t.out" "$t.out.real" >"$t.diff" 2>&1; then
      ok=$((ok+1)); echo "OK    $v"; rm -f "$t.diff"
    else
      ko=$((ko+1)); failed="$failed ${t#output/}"; echo "FAIL  $v"
      sed -n "3,$((2 + ${ROCQ_DIFF_LINES:-20}))p" "$t.diff" | sed 's/^/      /'
    fi
  done
done
echo "$ok matched, $ko differ (outputs: $WORK/test-suite/output/*.out.real)"
[ -n "$failed" ] && echo "differ:$failed"
[ $ko -eq 0 ]
