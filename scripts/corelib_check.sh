#!/bin/sh
# Re-check compiled Corelib libraries with the checker (`rocq check`, port
# of rocqchk): compiles Corelib/Init with scripts/corelib_init.sh (unless
# WORKDIR already holds its .vo files and ROCQ_NO_COMPILE=1), then runs
#   rocq check -silent -boot -Q WORKDIR Corelib -o <every library>
# on all the .vo files found under WORKDIR, and prints the checker's
# output (the context summary of -o) and its exit code.
#
# Usage: scripts/corelib_check.sh [ROCQ_SOURCES [WORKDIR]]
#   (as scripts/corelib_init.sh; WORKDIR defaults to a fresh temporary
#   directory)
set -u
ROOT=$(cd "$(dirname "$0")/.." && pwd)
SRC=${1:-$ROOT/.repos/rocq}
WORK=${2:-$(mktemp -d)}
MODE=${ROCQ_NATIVE_MODE:-release}
if [ "${ROCQ_NO_COMPILE:-0}" != 1 ]; then
  sh "$ROOT/scripts/corelib_init.sh" "$SRC" "$WORK" || exit 2
fi
ROCQ=$ROOT/_build/native/$MODE/build/src/topbin/topbin.exe
cd "$WORK" || exit 2
LIBS=$(find . -name '*.vo' | sed 's|^\./||; s|\.vo$||; s|/|.|g; s|^|Corelib.|' | sort)
[ -n "$LIBS" ] || { echo "no .vo file in $WORK"; exit 2; }
start=$(date +%s)
# shellcheck disable=SC2086
"$ROCQ" check -silent -boot -Q . Corelib -o $LIBS
code=$?
echo "rocq check: exit $code, $(echo "$LIBS" | wc -l | tr -d ' ') libraries in $(( $(date +%s) - start )) s (work directory: $WORK)"
# -bytecode-compiler yes recompiles the libraries with the checker's VM flag
# (upstream Safe_checking.vm_library_of): a library compiled with
# -bytecode-compiler no, whose proof is a VMcast, is still checked by the VM.
V=$(mktemp -d)
cat > "$V/VmNo.v" <<'VEOF'
From Corelib Require Import Init.Prelude.
Definition one := 1.
Lemma ok : one = 1.
Proof. vm_cast_no_check (eq_refl 1). Qed.
VEOF
"$ROCQ" c -q -boot -Q . Corelib -R "$V" VmCheck -bytecode-compiler no "$V/VmNo.v" &&
  "$ROCQ" check -silent -boot -Q . Corelib -R "$V" VmCheck -bytecode-compiler yes VmCheck.VmNo
vcode=$?
rm -rf "$V"
echo "rocq check -bytecode-compiler yes on a library compiled without the VM: exit $vcode"
[ $code -eq 0 ] && code=$vcode
exit $code
