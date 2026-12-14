#!/bin/sh
# Corelib plugin milestone: compile the Corelib files of the derive and
# extraction plugins (theories/Corelib/derive/Derive.v,
# theories/Corelib/extraction/*.v) with the MoonBit driver (`rocq
# compile`), as dune does for Corelib outside Init (-boot -R <Corelib>
# Corelib, with the prelude), and report which files succeed and the first
# error lines of the others.
#
# Usage: scripts/corelib_plugins.sh [ROCQ_SOURCES [WORKDIR]]
#   ROCQ_SOURCES  the Rocq source tree (default: .repos/rocq)
#   WORKDIR       scratch directory where Corelib/{Init,derive,extraction}
#                 are copied (default: a fresh temporary directory); the
#                 outputs are written there.
# The driver is built with `moon build --target native --release src/topbin`.
#
# Each invocation is a separate process, so the dependencies of a file (the
# prelude, Extraction.v) are recompiled from source in that process (see
# PORTING.md, Toplevel).
set -u
ROOT=$(cd "$(dirname "$0")/.." && pwd)
SRC=${1:-$ROOT/.repos/rocq}
WORK=${2:-$(mktemp -d)}
export PATH="$HOME/.moon/bin:$PATH"
(cd "$ROOT" && moon build --target native --release src/topbin >/dev/null 2>&1) || {
  echo "build failed"; exit 2; }
ROCQ=$ROOT/_build/native/release/build/src/topbin/topbin.exe
mkdir -p "$WORK"
for d in Init derive extraction; do
  rm -rf "${WORK:?}/$d"
  cp -R "$SRC/theories/Corelib/$d" "$WORK/$d"
done
cd "$WORK" || exit 2
FILES="derive/Derive extraction/Extraction extraction/ExtrOcamlBasic
extraction/ExtrHaskellBasic"
ok=0; ko=0
for f in $FILES; do
  out=$("$ROCQ" compile -boot -R . Corelib "$f.v" 2>&1)
  code=$?
  if [ $code -eq 0 ]; then
    ok=$((ok+1)); echo "OK    $f.v"
  else
    ko=$((ko+1)); echo "FAIL  $f.v (exit $code)"
    echo "$out" | grep -v '^ *$' | head -${ROCQ_ERR_LINES:-6} | sed 's/^/      /'
  fi
done
echo "$ok succeeded, $ko failed (work directory: $WORK)"
[ $ko -eq 0 ]
