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
# The driver is built with `moon build --target native --release src/topbin`
# (and the worker process of native_compute, src/nativeworker).
# ROCQ_NATIVE_MODE=debug uses a debug build of the driver instead (cheaper
# to compile: the generated C file is ~1.5 GB, see .github/workflows/pages.yml).
#
# Each invocation is a separate process. The files are compiled in
# dependency order, as dune does: first Corelib/Init (with
# scripts/corelib_init.sh, in the same work directory), then Derive.v,
# Extraction.v, ExtrOcamlBasic.v and ExtrHaskellBasic.v, so the dependencies
# of a file are loaded from the .vo files written before (a dependency
# compiled in-process would differ from its separately compiled .vo, giving
# "inconsistent assumptions", see PORTING.md, "Compiled libraries").
set -u
ROOT=$(cd "$(dirname "$0")/.." && pwd)
SRC=${1:-$ROOT/.repos/rocq}
WORK=${2:-$(mktemp -d)}
export PATH="$HOME/.moon/bin:$PATH"
mkdir -p "$WORK"
# builds the driver and compiles Init in dependency order into $WORK/Init
sh "$ROOT/scripts/corelib_init.sh" "$SRC" "$WORK" >"$WORK/init.log" 2>&1 || {
  echo "Corelib/Init failed:"; cat "$WORK/init.log"; exit 2; }
echo "OK    Init (scripts/corelib_init.sh)"
MODE=${ROCQ_NATIVE_MODE:-release}
ROCQ=$ROOT/_build/native/$MODE/build/src/topbin/topbin.exe
for d in derive extraction; do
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
