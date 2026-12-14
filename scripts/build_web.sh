#!/bin/sh
# Build the web playground (a static site running the MoonBit-compiled Rocq
# in the browser) into site/:
#   1. build the native driver and compile Corelib's Init, derive and
#      extraction libraries with it (scripts/corelib_plugins.sh);
#   2. build the browser entry src/web in release mode for the WebAssembly
#      GC backend (rocq.wasm) and the JavaScript backend (rocq.js, the
#      fallback for browsers without WebAssembly GC or JS string builtins);
#   3. assemble site/: the page and its scripts (playground/), the two
#      builds (rocq/), and the compiled libraries packed into one file
#      (corelib.pack, read by playground/rocq-backend.js's unpack).
#
# Usage: scripts/build_web.sh [ROCQ_SOURCES [SITE_DIR]]
#   ROCQ_SOURCES  the Rocq source tree (default: .repos/rocq)
#   SITE_DIR      the output directory (default: site, replaced)
# Serve the result with e.g. `python3 -m http.server -d site 8000`.
# If `esbuild` is on the PATH, rocq.js is minified with it. With
# CORELIB_DIR set to the work directory of an earlier run of
# scripts/corelib_plugins.sh, step 1 is skipped and its .vo files are used.
set -eu
ROOT=$(cd "$(dirname "$0")/.." && pwd)
SRC=${1:-$ROOT/.repos/rocq}
SITE=${2:-$ROOT/site}
export PATH="$HOME/.moon/bin:$PATH"
WORK=$(mktemp -d)
trap 'rm -rf "$WORK"' EXIT

if [ -n "${CORELIB_DIR:-}" ]; then
  echo "== Corelib: using $CORELIB_DIR"
  CORELIB=$CORELIB_DIR
else
  echo "== Corelib (native driver)"
  CORELIB=$WORK/corelib
  sh "$ROOT/scripts/corelib_plugins.sh" "$SRC" "$CORELIB"
  # ssrmatching and ssreflect (with Program, Relations and Classes, their
  # dependencies); recompiling Init gives byte-identical .vo files
  sh "$ROOT/scripts/corelib_ssr.sh" "$SRC" "$CORELIB"
fi

echo "== src/web (wasm-gc, js)"
cd "$ROOT"
moon build --target wasm-gc --release src/web
moon build --target js --release src/web

echo "== $SITE"
rm -rf "$SITE"
mkdir -p "$SITE/rocq"
cp "$ROOT"/playground/*.html "$ROOT"/playground/*.css "$ROOT"/playground/*.js \
  "$SITE/"
cp "$ROOT/_build/wasm-gc/release/build/src/web/web.wasm" "$SITE/rocq/rocq.wasm"
if command -v esbuild >/dev/null 2>&1; then
  esbuild --minify --log-level=warning \
    "$ROOT/_build/js/release/build/src/web/web.js" --outfile="$SITE/rocq/rocq.js"
else
  cp "$ROOT/_build/js/release/build/src/web/web.js" "$SITE/rocq/rocq.js"
fi
touch "$SITE/.nojekyll"

# corelib.pack: "RVOP", u32 (little endian) length of the JSON index
# [{path, size}], the index, then the files; paths are those of the
# in-memory file system of the page (-R /corelib Corelib)
python3 - "$CORELIB" "$SITE/corelib.pack" <<'EOF'
import json, os, struct, sys
src, out = sys.argv[1], sys.argv[2]
files = []
for d in ("Init", "derive", "extraction", "Program", "Relations", "Classes",
          "ssrmatching", "ssr"):
    for f in sorted(os.listdir(os.path.join(src, d))):
        if f.endswith(".vo"):
            files.append(("/corelib/%s/%s" % (d, f), os.path.join(src, d, f)))
blobs = [open(p, "rb").read() for _, p in files]
index = json.dumps([{"path": v, "size": len(b)} for (v, _), b in zip(files, blobs)])
index = index.encode()
with open(out, "wb") as o:
    o.write(b"RVOP" + struct.pack("<I", len(index)) + index)
    for b in blobs:
        o.write(b)
print("corelib.pack: %d files, %d bytes" % (len(files), os.path.getsize(out)))
EOF

COMMIT=$(git -C "$ROOT" rev-parse --short HEAD 2>/dev/null || echo unknown)
cat >"$SITE/build-info.json" <<EOF
{ "commit": "$COMMIT", "date": "$(date -u +%Y-%m-%d)" }
EOF
ls -l "$SITE" "$SITE/rocq"
echo "Done: serve with  python3 -m http.server -d \"$SITE\" 8000"
