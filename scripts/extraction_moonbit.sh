#!/bin/sh
# Compile-and-run tests of the MoonBit backend of extraction
# (src/plugins/extraction_moonbit).
#
# Usage: scripts/extraction_moonbit.sh [WORKDIR]
#   WORKDIR  scratch directory (default: a fresh temporary directory)
# Environment:
#   ROCQ_SOURCES      the Rocq source tree (default: .repos/rocq)
#   ROCQ_NATIVE_MODE  release (default) or debug build of the driver
#   TARGETS           MoonBit backends (default: "native wasm-gc js")
#   MODES             representations (default: "typed universal")
#   ONLY              run only the corpus files whose name matches
#   UPSTREAM          0: skip the upstream test-suite files
#
# Steps: build the native driver (`moon build --target native src/topbin`),
# compile Corelib/Init (scripts/corelib_init.sh) and the Corelib files the
# corpus needs, with the support files ExtrMoonBit*.v of the backend (copied
# to Corelib/extraction). Then, for each file NAME.v of the corpus
# (src/plugins/extraction_moonbit/corpus), in each mode (typed: the default;
# universal: with `Set Extraction MoonBit Universal`):
#   - compile NAME.v in a fresh MoonBit module whose package `lib` receives
#     the extracted code (the file extracts with `Extraction "NAME.mbt" ...`
#     or `Separate Extraction`, the output directory being `lib`);
#   - add the package `main` (NAME.main.mbt, which prints results);
#   - `moon run main` on each backend and compare the output with
#     NAME.expected (values that NAME.v also checks in Rocq, by
#     `eq_refl` examples or `Compute`).
# Finally, the extraction files of upstream's test-suite that do not need
# Stdlib are re-run with Extraction Language MoonBit, each extraction
# command into a package of its own, and compiled (`moon build`) on each
# backend (compile only: they have no main).
set -u
ROOT=$(cd "$(dirname "$0")/.." && pwd)
SRC=${ROCQ_SOURCES:-$ROOT/.repos/rocq}
WORK=${1:-$(mktemp -d)}
TARGETS=${TARGETS:-"native wasm-gc js"}
MODES=${MODES:-"typed universal"}
ONLY=${ONLY:-}
export PATH="$HOME/.moon/bin:$HOME/.local/node/bin:$PATH"
CORPUS=$ROOT/src/plugins/extraction_moonbit/corpus
THEORIES=$ROOT/src/plugins/extraction_moonbit/theories
mkdir -p "$WORK"
WORK=$(cd "$WORK" && pwd)
sh "$ROOT/scripts/corelib_init.sh" "$SRC" "$WORK" >"$WORK/init.log" 2>&1 || {
  echo "Corelib/Init failed:"; cat "$WORK/init.log"; exit 2; }
echo "OK    Init (scripts/corelib_init.sh)"
MODE=${ROCQ_NATIVE_MODE:-release}
ROCQ=$ROOT/_build/native/$MODE/build/src/topbin/topbin.exe
for d in extraction BinNums Numbers Floats Array Strings; do
  rm -rf "${WORK:?}/$d"
  cp -R "$SRC/theories/Corelib/$d" "$WORK/$d"
done
cp "$THEORIES"/*.v "$WORK/extraction/"
cd "$WORK" || exit 2
LIBS="extraction/Extraction Numbers/BinNums BinNums/PosDef BinNums/NatDef BinNums/IntDef
Numbers/Cyclic/Int63/CarryType Numbers/Cyclic/Int63/PrimInt63 Floats/FloatClass Floats/PrimFloat
Array/PrimArray Strings/PrimString extraction/ExtrMoonBitBasic
extraction/ExtrMoonBitNat extraction/ExtrMoonBitZ extraction/ExtrMoonBitInt63
extraction/ExtrMoonBitFloats extraction/ExtrMoonBitPArray
extraction/ExtrMoonBitString"
for f in $LIBS; do
  if ! out=$("$ROCQ" compile -boot -R . Corelib "$f.v" 2>&1); then
    echo "FAIL  $f.v"; echo "$out" | head -10 | sed 's/^/      /'; exit 2
  fi
done
echo "OK    Corelib files and ExtrMoonBit*.v"

# a fresh MoonBit module in $1 with the packages lib and main
new_module() {
  rm -rf "${1:?}"
  mkdir -p "$1/lib" "$1/main"
  printf 'name = "rocq/extr"\n' >"$1/moon.mod"
  printf '' >"$1/lib/moon.pkg"
  printf 'import {\n  "rocq/extr/lib",\n}\n\npkgtype(kind: "executable")\n' \
    >"$1/main/moon.pkg"
}

total=0; pass=0; failures=""
mkdir -p "$WORK/run"
for v in "$CORPUS"/*.v; do
  name=$(basename "$v" .v)
  case "$name" in *"$ONLY"*) ;; *) continue ;; esac
  for m in $MODES; do
    dir=$WORK/run/$name.$m
    new_module "$dir"
    if [ "$m" = universal ]; then
      printf 'Set Extraction MoonBit Universal.\n' >"$dir/lib/$name.v"
    else
      : >"$dir/lib/$name.v"
    fi
    cat "$v" >>"$dir/lib/$name.v"
    cp "$CORPUS/$name.main.mbt" "$dir/main/main.mbt"
    if ! out=$(cd "$dir/lib" && "$ROCQ" compile -boot -R "$WORK" Corelib -w -extraction-default-directory "$name.v" 2>&1); then
      for t in $TARGETS; do
        total=$((total+1)); failures="$failures $name.$m.$t"
        eval "cnt_${m}_$(echo $t | tr - _)=\$((\${cnt_${m}_$(echo $t | tr - _):-0}+0))"
      done
      echo "FAIL  $name ($m): extraction failed"
      echo "$out" | head -8 | sed 's/^/      /'
      continue
    fi
    rm -f "$dir/lib/$name.v" "$dir/lib/$name.vo" "$dir/lib/$name.glob" "$dir/lib/.$name.aux" "$dir/lib/$name.vos" "$dir/lib/$name.vok"
    for t in $TARGETS; do
      total=$((total+1))
      key=cnt_${m}_$(echo $t | tr - _)
      res=$(cd "$dir" && moon run --target "$t" main 2>"$dir/stderr.$t")
      if [ "$res" = "$(cat "$CORPUS/$name.expected")" ]; then
        pass=$((pass+1)); eval "$key=\$((\${$key:-0}+1))"
        echo "OK    $name ($m, $t)"
      else
        eval "$key=\$((\${$key:-0}+0))"
        failures="$failures $name.$m.$t"
        echo "FAIL  $name ($m, $t)"
        { echo "$res"; grep -A6 '^Error' "$dir/stderr.$t"; } | grep -v '^ *$' | head -${ROCQ_ERR_LINES:-12} | sed 's/^/      /'
      fi
    done
  done
done
echo "corpus: $pass/$total passed"
for m in $MODES; do
  for t in $TARGETS; do
    key=cnt_${m}_$(echo $t | tr - _)
    eval "echo \"  $m $t: \${$key:-0} passed\""
  done
done

# upstream test-suite files, compile only
utotal=0; upass=0; uskip=0
if [ "${UPSTREAM:-1}" = 1 ] && { [ -z "$ONLY" ] || [ "$ONLY" = upstream ]; }; then
  for v in "$SRC"/test-suite/success/*xtraction*.v "$SRC"/test-suite/output/*xtraction*.v \
           "$SRC"/test-suite/output/extra_dep.v "$SRC"/test-suite/bugs/*.v; do
    grep -q 'Extraction' "$v" || continue
    name=$(basename "$v" .v)
    dir=$WORK/up/$name
    new_module "$dir"
    rm -rf "$dir/lib" "$dir/main"
    python3 - "$v" "$dir" <<'PY' || continue
import re, sys, os
src, d = sys.argv[1], sys.argv[2]
s = open(src, encoding='utf-8', errors='replace').read()
if re.search(r'\b(Stdlib|Coq\.|From Coq|Require Import (Arith|List|ZArith|String|Ascii|Lia|Program|Bool|Vector|Fin))\b', s):
    sys.exit(3)
if re.search(r'^\s*Extract\s+(Inductive|Constant|Inlined|Foreign|Callback)', s, re.M):
    sys.exit(4)  # custom extractions written in OCaml
n = [0]
def pkg():
    n[0] += 1
    p = 'p%d' % n[0]
    os.makedirs(os.path.join(d, p), exist_ok=True)
    open(os.path.join(d, p, 'moon.pkg'), 'w').close()
    return p
out = ['Require Corelib.extraction.Extraction.',
       'Declare ML Module "rocq-runtime.plugins.extraction_moonbit".',
       'Extraction Language MoonBit.']
# commands are split on ". " at line ends; good enough for the test files
for line in s.split('\n'):
    t = line.strip()
    if re.match(r'^(Fail\s+)?Extraction Language\b', t) or re.match(r'^Extraction TestCompile\b', t):
        continue
    m = re.match(r'^(\s*)(Recursive\s+)?Extraction\s+("[^"]*"\s+)?([A-Za-z_][\w\'.]*(\s+[A-Za-z_][\w\'.]*)*)\s*\.(.*)$', line)
    if m and not re.match(r'^\s*Extraction\s+(Inline|NoInline|Implicit|Blacklist|Library|Language|Output|Conservative|Optimize|KeepSingleton|AutoInline|SafeImplicits|Flag|TypeExpand|Callback|Foreign|File)\b', line):
        out.append('%sExtraction "%s/extracted.mbt" %s.%s' % (m.group(1), pkg(), m.group(4), m.group(6)))
        continue
    if re.match(r'^\s*(Recursive\s+)?(Separate Extraction|Extraction Library)\b', line):
        out.append('Set Extraction Output Directory "%s".' % pkg())
    out.append(line)
open(os.path.join(d, 'T.v'), 'w').write('\n'.join(out) + '\n')
PY
    code=$?
    [ -f "$dir/T.v" ] || { uskip=$((uskip+1)); echo "SKIP  upstream $name (needs Stdlib, or OCaml custom extractions)"; continue; }
    if ! out=$(cd "$dir" && "$ROCQ" compile -boot -R "$WORK" Corelib -w -all T.v 2>&1); then
      if echo "$out" | grep -q 'MoonBit extraction\|not modular\|Extraction'; then
        utotal=$((utotal+1)); echo "FAIL  upstream $name: extraction"
        echo "$out" | grep -v '^ *$' | head -6 | sed 's/^/      /'
      else
        uskip=$((uskip+1)); echo "SKIP  upstream $name (does not compile here)"
        echo "$out" | grep -v '^ *$' | head -2 | sed 's/^/      /'
      fi
      continue
    fi
    ls "$dir"/p* >/dev/null 2>&1 || { uskip=$((uskip+1)); echo "SKIP  upstream $name (nothing extracted)"; continue; }
    rm -f "$dir"/T.*  "$dir"/.T.aux
    for t in $TARGETS; do
      utotal=$((utotal+1))
      if res=$(cd "$dir" && moon build --target "$t" 2>&1); then
        upass=$((upass+1)); echo "OK    upstream $name ($t)"
        eval "ucnt_$(echo $t | tr - _)=\$((\${ucnt_$(echo $t | tr - _):-0}+1))"
      else
        failures="$failures up.$name.$t"
        echo "FAIL  upstream $name ($t)"
        echo "$res" | grep -A4 '^Error' | head -12 | sed 's/^/      /'
      fi
    done
  done
  echo "upstream: $upass/$utotal compiled ($uskip skipped)"
  for t in $TARGETS; do
    eval "echo \"  $t: \${ucnt_$(echo $t | tr - _):-0} compiled\""
  done
fi
if [ -z "$failures" ]; then
  echo "all OK (work directory: $WORK)"
  exit 0
fi
echo "failures:$failures (work directory: $WORK)"
exit 1
