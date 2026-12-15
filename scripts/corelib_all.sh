#!/bin/sh
# Whole Corelib: compile every .v file of Rocq's theories/Corelib with the
# MoonBit driver (`rocq compile`), with the flags of upstream's dune rules
# (tools/dune_rule_gen/coq_rules.ml, theory Corelib built with (boot)):
#   Init/*.v : rocq c -noinit -boot -R . Corelib -w +default -q
#              -w -deprecated-native-compiler-option -native-compiler off F
#   others   : the same without -noinit (they implicitly depend on
#              Init/Prelude.vo, which the prelude loads)
# and report which files succeed, the first error lines of the others
# (ROCQ_ERR_LINES, default 6) and the time of each file.
#
# Usage: scripts/corelib_all.sh [ROCQ_SOURCES [WORKDIR]]
#   ROCQ_SOURCES  the Rocq source tree (default: .repos/rocq)
#   WORKDIR       scratch directory where theories/Corelib is copied
#                 (default: a fresh temporary directory); the .vo, .glob
#                 and .aux files are written there.
# The driver is built with `moon build --target native --release src/topbin`
# (and the worker process of native_compute, src/nativeworker).
# ROCQ_NATIVE_MODE=debug uses a debug build of the driver instead (cheaper
# to compile: the generated C file is ~1.5 GB, see .github/workflows/pages.yml).
#
# Dependency order. Each invocation is a separate process and, as upstream,
# a library whose .vo file is missing is not found, so the files are
# compiled in a dependency order computed (by the python3 program below,
# a small stand-in for coqdep) from their `Require` sentences:
#   - comments (nested) and string literals are removed, the text is cut
#     into sentences (a `.` followed by a blank), and the sentences of the
#     form `[From P] Require [Import|Export] [-]? Q1 ... Qn.` are kept;
#   - each Qi (a possibly qualified name a.b.c) is resolved as coqdep does
#     under `-R . Corelib`: the logical names Corelib.D1...Dk.F of the files
#     whose last components are a.b.c and, with `From P`, whose first ones
#     are P; when several files match, those of the requiring file's own
#     directory are preferred (e.g. `Require Import Wf` in Init);
#     names that resolve to no Corelib file are ignored;
#   - every file outside Init also depends on Init/Prelude.v;
#   - the order is a topological sort, ties broken by the path, so it is
#     deterministic.
# A failure of a file makes the files that depend on it fail too (their
# .vo dependency is missing); they are reported as failures as well.
set -u
ROOT=$(cd "$(dirname "$0")/.." && pwd)
SRC=${1:-$ROOT/.repos/rocq}
WORK=${2:-$(mktemp -d)}
export PATH="$HOME/.moon/bin:$PATH"
MODE=${ROCQ_NATIVE_MODE:-release}
if [ "$MODE" = release ]; then MFLAG=--release; else MFLAG=; fi
# ROCQ_BIN: another driver to run instead (e.g. an upstream OCaml `rocq`,
# to compare); the MoonBit driver is then not built.
if [ -n "${ROCQ_BIN:-}" ]; then
  ROCQ=$ROCQ_BIN
else
  (cd "$ROOT" && moon build --target native $MFLAG src/topbin src/nativeworker >/dev/null 2>&1) || {
    echo "build failed"; exit 2; }
  ROCQ=$ROOT/_build/native/$MODE/build/src/topbin/topbin.exe
fi
mkdir -p "$WORK"
rm -rf "$WORK/Corelib"
cp -R "$SRC/theories/Corelib" "$WORK/Corelib"
cd "$WORK/Corelib" || exit 2
ORDER=$(python3 -I - <<'EOF'
import os, re, sys

def strip(text):
    # remove nested comments and string literals ("" escapes a quote)
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        if text.startswith("(*", i):
            depth += 1; i += 2
        elif depth and text.startswith("*)", i):
            depth -= 1; i += 2; out.append(" ")
        elif depth:
            i += 1
        elif text[i] == '"':
            i += 1
            while i < n:
                if text[i] == '"':
                    if text.startswith('""', i): i += 2; continue
                    break
                i += 1
            i += 1; out.append(" ")
        else:
            out.append(text[i]); i += 1
    return "".join(out)

files = sorted(os.path.join(d, f)[2:] for d, _, fs in os.walk(".")
               for f in fs if f.endswith(".v"))
logical = {f: ["Corelib"] + f[:-2].split("/") for f in files}
req_re = re.compile(r"^(?:From\s+(\S+)\s+)?Require\s+(?:(?:Import|Export)\s+)?"
                    r"(?:-\s*)?(.*)$", re.S)

def resolve(src, prefix, name):
    comps = name.split(".")
    pre = prefix.split(".") if prefix else []
    cands = [f for f in files
             if logical[f][-len(comps):] == comps
             and logical[f][:len(pre)] == pre
             and len(logical[f]) >= len(pre) + len(comps)]
    same = [f for f in cands if os.path.dirname(f) == os.path.dirname(src)]
    return same or cands

deps = {}
for f in files:
    text = strip(open(f, encoding="utf-8").read())
    ds = set()
    for sent in re.split(r"\.(?=\s|$)", text):
        sent = " ".join(sent.split())
        # drop attributes and Local/Global/#[...] prefixes before Require
        sent = re.sub(r"^(#\[[^\]]*\]\s*)*((Local|Global)\s+)?", "", sent)
        m = req_re.match(sent)
        if not m:
            continue
        # `Import -(notations) M` / `Import (notations) M` filters
        body = re.sub(r"\([^)]*\)", " ", m.group(2))
        for q in body.split():
            ds.update(d for d in resolve(f, m.group(1), q) if d != f)
    if not f.startswith("Init/"):
        ds.add("Init/Prelude.v")
    deps[f] = ds

done, order = set(), []
def visit(f, stack):
    if f in done:
        return
    if f in stack:
        sys.exit("dependency cycle: " + " -> ".join(stack + [f]))
    for d in sorted(deps[f]):
        visit(d, stack + [f])
    done.add(f); order.append(f)
for f in files:
    visit(f, [])
print("\n".join(order))
EOF
) || { echo "dependency computation failed"; exit 2; }
COMMON="-boot -R . Corelib -w +default -q -w -deprecated-native-compiler-option -native-compiler off"
ok=0; ko=0
failed=""
start=$(date +%s)
for f in $ORDER; do
  case $f in Init/*) flags="-noinit $COMMON" ;; *) flags="$COMMON" ;; esac
  t0=$(python3 -c 'import time; print(time.time())')
  # shellcheck disable=SC2086
  out=$("$ROCQ" compile $flags "$f" 2>&1)
  code=$?
  dt=$(python3 -c "import time; print('%.2f' % (time.time() - $t0))")
  if [ $code -eq 0 ]; then
    ok=$((ok+1)); echo "OK    $f ($dt s)"
  else
    ko=$((ko+1)); failed="$failed $f"; echo "FAIL  $f (exit $code, $dt s)"
    echo "$out" | grep -v '^ *$' | head -"${ROCQ_ERR_LINES:-6}" | sed 's/^/      /'
  fi
done
echo "per directory (compiled/total):"
for d in $(echo "$ORDER" | sed 's,/.*,,' | sort -u); do
  total=$(echo "$ORDER" | grep -c "^$d/")
  bad=$(echo "$failed" | tr ' ' '\n' | grep -c "^$d/")
  echo "  $d: $((total - bad))/$total"
done
echo "$ok succeeded, $ko failed in $(( $(date +%s) - start )) s (work directory: $WORK)"
[ $ko -eq 0 ]
