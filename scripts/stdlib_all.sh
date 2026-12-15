#!/bin/sh
# Whole Stdlib: compile every .v file of the Rocq standard library
# (https://github.com/rocq-prover/stdlib, theories/) with the MoonBit
# driver, in a dependency order, against a Corelib compiled by
# scripts/corelib_all.sh, with the flags of its dune file and _CoqProject:
#   rocq c -coqlib WORKDIR/coqlib -R . Stdlib -q -w -non-boolean-if
#          -w -deprecated-native-compiler-option -native-compiler off F
# Each file runs with a time limit (ROCQ_FILE_TIMEOUT seconds, default
# 600); the time of each file is reported, and the slowest ones at the end.
#
# Usage: scripts/stdlib_all.sh [STDLIB_SOURCES [WORKDIR [ROCQ_SOURCES]]]
#   STDLIB_SOURCES  the stdlib checkout (default: .repos/stdlib)
#   WORKDIR         scratch directory (default: a fresh temporary one):
#                   WORKDIR/Corelib (compiled first if missing),
#                   WORKDIR/coqlib (the -coqlib, theories -> Corelib) and
#                   WORKDIR/Stdlib (a copy of theories/, with the .vo files)
#   ROCQ_SOURCES    the Rocq sources for Corelib (default: .repos/rocq)
# The dependency order is computed as in scripts/corelib_all.sh (a small
# stand-in for coqdep resolving `[From P] Require Q` under -R . Stdlib;
# names outside Stdlib, e.g. Corelib ones, are ignored). A file whose
# dependency failed fails as well (its .vo is missing).
set -u
ROOT=$(cd "$(dirname "$0")/.." && pwd)
STD=${1:-$ROOT/.repos/stdlib}
W0=${2:-$(mktemp -d)}
WORK=$(mkdir -p "$W0" && cd "$W0" && pwd)
SRC=${3:-$ROOT/.repos/rocq}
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
if [ ! -f "$WORK/Corelib/Init/Prelude.vo" ]; then
  sh "$ROOT/scripts/corelib_all.sh" "$SRC" "$WORK" >"$WORK/corelib.log" 2>&1 || {
    echo "Corelib failed (see $WORK/corelib.log)"; exit 2; }
fi
mkdir -p "$WORK/coqlib/user-contrib" "$WORK/rocq-runtime/plugins"
ln -sfn "$WORK/Corelib" "$WORK/coqlib/theories"
rm -rf "$WORK/Stdlib"
cp -R "$STD/theories" "$WORK/Stdlib"
cd "$WORK/Stdlib" || exit 2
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
logical = {f: ["Stdlib"] + f[:-2].split("/") for f in files}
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
ROCQ="$ROCQ" WORK="$WORK" ORDER="$ORDER" python3 -I - <<'EOF'
import os, subprocess, time
rocq, work = os.environ["ROCQ"], os.environ["WORK"]
order = os.environ["ORDER"].split()
limit = float(os.environ.get("ROCQ_FILE_TIMEOUT", "600"))
nerr = int(os.environ.get("ROCQ_ERR_LINES", "6"))
flags = ["-coqlib", work + "/coqlib", "-R", ".", "Stdlib", "-q",
         "-w", "-non-boolean-if", "-w", "-deprecated-native-compiler-option",
         "-native-compiler", "off"]
ok, failed, times = 0, [], []
start = time.time()
for f in order:
    t0 = time.time()
    try:
        p = subprocess.run([rocq, "c"] + flags + [f], capture_output=True,
                           text=True, errors="replace", timeout=limit)
        code, out = p.returncode, p.stdout + p.stderr
    except subprocess.TimeoutExpired:
        code, out = "timeout", ""
    dt = time.time() - t0
    times.append((dt, f))
    if code == 0:
        ok += 1
        print("OK    %s (%.2f s)" % (f, dt), flush=True)
    else:
        failed.append(f)
        print("FAIL  %s (exit %s, %.2f s)" % (f, code, dt), flush=True)
        for l in [l for l in out.splitlines() if l.strip()][:nerr]:
            print("      " + l)
print("per directory (compiled/total):")
for d in sorted({f.split("/")[0] for f in order}):
    tot = [f for f in order if f.split("/")[0] == d]
    bad = [f for f in failed if f.split("/")[0] == d]
    print("  %s: %d/%d" % (d, len(tot) - len(bad), len(tot)))
print("slowest files:")
for dt, f in sorted(times, reverse=True)[:10]:
    print("  %7.2f s  %s" % (dt, f))
print("%d succeeded, %d failed in %d s (work directory: %s)"
      % (ok, len(failed), time.time() - start, work))
raise SystemExit(1 if failed else 0)
EOF
