#!/usr/bin/env python3
"""Regression check of Rocq's built-in micromega/zify: Stdlib's
test-suite/micromega/*.v and output/InfoMicromega.v compiled by upstream
Rocq and by rocq.mbt's topbin (debug build), each side in its own copy of
the test-suite, as Stdlib's test-suite Makefile does
(rocq c -q -R prerequisite TestSuite [-test-mode for output/]).
Each file runs twice (the second run reads the persistent caches written
by the first). Compares exit codes and messages; reports in
work_std/report.txt.

usage: cmp_std.py [--fresh] [FILE...]   (FILE relative to test-suite/)
"""
import os, sys, subprocess, shutil, time, re, glob
H = os.path.expanduser("~")
UROOT = H + "/.cache/rocq-mbt/upstream/_build/install/default"
U = UROOT + "/bin/rocq"
P = "/Users/moon/git/coq.mbt/_build/native/debug/build/src/topbin/topbin.exe"
UENV = dict(os.environ, ROCQLIB=H + "/.cache/rocq-mbt/up_std/coqlib", OCAMLPATH=UROOT + "/lib")
PENV = dict(os.environ, ROCQLIB=H + "/.cache/rocq-mbt/compcert/port_coqlib")
HEAVY = H + "/.cache/rocq-mbt/heavy"
SRC = "/Users/moon/git/coq.mbt/.repos/stdlib/test-suite"
W = H + "/.cache/rocq-mbt/micromega/cmp/work_std"
TIMEOUT = int(os.environ.get("TIMEOUT", "900"))
args = sys.argv[1:]
if args and args[0] == "--fresh":
    args = args[1:]
    if os.path.isdir(W):
        shutil.rmtree(W)
os.makedirs(W + "/diffs", exist_ok=True)
for side in ("up", "mbt"):
    d = os.path.join(W, side)
    if not os.path.isdir(d):
        shutil.copytree(SRC, d)
files = args or sorted(os.path.relpath(f, SRC) for f in glob.glob(SRC + "/micromega/*.v")) + ["output/InfoMicromega.v"]
def prog_args(f):
    m = re.search(r"coq-prog-args:\s*\(([^)]*)\)", open(os.path.join(SRC, f)).read())
    return re.findall(r'"([^"]*)"', m.group(1)) if m else []
def mask(s):
    # the machine-wide lock's waiting message (not rocq's output)
    s = "".join(l for l in s.splitlines(True) if not l.startswith("heavy: "))
    s = re.sub(r"Finished transaction in .*", "Finished transaction in TIME", s)
    s = re.sub(r"\d+\.\d+ secs \([^)]*\)", "TIME", s)
    return s
rep = open(os.path.join(W, "report.txt"), "w")
n = same = 0; bad = []
for f in files:
    for run in (1, 2):
        res = {}
        for side, exe, env in (("up", [U], UENV), ("mbt", [HEAVY, P], PENV)):
            d = os.path.join(W, side)
            a = ["c", "-q", "-R", "prerequisite", "TestSuite"] + (["-test-mode"] if f.startswith("output/") else []) + [f] + prog_args(f)
            t0 = time.time()
            cmd = ["perl", "-e", "alarm %d; exec @ARGV" % TIMEOUT] + exe + a
            r = subprocess.run(cmd, cwd=d, capture_output=True, text=True, env=env)
            res[side] = (r.returncode, mask(r.stdout + "\n--stderr--\n" + r.stderr).replace(d, "ROOT"), time.time() - t0)
        (eu, mu, du), (em, mm, dm) = res["up"], res["mbt"]
        n += 1
        ok = eu == em and mu == mm
        same += ok
        name = "%s#%d" % (f, run)
        if not ok:
            bad.append(name)
            b = name.replace("/", "_")
            open(os.path.join(W, "diffs", b + ".up"), "w").write(mu)
            open(os.path.join(W, "diffs", b + ".mbt"), "w").write(mm)
        rep.write("%s %s exit %d/%d %.1fs/%.1fs\n" % ("OK  " if ok else "DIFF", name, eu, em, du, dm))
        rep.flush()
print("stdlib micromega: %d runs, %d identical, %d different" % (n, same, n - same))
for f in bad: print("  DIFF", f)
