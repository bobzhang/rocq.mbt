#!/usr/bin/env python3
"""Compare the rocq-micromega-plugin package (theories/ and test-suite/)
compiled by upstream Rocq (OCaml, with the oracle plugin on OCAMLPATH) and
by rocq.mbt's topbin, each side in its own copy of the package.

usage: cmp.py [--fresh] [EXTRA .v FILES relative to the package root...]
Outputs under ~/.cache/rocq-mbt/micromega/cmp/work/{up,mbt}; report in
work/report.txt; diffs of messages in work/diffs/.
"""
import os, sys, subprocess, shutil, time, re
H = os.path.expanduser("~")
UROOT = H + "/.cache/rocq-mbt/upstream/_build/install/default"
U = UROOT + "/bin/rocq"
P = "/Users/moon/git/coq.mbt/_build/native/debug/build/src/topbin/topbin.exe"
UENV = dict(os.environ, ROCQLIB=H + "/.cache/rocq-mbt/up_std/coqlib",
            OCAMLPATH=UROOT + "/lib:" + H + "/.cache/rocq-mbt/micromega/oracle/src/_build/install/default/lib")
PENV = dict(os.environ, ROCQLIB=H + "/.cache/rocq-mbt/compcert/port_coqlib")
HEAVY = H + "/.cache/rocq-mbt/heavy"
SRC = H + "/.cache/rocq-mbt/micromega/up"
W = H + "/.cache/rocq-mbt/micromega/cmp/work"
args = sys.argv[1:]
if args and args[0] == "--fresh":
    args = args[1:]
    if os.path.isdir(W):
        shutil.rmtree(W)
os.makedirs(W + "/diffs", exist_ok=True)
EXTRA = os.path.join(os.path.dirname(os.path.abspath(__file__)), "micromega_plugin_extra")
for side in ("up", "mbt"):
    d = os.path.join(W, side)
    if not os.path.isdir(d):
        shutil.copytree(SRC, d, ignore=shutil.ignore_patterns(".git", "*.vo", "*.vos", "*.vok", "*.glob", "_build"))
        # extra tests (not upstream's), compiled after the test-suite
        shutil.copytree(EXTRA, os.path.join(d, "extra"))
# theories, in dependency order (upstream's rocq dep), with dune's
# (rocq.theory (name micromega_plugin)): -R theories micromega_plugin;
# then the test-suite (rocq c witness_tactics.v against the theories,
# which upstream are installed in user-contrib/micromega_plugin).
root = os.path.join(W, "up")
vs = sorted(f for f in os.listdir(root + "/theories") if f.endswith(".v"))
out = subprocess.run([U, "dep", "-sort", "-R", "theories", "micromega_plugin"] + ["theories/" + f for f in vs],
                     cwd=root, capture_output=True, text=True, env=UENV)
order = [f for f in out.stdout.split() if f.endswith(".v")]
assert sorted(order) == sorted("theories/" + f for f in vs), out
jobs = [(".", ["-R", "theories", "micromega_plugin"], f) for f in order]
jobs.append(("test-suite", ["-Q", "../theories", "micromega_plugin"], "witness_tactics.v"))
for f in sorted(os.listdir(EXTRA)):
    if f.endswith(".v"):
        jobs.append(("extra", ["-Q", "../theories", "micromega_plugin"], f))
for f in args:
    jobs.append((os.path.dirname(f) or ".", ["-Q", os.path.relpath("theories", os.path.dirname(f) or "."), "micromega_plugin"], os.path.basename(f)))
rep = open(os.path.join(W, "report.txt"), "w")
n = same = 0; tu = tm = 0.0; bad = []
def mask(s):
    # the machine-wide lock's waiting message (not rocq's output)
    s = "".join(l for l in s.splitlines(True) if not l.startswith("heavy: "))
    # times (none expected here)
    return re.sub(r"\d+\.\d+ secs \([^)]*\)", "TIME", s)
for cwd, a, f in jobs:
    res = {}
    for side, exe, env in (("up", [U], UENV), ("mbt", [HEAVY, P], PENV)):
        d = os.path.join(W, side, cwd)
        t0 = time.time()
        r = subprocess.run(exe + ["compile", "-q"] + a + [f], cwd=d, capture_output=True, text=True, env=env)
        dt = time.time() - t0
        g = os.path.join(d, f[:-2] + ".glob")
        res[side] = (r.returncode, mask(r.stdout + "\n--stderr--\n" + r.stderr).replace(os.path.join(W, side), "ROOT"),
                     open(g, "rb").read() if os.path.exists(g) else None, dt)
    (eu, mu, gu, du), (em, mm, gm, dm) = res["up"], res["mbt"]
    tu += du; tm += dm; n += 1
    ok = eu == em and mu == mm and gu == gm
    same += ok
    name = os.path.normpath(os.path.join(cwd, f))
    if not ok:
        bad.append(name)
        b = name.replace("/", "_")
        open(os.path.join(W, "diffs", b + ".up"), "w").write(mu)
        open(os.path.join(W, "diffs", b + ".mbt"), "w").write(mm)
    rep.write("%s %s exit %d/%d %.1fs/%.1fs msgs %s glob %s\n" % ("OK  " if ok else "DIFF", name, eu, em, du, dm,
              "=" if mu == mm else "DIFF", "=" if gu == gm else ("DIFF" if gu and gm else "MISSING")))
    rep.flush()
print("micromega-plugin: %d files, %d identical, %d different; time up %.0fs, mbt %.0fs" % (n, same, n - same, tu, tm))
for f in bad: print("  DIFF", f)
print(open(os.path.join(W, "report.txt")).read())
