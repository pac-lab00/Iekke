#! /usr/bin/python3
# Regression test for deagle_blind.py's process handling. No real analysis is
# run: a fake iekke_exe stands in for the tool, starts a child the way the tool
# starts external glucose, and either hangs or prints a verdict.
#
#   python3 deagle_blind_test.py [path/to/deagle_blind.py]
#
# Exit 0 if every check passes, 1 otherwise.
#
# Case "hang": every bound times out. Nothing the wrapper started may still be
# running once it has exited. Before the fix a timeout killed only /bin/sh, so
# the tool and its solver kept running into the next bound and past the end.
# Case "fail": a verdict on the last line still reaches the wrapper's output.
# Case "term": a SIGTERM to the wrapper mid-bound must also end that bound.
# Case "model": the --32/--64 BenchExec passes as the third argument reaches
# the tool. Before the fix it was dropped, so every task ran in the host's
# default data model (ILP32) whatever its yml said.
# Case "memory": a bound that outgrows the run's memory is stopped on its own,
# and the SUCCESSFUL an earlier bound found is still reported. Before the fix
# the bound grew until the run's limit killed the whole run from outside,
# taking that answer with it.
# Case "flags": no bound passes --thread-symmetry (measured slowdown), and
# --dynamic-array-bound min(max(unwind, 4), 64) for every property but memory
# safety, where an array cut to K elements would hide an out-of-bounds access;
# a bound with 7 or more rounds passes --por, any other --no-por; every call
# passes --malloc-may-fail --malloc-fail-null (SV-COMP conventions since 2026:
# allocation may fail).
# Case "suggest": the per-loop limits from --unwind-suggest reach the tool as
# --unwindset (a loop without a suggestion at 3), a FAILED from that step is
# reported, and so is a SUCCESSFUL from it, as a bounded answer: with every
# other bound giving no verdict the answer must be SUCCESSFUL.
# Case "stop": the search ends at DEAGLE_STOP seconds, cutting the running
# bound; the rest of the budget goes to the proof runs, and a bounded
# SUCCESSFUL is never the answer.
# Case "stop unsafe": no bound ends safe. The stop rule still fires (the proofs
# get the time), but its log line must not claim a safe answer is held, and
# the answer must not be TRUE. Before the fix the line read "a safe answer is
# held" (ctrace-test, 2026-12-09) although every bound had no verdict.
# Case "stop cut": a bound running at DEAGLE_STOP may go on until
# DEAGLE_STOP_CUT, and is cut there.
# Case "flags" also checks that a bound with the same unwinding as an earlier
# safe one checks only what runs after that one's rounds (LAZYPO_CHECK_AFTER).
# Case "official": the output read the way SV-COMP's tool-info module reads
# it (TRUE if "SUCCESSFUL" is on any line, else FALSE if "FAILED" is) must
# give the wrapper's answer: a bug found after a safe bound is FALSE, and an
# answer of UNKNOWN is not TRUE.
# Case "bounds": memory safety runs with --bounds-check, and a FAILURE of an
# array bound alone is read by the tool-info module as false(valid-deref).
# Before the fix no bound was checked (pthread-array-bounds/global-histogram
# answered TRUE), and the module would have read the failure as
# false(unreach-call).
# Case "guard": with DEAGLE_GUARD set (and with no answer at all, before
# the UNKNOWN), a SUCCESSFUL from the bounds is checked
# by running the program natively with the sanitizer of the property: a
# signed overflow after 10^8 loop steps, out of reach of the bounds, turns
# the answer into FAILED, with a line the tool-info module reads as
# false(no-overflow) ("overflow." and "FAILURE").
# Case "proof": a TRUE needs a proof run (SV-COMP 2027 chairs: no TRUE from
# a bound that just found no error). A SUCCESSFUL of the bug search is never
# reported; a proof run's SUCCESSFUL is, unless a loop was cut (unwinding
# assertion failed: next unwind), the points-to sets of shared pointers did
# not converge, or the round count hit its cap; a violation in a proof run is
# not reported; a data-race task is proved with the round-robin encoding at
# the static round bound plus two, without partial-order reduction, and gets
# no proof when that bound is at its cap.
# Case "buffer": a wrapper killed from outside still leaves its "try" lines
# in the log. Before the fix they sat in a block buffer and were lost.
import os
import re
import signal
import subprocess
import sys
import tempfile
import time

WRAPPER = os.path.abspath(sys.argv[1] if len(sys.argv) > 1 else
                          os.path.join(os.path.dirname(__file__), "deagle_blind.py"))

FAKE_TOOL = r'''#! /usr/bin/env python3
import os, subprocess, sys, time
here = os.path.dirname(os.path.abspath(__file__))
mode = open(os.path.join(here, "mode")).read().strip()
if "--static-race-check" in sys.argv:              # the race-freedom check
    print("STATIC RACE CHECK: " + ("RACE-FREE" if mode == "race_static"
                                   else "UNKNOWN (fake)"))
    sys.exit(0)
with open(os.path.join(here, "args"), "a") as f:
    f.write(" ".join(sys.argv[1:])
            + (" CHECK_AFTER=" + os.environ["LAZYPO_CHECK_AFTER"]
               if "LAZYPO_CHECK_AFTER" in os.environ else "") + "\n")
calls = len([l for l in open(os.path.join(here, "args")).read().splitlines()
             if "--unwind-suggest" not in l])          # bounds, not the limit request
def loop_unwind(loop):
    """the unwinding the tool would apply to loop"""
    if "--unwindset" in sys.argv:
        for entry in sys.argv[sys.argv.index("--unwindset") + 1].split(","):
            if entry.startswith(loop + ":"):
                return int(entry.split(":")[1])
    return int(sys.argv[sys.argv.index("--unwind") + 1])
if os.environ.get("LAZYPO_ROUND_BOUND") == "only" and mode == "proof_race_late" \
        and loop_unwind("main.0") < 4:
    # the loop that creates the threads is cut: no threads, so no bound printed
    print("[main.unwind.0] line 9 unwinding assertion loop 0: FAILURE\nVERIFICATION FAILED")
    sys.exit(0)
if os.environ.get("LAZYPO_ROUND_BOUND") == "only":   # the race proof's round bound
    print("Round bound (static): count=9 path=5"
          + (" (at max rounds)" if mode == "proof_race_cap" else "") + " max=64 rounds=1")
    sys.exit(0)
if "--unwinding-assertions" in sys.argv and mode == "proof_hog":
    with open(os.path.join(here, "pids"), "a") as f:   # a proof run that grows
        f.write("%d\n" % os.getpid())
    held = []
    for mb in range(50, 1250, 50):
        held.append(b"\x01" * (50 << 20))
        with open(os.path.join(here, "peak"), "w") as f:
            f.write(str(mb))
        time.sleep(0.2)
    time.sleep(120)
if "--unwinding-assertions" in sys.argv:              # a proof run
    unwind = loop_unwind("main.0")
    if "--infer-rounds" in sys.argv and mode != "proof_cap":
        print("Infer rounds: static round bound 5")
    cut = "[main.unwind.0] line 5 unwinding assertion loop 0: FAILURE"
    # the race proof runs with the bound the wrapper computed: round-robin
    # (--rounds N) or, in the combined strategy, the round clock
    # (--round-clock N); the plain memory-model proof (no bound, or
    # --round-clock auto) does not apply here
    race_proof = ("--rounds" in sys.argv and "--infer-rounds" not in sys.argv) or \
        ("--round-clock" in sys.argv and
         sys.argv[sys.argv.index("--round-clock") + 1] != "auto")
    if mode in ("proof_race_cap", "proof_race_late") and "--cbmc-memory-model" in sys.argv \
            and not race_proof:
        print(cut + "\nVERIFICATION FAILED")
    elif mode in ("proof_ok", "proof_race_cap", "proof_race_late"):
        print("VERIFICATION SUCCESSFUL")
    elif mode == "proof_deep":                         # loops need unwind 8
        print(cut if unwind < 8 else "", "VERIFICATION " + ("FAILED" if unwind < 8 else "SUCCESSFUL"), sep="\n")
    elif mode == "proof_ptr":
        print("pointer handling for concurrency is unsound\n"
              "points-to sets of shared pointers did not converge in 8 symex passes\n"
              "VERIFICATION SUCCESSFUL")
    elif mode == "proof_ptr_conv":
        print("points-to sets of shared pointers converged after 2 seeded symex pass(es)\n"
              "VERIFICATION SUCCESSFUL")
    elif mode == "proof_cap" and "--cbmc-memory-model" in sys.argv:
        print(cut + "\nVERIFICATION FAILED")   # only the round-robin proof applies
    elif mode == "proof_cap":
        print(("Infer rounds: static round bound 64 (the --max-rounds cap)\n" if "--infer-rounds" in sys.argv else "")
              + "VERIFICATION SUCCESSFUL")
    elif mode == "proof_recursion":                    # recursion not fully unrolled
        print("[f.recursion] line 5 recursion unwinding assertion: FAILURE\nVERIFICATION FAILED")
    elif mode == "proof_bug":
        print("[main.assertion.1] line 7 assertion: FAILURE\nVERIFICATION FAILED")
    else:
        print(cut + "\nVERIFICATION FAILED")
    sys.exit(0)
if mode.startswith("proof"):                           # the bug search finds nothing
    print("VERIFICATION SUCCESSFUL")
    sys.exit(0)
if mode == "safe":
    print("VERIFICATION SUCCESSFUL")
    sys.exit(0)
if mode == "nothing":
    sys.exit(0)
if mode == "slow_nothing":                 # every bound: no verdict after 1 s
    time.sleep(1)
    sys.exit(0)
if mode == "late_bug":
    # no verdict for the reduced program, safe at the first bound, the bug at the second
    if "--unwind-suggest" in sys.argv or calls == 1:
        sys.exit(0)
    print("VERIFICATION SUCCESSFUL" if calls == 2 else "VERIFICATION FAILED")
    sys.exit(0 if calls == 2 else 10)
if mode == "safe_then_nothing":
    # safe only for the reduced program (never reported), no verdict otherwise
    if calls == 1:
        print("VERIFICATION SUCCESSFUL")
    sys.exit(0)
if mode == "stop":
    if "--unwind-suggest" in sys.argv or calls == 1:
        sys.exit(0)                        # no limits suggested; reduced program: no verdict
    if calls == 2:                         # the first bound of the schedule
        print("VERIFICATION SUCCESSFUL")
        sys.exit(0)
    with open(os.path.join(here, "pids"), "a") as f:
        f.write("%d\n" % os.getpid())
    time.sleep(120)
if mode.startswith("suggest"):
    if "--unwind-suggest" in sys.argv:
        print("Loop main.0:\n  file prog.c line 5\nSuggested unwind limit: 21")
        print("Loop main.1:\n  file prog.c line 9\nNo suggested unwind limit")
    elif "--unwindset" in sys.argv:
        print("VERIFICATION " + ("FAILED" if mode == "suggest_fail" else "SUCCESSFUL"))
    sys.exit(0)
if mode == "hog":
    # The first bound is the reduced program, whose SUCCESSFUL is never kept;
    # the second is the first bound of the schedule.
    if calls <= 2:
        print("VERIFICATION SUCCESSFUL")
        sys.exit(0)
    with open(os.path.join(here, "pids"), "a") as f:
        f.write("%d\n" % os.getpid())
    held = []
    for mb in range(50, 1250, 50):        # 1.2 GB, touched, in 50 MB steps
        held.append(b"\x01" * (50 << 20))
        with open(os.path.join(here, "peak"), "w") as f:
            f.write(str(mb))
        time.sleep(0.2)
    time.sleep(120)
solver = subprocess.Popen([sys.executable, "-c", "import time; time.sleep(120)"])
with open(os.path.join(here, "pids"), "a") as f:
    f.write("%d\n%d\n" % (os.getpid(), solver.pid))
if mode == "bounds_fail":
    solver.kill(); solver.wait()
    print("[main.array_bounds.2] line 5 array 'a' upper bound in a[i]: FAILURE")
    print("VERIFICATION FAILED")
    sys.exit(10)
if mode == "fail":
    solver.kill(); solver.wait()
    print("VERIFICATION FAILED")
    sys.exit(10)
time.sleep(120)
'''


def alive(pid):
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return False
    # A zombie still answers kill(0); it is not running.
    try:
        with open("/proc/%d/stat" % pid) as f:
            return f.read().split(")")[-1].split()[0] != "Z"
    except FileNotFoundError:
        return True


def run(mode, budget, term_after=None, extra=(), env_extra=None,
        kill_after=None, prop="no-data-race.prp"):
    d = tempfile.mkdtemp(prefix="deagle_blind_test_")
    tool = os.path.join(d, "iekke_exe")
    with open(tool, "w") as f:
        f.write(FAKE_TOOL)
    os.chmod(tool, 0o755)
    with open(os.path.join(d, "mode"), "w") as f:
        f.write(mode)
    env = dict(os.environ, DEAGLE_BUDGET=str(budget), **(env_extra or {}))
    log = open(os.path.join(d, "wrapper.log"), "w")
    w = subprocess.Popen([sys.executable, WRAPPER, prop, "prog.c"]
                         + list(extra),
                         cwd=d, env=env, stdout=log,
                         stderr=subprocess.STDOUT, text=True)
    if term_after is not None:
        time.sleep(term_after)
        w.send_signal(signal.SIGTERM)
    if kill_after is not None:
        time.sleep(kill_after)
        w.kill()
    w.wait(timeout=budget + 30)
    log.close()
    out = open(os.path.join(d, "wrapper.log")).read()
    time.sleep(0.5)
    pids = [int(p) for p in open(os.path.join(d, "pids")).read().split()] \
        if os.path.exists(os.path.join(d, "pids")) else []
    survivors = [p for p in pids if alive(p)]
    for p in survivors:               # clean up by exact PID
        try:
            os.kill(p, signal.SIGKILL)
        except ProcessLookupError:
            pass
    args = open(os.path.join(d, "args")).read().splitlines() \
        if os.path.exists(os.path.join(d, "args")) else []
    run.args = args
    run.peak = int(open(os.path.join(d, "peak")).read()) \
        if os.path.exists(os.path.join(d, "peak")) else 0
    return out, pids, survivors


ok = True

out, pids, survivors = run("hang", 8)
if not pids:
    print("FAIL hang: the fake tool never ran (no pids recorded)")
    ok = False
elif survivors:
    print("FAIL hang: %d of %d processes outlived the wrapper: %s"
          % (len(survivors), len(pids), survivors))
    ok = False
elif out.strip().splitlines()[-1] != "UNKNOWN":
    print("FAIL hang: expected UNKNOWN, got %r" % out.strip().splitlines()[-1])
    ok = False
else:
    print("ok   hang: %d processes started over %d bounds, none survived"
          % (len(pids), len(pids) // 2))

out, pids, survivors = run("fail", 30)
last = out.strip().splitlines()[-1] if out.strip() else ""
if not pids:
    print("FAIL fail: the fake tool never ran")
    ok = False
elif last != "FAILED" or survivors:
    print("FAIL fail: last line %r, survivors %s" % (last, survivors))
    ok = False
else:
    print("ok   fail: verdict FAILED reported, nothing left running")

out, pids, survivors = run("hang", 60, term_after=2)
if not pids:
    print("FAIL term: the fake tool never ran")
    ok = False
elif survivors:
    print("FAIL term: %d of %d processes outlived a SIGTERM to the wrapper: %s"
          % (len(survivors), len(pids), survivors))
    ok = False
else:
    print("ok   term: SIGTERM to the wrapper took its bound down with it")

for model in ("--32", "--64"):
    out, pids, survivors = run("fail", 30, extra=(model,))
    if not run.args:
        print("FAIL model %s: the fake tool never ran" % model)
        ok = False
    elif any(model not in a.split() for a in run.args):
        print("FAIL model %s: the tool was called without it: %r"
              % (model, run.args[0]))
        ok = False
    else:
        print("ok   model %s: reached the tool on all %d calls"
              % (model, len(run.args)))

out, pids, survivors = run("hog", 30, env_extra={"DEAGLE_MEMLIMIT": str(600 << 20)})
last = out.strip().splitlines()[-1] if out.strip() else ""
if len(run.args) < 2:
    print("FAIL memory: the growing bound never ran")
    ok = False
elif run.peak >= 600 or last != "UNKNOWN" or survivors:
    print("FAIL memory: bound reached %d MB of a 600 MB limit, last line %r, "
          "survivors %s" % (run.peak, last, survivors))
    ok = False
else:
    print("ok   memory: bound stopped at %d MB of 600, nothing left running"
          % run.peak)

for prop in ("no-data-race.prp", "valid-memsafety.prp"):
    out, pids, survivors = run("safe", 10, prop=prop)
    bad = []
    for a in run.args:
        if "--unwind-suggest" in a or "--unwinding-assertions" in a:
            continue
        w = a.split()
        unwind = int(w[w.index("--unwind") + 1])
        want = [] if prop == "valid-memsafety.prp" else \
            ["--dynamic-array-bound", str(min(max(unwind, 4), 64))]
        got = w[w.index("--dynamic-array-bound"):][:2] \
            if "--dynamic-array-bound" in w else []
        rounds = int(w[w.index("--rounds") + 1])
        # 7 = deagle_blind.POR_MIN_ROUNDS
        por, other = ("--por", "--no-por") if rounds >= 7 else ("--no-por", "--por")
        if prop == "valid-memsafety.prp" and "--bounds-check" not in w:
            bad.append(a)
        if (got != want or "--thread-symmetry" in a or "--array-rf-bytes" not in a
                or por not in w or other in w
                or "--malloc-may-fail" not in w or "--malloc-fail-null" not in w):
            bad.append(a)
    ladder = [(int(a.split()[a.split().index("--unwind") + 1]), int(a.split()[a.split().index("--rounds") + 1]))
              for a in run.args if "--unwind-suggest" not in a and "--unwindset" not in a and "--symmetric-instance" not in a
              and "--unwinding-assertions" not in a]
    if ladder[:5] != [(2, 2), (3, 4), (4, 3), (8, 3), (8, 4)]:
        bad.append("ladder starts %s" % ladder[:5])
    # after (8, 3) is safe, (8, 4) checks only what runs after round 3; the
    # first bound of each unwinding checks everything
    plain = [a for a in run.args if "--unwind-suggest" not in a and "--unwindset" not in a
             and "--symmetric-instance" not in a and "--unwinding-assertions" not in a]
    if (len(plain) < 5 or "CHECK_AFTER=3" not in plain[4].split()
            or any("CHECK_AFTER" in a for a in plain[:4])):
        bad.append("check after: %r" % [a.split()[-1] for a in plain[:5]])
    if len(run.args) < 10:
        print("FAIL flags %s: only %d bounds ran" % (prop, len(run.args)))
        ok = False
    elif bad:
        print("FAIL flags %s: %d of %d calls wrong, first %r"
              % (prop, len(bad), len(run.args), bad[0]))
        ok = False
    else:
        print("ok   flags %s: right on all %d calls" % (prop, len(run.args)))

out, pids, survivors = run("suggest_fail", 20)
last = out.strip().splitlines()[-1] if out.strip() else ""
sets = [a for a in run.args if "--unwindset" in a]
if last != "FAILED" or not sets or "--unwindset main.0:21,main.1:3" not in sets[0]:
    print("FAIL suggest: last line %r, unwindset calls %r" % (last, sets[:1]))
    ok = False
else:
    print("ok   suggest: per-loop limits reached the tool, its FAILED reported")
out, pids, survivors = run("suggest_safe", 20)
last = out.strip().splitlines()[-1] if out.strip() else ""
if not any("--unwindset" in a for a in run.args):
    print("FAIL suggest: the suggested limits never reached the tool")
    ok = False
elif last != "UNKNOWN":
    print("FAIL suggest: a bounded SUCCESSFUL from the suggested limits was reported (%r)" % last)
    ok = False
else:
    print("ok   suggest: its bounded SUCCESSFUL is not an answer")

t0 = time.time()
out, pids, survivors = run("stop", 60, env_extra={"DEAGLE_STOP": "5",
                                                    "DEAGLE_STOP_CUT": "5"})
took = time.time() - t0
last = out.strip().splitlines()[-1] if out.strip() else ""
if last != "UNKNOWN" or took > 20 or survivors or "stop rule" not in out:
    print("FAIL stop: last line %r after %.0fs, survivors %s" % (last, took, survivors))
    ok = False
else:
    print("ok   stop: search ended after %.0fs of a 60s budget, nothing left running" % took)

t0 = time.time()
out, pids, survivors = run("stop", 60, env_extra={"DEAGLE_STOP": "5",
                                                    "DEAGLE_STOP_CUT": "15"})
took = time.time() - t0
if not 14 <= took <= 30 or survivors or "stop rule" not in out:
    print("FAIL stop cut: search ended after %.0fs (want about 15), survivors %s"
          % (took, survivors))
    ok = False
else:
    print("ok   stop cut: the running bound went on to %.0fs" % took)

t0 = time.time()
out, pids, survivors = run("slow_nothing", 60, env_extra={"DEAGLE_STOP": "3",
                                                          "DEAGLE_STOP_CUT": "3"})
lines = out.strip().splitlines()
stop_lines = [l for l in lines if l.startswith("stop rule:")]
if (not stop_lines or "safe answer is held" in out
        or "no bound ended safe" not in stop_lines[0]
        or any("SUCCESSFUL" in l for l in lines) or lines[-1] != "UNKNOWN"):
    print("FAIL stop unsafe: stop line %r, last line %r" % (stop_lines, lines[-1:]))
    ok = False
else:
    print("ok   stop unsafe: %r, answer UNKNOWN" % stop_lines[0])

def official(out, rc):
    """benchexec/tools/iekke.py determine_result, as SV-COMP runs it"""
    if any("SUCCESSFUL" in l for l in out.splitlines()):
        return "true"
    if any("FAILED" in l for l in out.splitlines()):
        return "false"
    return "unknown" if rc == 1 else "error"

for mode, want in (("late_bug", "false"), ("safe_then_nothing", "unknown")):
    d = tempfile.mkdtemp(prefix="deagle_blind_test_")
    with open(os.path.join(d, "iekke_exe"), "w") as f:
        f.write(FAKE_TOOL)
    os.chmod(os.path.join(d, "iekke_exe"), 0o755)
    with open(os.path.join(d, "mode"), "w") as f:
        f.write(mode)
    p = subprocess.run([sys.executable, WRAPPER, "no-data-race.prp", "prog.c"], cwd=d,
                       env=dict(os.environ, DEAGLE_BUDGET="20"), capture_output=True, text=True)
    got = official(p.stdout + p.stderr, p.returncode)
    if got != want:
        print("FAIL official %s: SV-COMP would read %r, the answer is %r" % (mode, got, want))
        ok = False
    else:
        print("ok   official %s: read as %r" % (mode, got))

def official_property(out):
    """the per-line loop of determine_result for a FALSE answer"""
    status = "false(unreach-call)"
    for l in out.splitlines():
        if "nodatarace.assertion." in l and "FAILURE" in l:
            status = "false(no-data-race)"
        if ("alloc.assertion." in l or "pointer_dereference." in l) and "FAILURE" in l:
            status = "false(valid-deref)"
        if "memory-leak." in l and "FAILURE" in l:
            status = "false(valid-memtrack)"
    return status

# Case "race": a FAILED for no-data-race is read as false(no-data-race), not
# false(unreach-call) (none of 231 such answers was validated in the 2027
# pre-run).
out, pids, survivors = run("fail", 30)
got = official(out, 0), official_property(out)
if got != ("false", "false(no-data-race)"):
    print("FAIL race: SV-COMP would read %r" % (got,))
    ok = False
else:
    print("ok   race: a data race is read as false(no-data-race)")

out, pids, survivors = run("bounds_fail", 30, prop="valid-memsafety.prp")
got = official(out, 0), official_property(out)
if got != ("false", "false(valid-deref)"):
    print("FAIL bounds: SV-COMP would read %r" % (got,))
    ok = False
else:
    print("ok   bounds: an array bound failure is read as false(valid-deref)")

GUARD_PROG = """extern int __VERIFIER_nondet_int(void);
extern void abort(void);
int main(void)
{
  int n = __VERIFIER_nondet_int(), s = 0;
  if(n < 0) abort();
  for(int i = 0; i < 100000000; i++)
    s = s + n;
  return s;
}
"""
d = tempfile.mkdtemp(prefix="deagle_blind_test_")
with open(os.path.join(d, "iekke_exe"), "w") as f:
    f.write(FAKE_TOOL)
os.chmod(os.path.join(d, "iekke_exe"), 0o755)
with open(os.path.join(d, "mode"), "w") as f:
    f.write("safe")
with open(os.path.join(d, "prog.c"), "w") as f:
    f.write(GUARD_PROG)
p = subprocess.run([sys.executable, WRAPPER, "no-overflow.prp", "prog.c", "--32"], cwd=d,
                   env=dict(os.environ, DEAGLE_BUDGET="200", DEAGLE_STOP="5",
                            DEAGLE_GUARD="60"),
                   capture_output=True, text=True)
lines = p.stdout.strip().splitlines()
read_as_overflow = any("overflow." in l and "FAILURE" in l for l in lines)
if not lines or lines[-1] != "FAILED" or "concrete run:" not in p.stdout or not read_as_overflow:
    print("FAIL guard: last line %r, concrete run %s, read as overflow %s"
          % (lines[-1] if lines else "", "concrete run:" in p.stdout, read_as_overflow))
    ok = False
else:
    print("ok   guard: a deep overflow found by a native run turns SUCCESSFUL into FAILED")

# the same program, and no answer from any bound: the guard runs before the
# UNKNOWN too, in the time kept for it
with open(os.path.join(d, "mode"), "w") as f:
    f.write("nothing")
os.remove(os.path.join(d, "args")) if os.path.exists(os.path.join(d, "args")) else None
p = subprocess.run([sys.executable, WRAPPER, "no-overflow.prp", "prog.c", "--32"], cwd=d,
                   env=dict(os.environ, DEAGLE_BUDGET="200", DEAGLE_GUARD="60"),
                   capture_output=True, text=True)
lines = p.stdout.strip().splitlines()
if not lines or lines[-1] != "FAILED" or "concrete run:" not in p.stdout:
    print("FAIL guard unknown: last line %r" % (lines[-1] if lines else ""))
    ok = False
else:
    print("ok   guard unknown: the native run also replaces an UNKNOWN")

out, pids, survivors = run("hang", 60, kill_after=2)
if not pids:
    print("FAIL buffer: the fake tool never ran")
    ok = False
elif "try unwind=" not in out:
    print("FAIL buffer: the killed wrapper left no 'try' line in its log")
    ok = False
else:
    print("ok   buffer: the killed wrapper's log still shows its bound")

# Case "shorter": a data race found at more than 2 rounds is looked for again
# at 2 rounds for a short while, and the witness of that run is kept when it
# finds one (a shorter path, which a validator follows in its 90 s: Dartagnan
# confirmed pthread-divine/one_time_barrier_3t only with the race found at 2
# rounds); for unreach-call the witness found first is kept (the shorter one
# lost goblint 28-race_reach_77-tricky_address4_racing).
SHORTER_TOOL = r"""#!/usr/bin/env python3
import os, sys
a = sys.argv
if "--unwind-suggest" in a:
    sys.exit(0)
rounds = int(a[a.index("--rounds") + 1])
wit = a[a.index("--yaml-witness") + 1] if "--yaml-witness" in a else None
if rounds == 4:
    open("long_done", "w").close()
    if wit:
        open(wit, "w").write("- segment: [long]\n")
    print("VERIFICATION FAILED")
elif rounds == 2 and os.path.exists("long_done"):
    if wit:
        open(wit, "w").write("- segment: [short]\n")
    print("VERIFICATION FAILED")
else:
    print("VERIFICATION INCONCLUSIVE")
"""
for prop, want in (("no-data-race", "short"), ("unreach-call", "long")):
    d = tempfile.mkdtemp(prefix="deagle_blind_test_")
    with open(os.path.join(d, "iekke_exe"), "w") as f:
        f.write(SHORTER_TOOL)
    os.chmod(os.path.join(d, "iekke_exe"), 0o755)
    with open(os.path.join(d, "prog.c"), "w") as f:
        f.write("int main(void) { return 0; }\n")
    with open(os.path.join(d, prop + ".prp"), "w") as f:
        f.write("CHECK( init(main()), LTL(G ! x) )\n")
    p = subprocess.run([sys.executable, WRAPPER, prop + ".prp", "prog.c"], cwd=d,
                       env=dict(os.environ, DEAGLE_BUDGET="60"), capture_output=True, text=True)
    try:
        witness = open(os.path.join(d, "witness.yml")).read()
    except OSError:
        witness = ""
    if p.stdout.rstrip().splitlines()[-1:] != ["FAILED"] or "[%s]" % want not in witness:
        print("FAIL shorter %s: last line %r, witness content %r, want [%s]"
              % (prop, p.stdout.rstrip().splitlines()[-1:], witness[-60:], want))
        ok = False
    else:
        print("ok   shorter %s: FAILED with the %s witness" % (prop, want))

for mode, prop, env, want in (
        ("proof_ok", "unreach-call.prp", {}, "true"),
        ("proof_deep", "unreach-call.prp", {}, "true"),
        ("proof_ok", "no-data-race.prp", {}, "true"),
        ("proof_race_cap", "no-data-race.prp", {}, "unknown"),
        ("proof_race_late", "no-data-race.prp", {}, "true"),
        ("safe", "unreach-call.prp", {}, "unknown"),
        ("proof_ptr", "unreach-call.prp", {}, "unknown"),
        ("proof_ptr_conv", "unreach-call.prp", {}, "true"),
        ("proof_cap", "unreach-call.prp", {}, "unknown"),
        # a violation in a proof run without rounds is a bug (FALSE); in a
        # round-robin proof run (races) it gives no answer
        ("proof_bug", "unreach-call.prp", {}, "false"),
        ("proof_bug", "no-data-race.prp", {}, "unknown"),
        # a recursion cut by the unwinding is not a bug (libvsync hmcslock)
        ("proof_recursion", "unreach-call.prp", {}, "unknown"),
        ("proof_ok", "valid-memsafety.prp", {}, "true"),
        ("race_static", "no-data-race.prp", {}, "true"),
        ("race_static", "unreach-call.prp", {}, "unknown")):
    out, pids, survivors = run(mode, 30, prop=prop,
                               env_extra=dict(env, DEAGLE_STOP="2", DEAGLE_GUARD="0"))
    proofs = [a for a in run.args if "--unwinding-assertions" in a
              and "--rounds 1 --no-por" not in a]   # not the round-bound query
    got = official(out, 0 if out.strip().endswith("SUCCESSFUL") else 1)
    # the unwinding of main.0 in each proof run (--unwindset over --unwind)
    unwinds = [int(re.search(r"main\.0:(\d+)", a).group(1))
               if re.search(r"main\.0:(\d+)", a)
               else int(a.split()[a.split().index("--unwind") + 1]) for a in proofs]
    bad = got != want
    # races: the encoding of all interleavings first, then round-robin proofs
    # at the round count that covers every schedule
    rr = [a for a in proofs if "--cbmc-memory-model" not in a.split()]
    if prop == "no-data-race.prp" and (
            any("--rounds 7 --no-por" not in a for a in rr)
            or (mode in ("proof_race_cap", "race_static") and rr)
            or (proofs and mode != "race_static"
                and "--cbmc-memory-model" not in proofs[0].split())):
        bad = True
    # only the loop that was cut is unwound further, one iteration at a time,
    # and every other loop stays at the start
    if mode == "proof_deep" and (
            unwinds[:6] != [2, 4, 5, 6, 7, 8]
            or any(a.split()[a.split().index("--unwind") + 1] != "2" for a in proofs)
            or any(re.search(r"--unwindset (?!main\.0:\d+ )", a) for a in proofs)):
        bad = True
    if any("--allow-pointer-unsoundness" not in a.split() for a in proofs):
        bad = True
    # a proof run without rounds uses CBMC's encoding (Deagle's closure
    # solver proved a buggy program), and runs before the round-robin one
    if any("--rounds" not in a.split() and "--cbmc-memory-model" not in a.split()
           for a in proofs):
        bad = True   # also catches two options run together (memory safety's last one)
    if (prop != "no-data-race.prp" and mode == "proof_deep"
            and "--cbmc-memory-model" not in proofs[0].split()):
        bad = True
    if bad:
        print("FAIL proof %s %s %s: read as %r, want %r, proof unwinds %s"
              % (mode, prop, env, got, want, unwinds))
        ok = False
    else:
        print("ok   proof %s %s %s: %s" % (mode, prop, env, got))

# Case "proof memory": a proof run that outgrows the run's memory is stopped
# on its own, as a bound of the bug search is; before, it ran until the
# memory limit killed the whole run (372 OUT OF MEMORY in the pre-run of
# 2026-11-13).
out, pids, survivors = run("proof_hog", 40, prop="unreach-call.prp",
                           env_extra={"DEAGLE_MEMLIMIT": str(600 << 20),
                                      "DEAGLE_STOP": "2", "DEAGLE_GUARD": "0"})
last = out.strip().splitlines()[-1] if out.strip() else ""
if run.peak >= 600 or last != "UNKNOWN" or survivors or "-> memory" not in out:
    print("FAIL proof memory: peak %d MB of 600, last line %r, survivors %s"
          % (run.peak, last, survivors))
    ok = False
else:
    print("ok   proof memory: proof run stopped at %d MB of 600" % run.peak)

# Case "finder": with BOUND_FINDER on, the first bounds are the bound
# finder's two best candidates (boundfinder.py next to the wrapper), a
# candidate without per-loop limits is skipped, a third is never tried, and a
# violation at a candidate is reported. The default wrapper never runs it.
# The --unwind-suggest step keeps its own slice when its limits equal a
# candidate's (before the fix it took the finder's).
FINDER = r"""import json, os
open("finder_called", "w").close()
print(json.dumps({"candidates": [
    {"unwindset": "main.0:5", "unwind": 2, "rounds": 3},
    {"unwindset": "", "unwind": 2, "rounds": 2},
    {"unwindset": "main.0:77", "unwind": 2, "rounds": 5}]}))
"""
FINDER_TOOL = r"""#!/usr/bin/env python3
import os, sys
if "--unwind-suggest" in sys.argv:     # the same limit the finder gives
    print("Loop main.0:\nSuggested unwind limit: 5")
if "--static-race-check" in sys.argv or "--unwind-suggest" in sys.argv:
    sys.exit(0)
with open("args", "a") as f:
    f.write(" ".join(sys.argv[1:]) + "\n")
if "main.0:5" in sys.argv and open("mode").read() == "fail":
    print("VERIFICATION FAILED")
else:
    print("VERIFICATION SUCCESSFUL")
"""
src = open(WRAPPER).read()
for on, mode in ((True, "safe"), (True, "fail"), (False, "fail")):
    d = tempfile.mkdtemp(prefix="deagle_blind_test_")
    wrapper = os.path.join(d, "deagle_blind.py")
    with open(wrapper, "w") as f:
        f.write(src.replace("\nBOUND_FINDER = False\n", "\nBOUND_FINDER = True\n")
                if on else src)
    with open(os.path.join(d, "boundfinder.py"), "w") as f:
        f.write(FINDER)
    with open(os.path.join(d, "iekke_exe"), "w") as f:
        f.write(FINDER_TOOL)
    os.chmod(os.path.join(d, "iekke_exe"), 0o755)
    with open(os.path.join(d, "mode"), "w") as f:
        f.write(mode)
    p = subprocess.run([sys.executable, wrapper, "unreach-call.prp", "prog.c"], cwd=d,
                       env=dict(os.environ, DEAGLE_BUDGET="200", DEAGLE_STOP="2",
                                DEAGLE_GUARD="0"),
                       capture_output=True, text=True)
    last = p.stdout.rstrip().splitlines()[-1:]
    calls = open(os.path.join(d, "args")).read().splitlines() \
        if os.path.exists(os.path.join(d, "args")) else []
    called = os.path.exists(os.path.join(d, "finder_called"))
    if not on:
        bad = called
    elif mode == "fail":
        bad = (last != ["FAILED"] or len(calls) != 1
               or "--unwindset main.0:5" not in calls[0])
    else:
        bad = (len(calls) < 2 or "--unwindset main.0:5" not in calls[0]
               or "--rounds 3 " not in calls[0] or "--unwind 2 " not in calls[0]
               or "--symmetric-instance" not in calls[1]
               or any("main.0:77" in a for a in calls)
               # the suggested limits equal the finder's: still their own slice
               or "--unwindset main.0:5 (%.0fs" % 60 not in p.stdout)
    if bad:
        print("FAIL finder on=%s %s: last line %r, calls %r"
              % (on, mode, last, [a[:80] for a in calls[:3]]))
        ok = False
    else:
        print("ok   finder on=%s %s: %s" % (on, mode, "bounds as proposed" if on
                                            else "never run by default"))

# Case "finder skip": the second candidate is tried only when the first ended
# safe (bf1207: it never found a violation after the first timed out). The
# first candidate here runs 10 s; with a 2 s slice it times out ("slow") and
# the second is skipped, otherwise ("safe") the second is tried.
FINDER2 = r"""import json
print(json.dumps({"candidates": [
    {"unwindset": "main.0:5", "unwind": 2, "rounds": 3},
    {"unwindset": "main.0:6", "unwind": 2, "rounds": 2}]}))
"""
FINDER2_TOOL = r"""#!/usr/bin/env python3
import sys, time
if "--static-race-check" in sys.argv or "--unwind-suggest" in sys.argv:
    sys.exit(0)
with open("args", "a") as f:
    f.write(" ".join(sys.argv[1:]) + "\n")
if "main.0:5" in sys.argv and open("mode").read() == "slow":
    time.sleep(10)
print("VERIFICATION SUCCESSFUL")
"""
for mode in ("slow", "safe"):
    d = tempfile.mkdtemp(prefix="deagle_blind_test_")
    wrapper = os.path.join(d, "deagle_blind.py")
    with open(wrapper, "w") as f:
        f.write(src.replace("\nBOUND_FINDER = False\n", "\nBOUND_FINDER = True\n")
                   .replace("\nBOUND_FINDER_SLICE = 120.0\n", "\nBOUND_FINDER_SLICE = 2.0\n"))
    with open(os.path.join(d, "boundfinder.py"), "w") as f:
        f.write(FINDER2)
    with open(os.path.join(d, "iekke_exe"), "w") as f:
        f.write(FINDER2_TOOL)
    os.chmod(os.path.join(d, "iekke_exe"), 0o755)
    with open(os.path.join(d, "mode"), "w") as f:
        f.write(mode)
    p = subprocess.run([sys.executable, wrapper, "unreach-call.prp", "prog.c"], cwd=d,
                       env=dict(os.environ, DEAGLE_BUDGET="200", DEAGLE_STOP="2",
                                DEAGLE_GUARD="0"),
                       capture_output=True, text=True)
    calls = open(os.path.join(d, "args")).read().splitlines() \
        if os.path.exists(os.path.join(d, "args")) else []
    second = any("main.0:6" in a for a in calls)
    first = bool(calls) and "--unwindset main.0:5" in calls[0]
    if not first or second != (mode == "safe") or len(calls) < 2:
        print("FAIL finder skip %s: second candidate tried=%s, calls %r"
              % (mode, second, [a[:80] for a in calls[:3]]))
        ok = False
    else:
        print("ok   finder skip %s: second candidate %s"
              % (mode, "tried" if second else "skipped"))

sys.exit(0 if ok else 1)
