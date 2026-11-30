"""Projected model enumeration of a CBMC --dimacs formula: projection = clock bits of program events
($wclk$/$rclk$ of user globals, not CPROVER internals) + memory_model::choice_rf* variables. Groups the
schedules by read-from matching M (the choice_rf assignment). Prints models, classes, max schedules/class."""
import re, subprocess, sys, collections, os, tempfile
cnf, limit = sys.argv[1], int(sys.argv[2]) if len(sys.argv) > 2 else 5000
head, clauses, names = None, [], {}
for l in open(cnf):
    if l.startswith("p cnf"): head = l.split()
    elif l.startswith("c "):
        p = l.split(); n = p[1]; lits = [x for x in p[2:]]
        names[n] = lits
    elif l.strip(): clauses.append(l.strip())
nvars = int(head[2])
clk = sorted(n for n in names if ("$wclk$" in n or "$rclk$" in n) and (os.environ.get("ALLCLK") or (not n.startswith("__CPROVER") and not n.startswith("goto_symex"))))
rf = sorted((n for n in names if n.startswith("memory_model::choice_rf")), key=lambda s: int(re.sub(r"\D", "", s)))
user_rf = set()
if os.environ.get("VCC"):
    for l in open(os.environ["VCC"]):
        m = re.search(r"¬(memory_model::choice_rf\d+) ∨ (\S+) = ", l)
        if m and not m.group(2).startswith(("__CPROVER", "main::", "goto_symex")): user_rf.add(m.group(1))
rfkey = [n for n in rf if (not user_rf) or n in user_rf]
proj = []
for n in clk + rf:
    proj += [int(x) for x in names[n] if x.lstrip("-").isdigit()]
proj = sorted(set(abs(v) for v in proj))
block = []; models = []
tmp = tempfile.mkdtemp()
tries = 0
while len(models) < limit and tries < 20 * limit:
    tries += 1
    f = os.path.join(tmp, "q.cnf"); o = os.path.join(tmp, "o")
    with open(f, "w") as w:
        w.write("p cnf %d %d\n" % (nvars, len(clauses) + len(block)))
        for c in clauses: w.write(c + "\n")
        for b in block: w.write(b + "\n")
    subprocess.run(["minisat", "-verb=0", f, o], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    r = open(o).read().split()
    if not r or r[0] != "SAT": break
    val = {abs(int(v)): int(v) > 0 for v in r[1:] if v != "0"}
    def bits(n): return "".join("1" if (x == "TRUE" or (x.lstrip("-").isdigit() and val.get(abs(int(x)), False) != x.startswith("-"))) else "0" for x in names[n])
    sched = tuple(bits(n) for n in clk); M = tuple(bits(n) for n in rfkey)
    R = int(os.environ.get("FILTER_R", "0"))
    if not R or all(int(b, 2) < R for b in sched if b):
        models.append((sched, M))
    else:
        filtered = globals().get("filtered", 0) + 1; globals()["filtered"] = filtered
    block.append(" ".join(str(-v if val.get(v, False) else v) for v in proj) + " 0")
cls = collections.Counter(M for _, M in models)
print("models %d%s classes(M) %d max-schedules-per-class %d" % (len(models), "+" if len(models) >= limit else "", len(cls), max(cls.values()) if cls else 0))
print("CLASSES", sorted(cls))
if os.environ.get("SHOW"):
    big = cls.most_common(1)[0][0]
    print("events:", clk)
    for s, M in models:
        if M == big: print(" ".join(str(int(b, 2)) if b else "-" for b in s))
