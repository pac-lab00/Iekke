"""For each class in LOST (choice_rf assignments), ask: does the UNREDUCED formula have a schedule of that
class with EVERY clock (program and library events, spawns) below R (2-bit clocks, R=3: forbid value 3)?"""
import ast, os, re, subprocess, sys, tempfile
cnf, lostf = sys.argv[1], sys.argv[2]
head, clauses, names = None, [], {}
for l in open(cnf):
    if l.startswith("p cnf"): head = l.split()
    elif l.startswith("c "): p = l.split(); names[p[1]] = p[2:]
    elif l.strip(): clauses.append(l.strip())
extra = []
for n, lits in names.items():
    if ("$wclk$" in n or "$rclk$" in n or "$spwnclk$" in n):
        assert len(lits) == 2, (n, lits)
        if all(x.lstrip("-").isdigit() for x in lits):
            extra.append(" ".join(str(-int(x)) for x in lits) + " 0")
rf = sorted((n for n in names if n.startswith("memory_model::choice_rf")), key=lambda s: int(re.sub(r"\D", "", s)))
for cls in ast.literal_eval(open(lostf).read()):
    units = []
    for n, bit in zip(rf, cls):
        x = names[n][0]
        if x in ("TRUE", "FALSE"): continue
        units.append(("%s 0" % x) if bit == "1" else ("%d 0" % -int(x)))
    d = tempfile.mkdtemp(); f = os.path.join(d, "q.cnf"); o = os.path.join(d, "o")
    allc = clauses + extra + units
    open(f, "w").write("p cnf %s %d\n" % (head[2], len(allc)) + "\n".join(allc) + "\n")
    subprocess.run(["minisat", "-verb=0", f, o], stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    print(open(o).read().split()[0])
