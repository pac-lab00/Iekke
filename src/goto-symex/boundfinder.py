#!/usr/bin/env python3
"""boundfinder: propose BMC bounds for a concurrent C program by reading its code.

Usage: boundfinder.py SOURCE PROPERTY [--iekke BIN] [--json]
  SOURCE   the task's input file (.c or .i); the file name is never used for decisions
  PROPERTY unreach-call | no-data-race | no-overflow | valid-memsafety

Output: ranked list of candidates (unwindset, default unwind, rounds), each with the
reason it was derived. Loop ids come from Iekke's --show-loops.

Rules (each is a reading of the code, not of the name):
 L1 counted loop  for(i=a; i<E; ..) / i<=E / while(i<E)   E resolved from #define, enum,
    const, or a constant argument at every call site   -> unwind N+1
 L2 loop whose bound is another variable set as  b = Z + K  while the counter starts at Z
    (e.g. c = next; end = next + 10)                    -> unwind K+1
 L3 loop containing pthread_create: counted -> N+1 (all threads);
    unbounded (while(1)) -> 2 (one thread), alternative 3
 L4 retry / spin loop (for(;;), while(1) with break, do-while on CAS, condition reads a
    shared variable or calls an atomic)                  -> small S in {3, 2, 4}
 L5 anything else                                        -> default unwind 2
 R1 deterministic arithmetic feedback between two threads (loop bodies are straight-line
    updates of shared ints), property no-overflow: exact round-robin search (Pareto on
    the state) for the least rounds that overflow a 32-bit int -> rounds r_min
 R2 otherwise rounds from threads: T = threads created; contention (retry loops)
    -> min(T+1, 4) first, then 3, 2; no contention -> 2 first, then 3.
"""
import re, sys, os, json, subprocess, itertools

INT_MAX = 2**31 - 1

# ---------------------------------------------------------------- source handling
def read_source(path):
    txt = open(path, errors='replace').read()
    # inline local headers (#include "x.h") so their #defines are seen
    d = os.path.dirname(path)
    def inc(m):
        p = os.path.join(d, m.group(1))
        return open(p, errors='replace').read() if os.path.exists(p) else ''
    full = re.sub(r'^\s*#\s*include\s+"([^"]+)"', inc, txt, flags=re.M)
    return txt, full

def strip_comments(s):
    # keep line structure (replace comment text by spaces/newlines)
    def rep(m):
        return re.sub(r'[^\n]', ' ', m.group(0))
    s = re.sub(r'/\*.*?\*/', rep, s, flags=re.S)
    s = re.sub(r'//[^\n]*', rep, s)
    return s

def constants(full):
    c = {}
    for m in re.finditer(r'^\s*#\s*define\s+(\w+)\s+([^\n]+)', full, re.M):
        c[m.group(1)] = m.group(2).strip()
    for m in re.finditer(r'enum\s*\w*\s*\{([^}]*)\}', full):
        v = -1
        for item in m.group(1).split(','):
            item = item.strip()
            if not item: continue
            if '=' in item:
                n, e = item.split('=', 1)
                n = n.strip(); val = ev(e, c)
                v = val if val is not None else v + 1
            else:
                n = item; v += 1
            c[n] = str(v)
    for m in re.finditer(r'\bconst\s+(?:unsigned\s+)?(?:int|long|short|char|size_t)\s+(\w+)\s*=\s*([^;]+);', full):
        c[m.group(1)] = m.group(2)
    return c

SIZES = {'int': 4, 'unsigned': 4, 'long': 8, 'char': 1, 'short': 2, 'size_t': 8, 'void*': 8}

def ev(expr, consts, depth=0):
    """Evaluate a C integer constant expression; None if not constant."""
    if expr is None or depth > 20: return None
    e = expr.strip()
    e = re.sub(r'sizeof\s*\(\s*(unsigned\s+)?(\w+\s*\*?)\s*\)',
               lambda m: str(SIZES.get(m.group(2).replace(' ', ''), 4)), e)
    e = re.sub(r'\(\s*(?:unsigned|signed|int|long|size_t|short|char)(?:\s+\w+)*\s*\)', '', e)
    e = re.sub(r'(\d+)[uUlL]+\b', r'\1', e)
    for _ in range(10):
        names = [n for n in re.findall(r'\b[A-Za-z_]\w*\b', e)]
        if not names: break
        changed = False
        for n in names:
            if n in consts:
                e = re.sub(r'\b%s\b' % n, '(' + consts[n] + ')', e); changed = True
        if not changed: return None
    if re.search(r'[A-Za-z_]', e): return None
    e = e.replace('/', '//').replace('&&', ' and ').replace('||', ' or ')
    try:
        v = eval(e, {'__builtins__': {}})
        return int(v)
    except Exception:
        return None

def match_brace(s, i):
    """s[i] == '{' (or '('): return index of the matching closer."""
    o = s[i]; c = {'{': '}', '(': ')'}[o]; d = 0
    for j in range(i, len(s)):
        if s[j] == o: d += 1
        elif s[j] == c:
            d -= 1
            if d == 0: return j
    return len(s) - 1

def functions(src):
    """name -> (params list, body text, body start offset)."""
    f = {}
    for m in re.finditer(r'\b(\w+)\s*\(([^;{}()]*)\)\s*\{', src):
        name = m.group(1)
        if name in ('if', 'for', 'while', 'switch', 'return', 'sizeof'): continue
        b = m.end() - 1
        e = match_brace(src, b)
        params = []
        for p in m.group(2).split(','):
            w = re.findall(r'\w+', p)
            if w and w[-1] != 'void': params.append(w[-1])
        f[name] = (params, src[b + 1:e], b + 1)
    return f

def line_offset(src, line):
    off = 0
    for _ in range(line - 1):
        off = src.index('\n', off) + 1
    return off

def loop_at(src, line):
    """Header and body of the loop starting on `line`."""
    off = line_offset(src, line)
    seg = src[off:]
    m = re.search(r'\b(for|while|do)\b', seg)
    first = seg.split('\n', 1)[0]
    if not re.search(r'\b(for|while|do)\b', first) and re.search(r'\bgoto\b', src):
        return {'kind': 'goto', 'head': '', 'cond': '', 'body': seg[:2000]}
    if not m: return None
    kind = m.group(1); p = off + m.end()
    if kind == 'do':
        q = src.index('{', p) if src[p:].lstrip().startswith('{') else p
        if src[q] == '{':
            e = match_brace(src, q); body = src[q + 1:e]
        else:
            e = src.index(';', p); body = src[p:e]
        w = re.match(r'\s*while\s*\(', src[e + 1:])
        cond = ''
        if w:
            a = e + 1 + w.end() - 1; cond = src[a + 1:match_brace(src, a)]
        return {'kind': 'do', 'head': cond, 'cond': cond, 'body': body}
    a = src.index('(', p); h = match_brace(src, a); head = src[a + 1:h]
    rest = src[h + 1:]; r = len(rest) - len(rest.lstrip())
    if rest.lstrip().startswith('{'):
        q = h + 1 + r; e = match_brace(src, q); body = src[q + 1:e]
    else:
        e = src.index(';', h + 1); body = src[h + 1:e + 1]
    cond = head.split(';')[1] if kind == 'for' and head.count(';') == 2 else head
    return {'kind': kind, 'head': head, 'cond': cond, 'body': body}

# ---------------------------------------------------------------- loop classification
ATOMIC = re.compile(r'__atomic_|atomic_|__sync_|compare_exchange|_cas\b|CAS\(')

def iterations(loop, func, funcs, consts, src):
    """(N, rule) for a counted loop, else (None, None)."""
    cond = loop['cond'].strip(); head = loop['head']
    m = re.match(r'^\s*(\w+)\s*(<=|<|!=)\s*(.+?)\s*$', cond)
    if not m:
        m2 = re.match(r'^\s*(.+?)\s*(>=|>)\s*(\w+)\s*$', cond)   # E > i
        if not m2: return None, None
        var, op, bound = m2.group(3), {'>': '<', '>=': '<='}[m2.group(2)], m2.group(1)
    else:
        var, op, bound = m.group(1), m.group(2), m.group(3)
    # start value
    start = None
    if loop['kind'] == 'for':
        ini = head.split(';')[0]
        s = re.search(r'\b%s\s*=\s*([^,;]+)' % re.escape(var), ini)
        if s: start = s.group(1)
    fbody = funcs.get(func, ([], '', 0))[1]
    if start is None:
        s = re.findall(r'\b%s\s*=\s*([^;]+);' % re.escape(var), fbody)
        if s: start = s[0]
    # bound value: constant, or parameter with constant arguments at all call sites
    params = funcs.get(func, ([], '', 0))[0]
    B = ev(bound, consts); rule = 'L1 constant bound %s' % bound.strip()
    if B is None:
        used = [p for p in params if re.search(r'\b%s\b' % p, bound)]
        if used:
            vals = set()
            for cm in re.finditer(r'\b%s\s*\(' % func, src):
                a = cm.end() - 1
                args = src[a + 1:match_brace(src, a)].split(',')
                cc = dict(consts)
                for p, av in zip(params, args): cc[p] = av
                v = ev(bound, cc)
                if v is not None: vals.add(v)
            if vals:
                B = max(vals); rule = 'L1 bound %s, argument at call sites' % bound.strip()
    S = ev(start, consts) if start is not None else None
    if B is not None and S is not None:
        n = B - S + (1 if op == '<=' else 0)
        return max(n, 0), rule
    # L2: bound variable set as  bound = Z + K  and counter set as  var = Z (any assignment)
    starts = [start] if start is not None else []
    starts += [x.split('=')[-1] for x in re.findall(r'\b%s\s*=\s*([^;=][^;]*);' % re.escape(var), fbody)]
    for z in [x.strip() for x in starts]:
        for bm in re.finditer(r'\b%s\s*=\s*([^;]+);' % re.escape(bound.strip()), fbody):
            rhs = bm.group(1).split('=')[-1].strip()
            k = re.match(r'^%s\s*\+\s*(\w+)$' % re.escape(z), rhs)
            if k and ev(k.group(1), consts) is not None:
                return ev(k.group(1), consts), 'L2 %s=%s+%s, %s=%s' % (bound.strip(), z, k.group(1), var, z)
    return None, None

def thread_entries(src):
    out = []
    for m in re.finditer(r'pthread_create\s*\(\s*([^,]*),[^,]*,\s*(?:\(\s*void\s*\*\s*\(\s*\*\s*\)\s*\(\s*void\s*\*\s*\)\s*\))?\s*&?\s*(\w+)\s*,', src):
        if re.search(r'\bpthread_t\b', m.group(1)): continue      # a prototype
        out.append(m.group(2))
    return out

def classify(loops, src, funcs, consts, srcs={}):
    out = []
    for lid, func, line, fl in loops:
        L = loop_at(srcs.get(fl, src), line)
        if L is None:
            out.append(dict(id=lid, cls='unknown', unwind=None, why='L5 loop text not found')); continue
        body = L['body']; cond = L['cond'].strip()
        creates = 'pthread_create' in body
        n, rule = iterations(L, func, funcs, consts, src)
        infinite = (L['kind'] == 'for' and re.match(r'^\s*;\s*;\s*$', L['head'])) or \
                   re.match(r'^\(?\s*(1|true)\s*\)?$', cond)
        if creates:
            if n is not None:
                out.append(dict(id=lid, cls='create', unwind=n + 1, n=n, why='L3 creates %d threads (%s)' % (n, rule)))
            else:
                out.append(dict(id=lid, cls='create-unbounded', unwind=2, n=None, why='L3 unbounded thread creation: 1 thread'))
        elif n is not None:
            out.append(dict(id=lid, cls='counted', unwind=n + 1, n=n, why=rule))
        elif L['kind'] == 'goto':
            out.append(dict(id=lid, cls='retry', unwind=None, why='L4 backward goto (retry)'))
        elif infinite or L['kind'] == 'do' or ATOMIC.search(cond) or ATOMIC.search(body) and 'break' in body:
            out.append(dict(id=lid, cls='retry', unwind=None, why='L4 retry/spin loop'))
        else:
            out.append(dict(id=lid, cls='unknown', unwind=None, why='L5 bound not derivable'))
    return out

# ---------------------------------------------------------------- R1: arithmetic feedback
def translate(stmts, shared):
    """C straight-line statements -> python lines; None if anything is not understood."""
    py = []
    for s in stmts:
        s = s.strip()
        if not s: continue
        if re.match(r'^(pthread_mutex_(un)?lock|pthread_spin_(un)?lock)\s*\(', s): continue
        s = re.sub(r'\b(atomic_load(_explicit)?|__atomic_load_n)\s*\(\s*&\s*(\w+)[^)]*\)', r'\3', s)
        m = re.match(r'^(?:atomic_store(?:_explicit)?|__atomic_store_n)\s*\(\s*&\s*(\w+)\s*,\s*([^,]+?)\s*(?:,[^,]*)?\)$', s)
        if m: s = '%s = %s' % (m.group(1), m.group(2))
        m = re.match(r'^(?:atomic_fetch_add(?:_explicit)?|__atomic_fetch_add)\s*\(\s*&\s*(\w+)\s*,\s*([^,]+?)\s*(?:,[^,]*)?\)$', s)
        if m: s = '%s = %s + %s' % (m.group(1), m.group(1), m.group(2)); py.append(('wrap', s)); continue
        m = re.match(r'^(\w+)\s*([+\-*]?)=\s*(.+)$', s)
        if not m: return None
        v, op, rhs = m.groups()
        if re.search(r'[^\w\s+\-*()]', rhs): return None
        if op: rhs = '%s %s (%s)' % (v, op, rhs)
        py.append(('int', '%s = %s' % (v, rhs)))
    return py

def thread_model(fname, funcs, consts, shared):
    """(pre, body, N) for a thread whose only loop is counted with a straight-line body."""
    params, body, _ = funcs[fname]
    m = re.search(r'\bfor\s*\(', body)
    if not m or len(re.findall(r'\b(for|while)\b', body)) != 1: return None
    a = m.end() - 1; h = match_brace(body, a); head = body[a + 1:h]
    # a body without braces is not the straight-line block modelled here
    q = body.find('{', h)
    if q < 0 or body[h + 1:q].strip(): return None
    e = match_brace(body, q)
    L = {'kind': 'for', 'head': head, 'cond': head.split(';')[1], 'body': body[q + 1:e]}
    n, _ = iterations(L, fname, funcs, consts, '')
    if n is None: return None
    ctr = re.match(r'\s*(\w+)', head.split(';')[0]).group(1)
    pre_txt = body[:m.start()]
    pre = []
    for d in pre_txt.split(';'):
        d = d.strip()
        d = re.sub(r'^(int|long|unsigned)\s+', '', d)
        for part in re.split(r',(?![^()]*\))', d):
            part = part.strip()
            if '=' in part: pre.append(part)
    pre = translate(pre, shared)
    stmts = [s for s in L['body'].split(';') if s.strip()]
    if any(re.search(r'\b(if|while|for)\b|\{', s) for s in stmts): return None
    bod = translate(stmts, shared)
    if pre is None or bod is None: return None
    if any(re.match(r'^\s*%s\b' % ctr, s) for _, s in bod): return None
    return pre, bod, n

def feedback_rounds(src, funcs, consts, max_rounds=20):
    ents = thread_entries(src)
    if len(ents) != 2 or ents[0] == ents[1]: return None
    gl = {}
    for m in re.finditer(r'^(?:atomic_int|int|long|unsigned|volatile\s+int)\s+(\w+)\s*=\s*([^;]+);', src, re.M):
        v = ev(m.group(2), consts)
        if v is not None: gl[m.group(1)] = v
    models = [thread_model(t, funcs, consts, gl) for t in ents]
    if None in models or not gl: return None
    # which shared vars each thread writes/reads: need a real feedback (each reads what the other writes)
    def wr(mdl): return {s.split('=')[0].strip() for _, s in mdl[0] + mdl[1]} & set(gl)
    def rd(mdl): return {w for _, s in mdl[0] + mdl[1] for w in re.findall(r'\w+', s.split('=', 1)[1])} & set(gl)
    # only signed (non-atomic-RMW) updates can overflow; atomic fetch_add wraps
    if not any(k == 'int' and s.split('=')[0].strip() in gl for m in models for k, s in m[1]): return None
    if not (wr(models[0]) & rd(models[1]) and wr(models[1]) & rd(models[0])): return None
    names = sorted(gl)
    def run_pre(mdl, env):
        loc = {}
        for _, s in mdl[0]:
            v, r = s.split('=', 1); loc[v.strip()] = eval(r, {}, {**env, **loc})
        return loc
    def step(mdl, env, loc):
        env = dict(env); loc = dict(loc)
        for kind, s in mdl[1]:
            v, r = s.split('=', 1); v = v.strip()
            val = eval(r, {}, {**env, **loc})
            if kind == 'int' and (val > INT_MAX or val < -INT_MAX - 1): return None
            if kind == 'wrap': val = (val + 2**31) % 2**32 - 2**31
            if v in env: env[v] = val
            else: loc[v] = val
        return env, loc
    # state: (i1, i2, shared tuple, loc1, loc2, started1, started2); a round = t1 segment then t2 segment
    key = lambda st: (st[0], st[1])
    states = [(0, 0, dict(gl), None, None)]
    N = (models[0][2], models[1][2])
    for R in range(1, max_rounds + 1):
        new = []; hit = None
        for (i1, i2, env, l1, l2) in states:
            segs1 = [(i1, env, l1)]
            e, l = env, (l1 if l1 is not None else run_pre(models[0], env))
            for k in range(N[0] - i1):
                r = step(models[0], e, l)
                if r is None: hit = hit or (R, i1 + k + 1, i2); break
                e, l = r; segs1.append((i1 + k + 1, e, l))
            for (j1, e1, ll1) in segs1:
                new.append((j1, i2, e1, ll1, l2))
                e, l = e1, (l2 if l2 is not None else run_pre(models[1], e1))
                for k in range(N[1] - i2):
                    r = step(models[1], e, l)
                    if r is None: hit = hit or (R, j1, i2 + k + 1); break
                    e, l = r; new.append((j1, i2 + k + 1, e, ll1, l))
        if hit:
            return dict(rounds=hit[0], iters=(hit[1], hit[2]), N=N, threads=ents)
        # Pareto pruning per (i1,i2) on all values (monotone growth)
        best = {}
        for s in new:
            vec = tuple(s[2][n] for n in names)
            best.setdefault((s[0], s[1]), []).append((vec, s))
        states = []
        for k, lst in best.items():
            lst.sort(key=lambda x: x[0], reverse=True); keep = []
            for vec, s in lst:
                if not any(all(a >= b for a, b in zip(kv, vec)) for kv in keep):
                    keep.append(vec); states.append(s)
        if len(states) > 200000: return None
    return None

# ---------------------------------------------------------------- main
def show_loops(binary, path, dm):
    p = subprocess.run([binary, path, '--show-loops', dm], capture_output=True, text=True, timeout=300)
    txt = p.stdout + p.stderr
    loops = re.findall(r'^Loop (\S+):\s*\n\s*file (.*?) line (\d+) function (\S+)', txt, re.M)
    if p.returncode != 0 and not loops:
        raise SystemExit('show-loops failed:\n' + txt[-2000:])
    return [(l.rstrip(':'), f, int(n), fl) for l, fl, n, f in loops]

def propose(path, prop, binary, dm='--32'):
    raw, full = read_source(path)
    src = strip_comments(raw); fullc = strip_comments(full)
    consts = constants(fullc)
    funcs = functions(src)
    loops = show_loops(binary, path, dm)
    srcs = {}
    for l in loops:
        if l[3] not in srcs and os.path.exists(l[3]):
            srcs[l[3]] = strip_comments(open(l[3], errors='replace').read())
    funcs = functions('\n'.join(srcs.values()) + '\n' + src)
    cls = classify(loops, src, funcs, consts, srcs)
    ents = thread_entries('\n'.join(v for k, v in srcs.items() if os.path.abspath(k) != os.path.abspath(path)) + '\n' + src)
    # threads: creation loops count n, others 1 each
    T = 0
    create_loops = [c for c in cls if c['cls'].startswith('create')]
    in_loop = sum(len(re.findall(r'pthread_create', loop_at(srcs.get(l[3], src), l[2])['body'] or ''))
                  for l in loops for c in [x for x in cls if x['id'] == l[0]] if c['cls'].startswith('create'))
    T = len(ents) - in_loop + sum((c['n'] or 1) for c in create_loops)
    contention = any(c['cls'] == 'retry' for c in cls)
    fb = feedback_rounds(src, funcs, consts) if prop == 'no-overflow' else None
    if fb:
        rounds = [fb['rounds'], fb['rounds'] + 2]
        rwhy = 'R1 feedback search: %d rounds, iterations %s of %s' % (fb['rounds'], fb['iters'], fb['N'])
    elif contention:
        rounds = [r for r in (3, 4) if r <= T + 1] or [2]
        rwhy = 'R2 %d threads with retry loops' % T
    else:
        rounds = [2, 3]; rwhy = 'R2 %d threads, no retry loops' % T
    retry_opts = [2, 3, 4] if contention else [None]
    unknown_default = 2
    cands = []
    for S in retry_opts:
        for r in rounds:
            us = []
            for c in cls:
                u = c['unwind'] if c['unwind'] is not None else (S if c['cls'] == 'retry' else unknown_default)
                us.append('%s:%d' % (c['id'], u))
            maxu = max([int(x.split(':')[-1]) for x in us] + [unknown_default])
            cands.append(dict(unwindset=','.join(us), unwind=unknown_default, rounds=r,
                              dab=maxu, retry_unwind=S))
    # unbounded creation: also a variant with 2 threads
    if any(c['cls'] == 'create-unbounded' for c in cls):
        extra = []
        for cd in cands[:2]:
            v = dict(cd); v['unwindset'] = re.sub(r'(\S+?):2\b', lambda m: m.group(0), v['unwindset'])
            for c in cls:
                if c['cls'] == 'create-unbounded':
                    v['unwindset'] = v['unwindset'].replace('%s:2' % c['id'], '%s:3' % c['id'])
            extra.append(v)
        cands += extra
    if contention:
        cands.sort(key=lambda c: (c['retry_unwind'] * c['rounds'], c['rounds']))
    return dict(loops=cls, threads=T, entries=ents, rounds_reason=rwhy, feedback=fb, candidates=cands)

def flags(c):
    # no --dynamic-array-bound: it hid the sssc12 out-of-bounds bug (any K), so the tool
    # proposes bounds only, never that encoding option
    f = '--unwind %d --rounds %d' % (c['unwind'], c['rounds'])
    if c['unwindset']: f += ' --unwindset ' + c['unwindset']
    return f

if __name__ == '__main__':
    a = sys.argv[1:]
    binary = os.path.expanduser('~/boundfinder/iekke_exe')
    if '--iekke' in a: i = a.index('--iekke'); binary = a[i + 1]; del a[i:i + 2]
    dm = '--32'
    if '--64' in a: a.remove('--64'); dm = '--64'
    js = '--json' in a
    if js: a.remove('--json')
    res = propose(a[0], a[1], binary, dm)
    if js:
        print(json.dumps(res, indent=1)); sys.exit(0)
    for c in res['loops']: print('loop %-12s %-16s unwind %-5s %s' % (c['id'], c['cls'], c['unwind'], c['why']))
    print('threads', res['threads'], res['entries'], '|', res['rounds_reason'])
    for k, c in enumerate(res['candidates'], 1):
        print('cand %d: %s' % (k, flags(c)))
