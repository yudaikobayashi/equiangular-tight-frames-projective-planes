# Rigorous search for "genuine" level-1 elements with A = 1 (valid when 2p > N = d^2-d+1):
#   i in Z_p^d (points), x in (Q/Z)^d (angles of the m'-parts), with
#   c = 0 : sum_{a != b, i_a = i_b} e(x_a - x_b) = 0
#   c != 0: sum_{i_a - i_b = c}     e(x_a - x_b) = 1
# Each equation is a vanishing sum of N+1 roots (target 1 moved over as e(1/2)).
# Branch on partitions of the terms into regular 2-, 3-, 5-gons (all vanishing sums of weight <= 5
# with unit coefficients decompose so); equations of larger weight are only checked at the end.
# Linear constraints mod 1 kept in Hermite form (integer unimodular row operations).
# A leaf with full rank gives finitely many x, each checked against all equations.
# A leaf without full rank is reported as UNRESOLVED (then the proof is incomplete for that config).
import sys, itertools, cmath
from fractions import Fraction as Fr
from collections import Counter
from math import gcd

d = int(sys.argv[1]); p = int(sys.argv[2]); MAXW = int(sys.argv[3]) if len(sys.argv) > 3 else 5
NV = d  # variables x_0..x_{d-1}; x_0 fixed to 0 by an extra row

def egcd(a, b):
    if b == 0: return (a, 1, 0) if a >= 0 else (-a, -1, 0)
    g, s, t = egcd(b, a % b)
    return (g, t, s - (a // b) * t)

class Sys:
    def __init__(self): self.rows = {}  # pivot col -> (vec(list int), const Fr)
    def copy(self):
        s = Sys(); s.rows = dict(self.rows); return s
    def add(self, vec, c):
        vec = list(vec); c = Fr(c) % 1
        for j in range(NV):
            if vec[j] == 0: continue
            if j in self.rows:
                pv, pc = self.rows[j]
                a, b = pv[j], vec[j]
                g, s, t = egcd(a, b)
                # new pivot = s*pv + t*vec ; remainder = (b/g)*pv - (a/g)*vec  (unimodular)
                npv = [s * u + t * v for u, v in zip(pv, vec)]; npc = (s * pc + t * c) % 1
                rv = [(b // g) * u - (a // g) * v for u, v in zip(pv, vec)]; rc = ((b // g) * pc - (a // g) * c) % 1
                self.rows[j] = (npv, npc)
                vec, c = rv, rc
            else:
                if vec[j] < 0: vec = [-v for v in vec]; c = (-c) % 1
                self.rows[j] = (vec, c); return True
        return c % 1 == 0
    def rank(self): return len(self.rows)
    def solutions(self):
        # back substitution, pivots are in increasing column order and rows are upper triangular
        cols = sorted(self.rows)
        sols = [dict()]
        for j in reversed(cols):
            vec, c = self.rows[j]
            new = []
            for s in sols:
                rhs = c - sum(vec[k] * s[k] for k in range(j + 1, NV))
                dj = vec[j]
                for t in range(dj):
                    s2 = dict(s); s2[j] = ((rhs + t) / dj) % 1; new.append(s2)
            sols = new
        return [[s[k] for k in range(NV)] for s in sols]

def e(x): return cmath.exp(2j * cmath.pi * float(x))

def polygon_partitions(n):
    # partitions of range(n) into blocks of size 2,3,5
    if n == 0: yield []; return
    first = 0; rest = list(range(1, n))
    for q in (2, 3, 5):
        if q - 1 > len(rest): continue
        for comb in itertools.combinations(rest, q - 1):
            block = (first,) + comb
            remaining = [r for r in rest if r not in comb]
            idx = {v: k for k, v in enumerate(remaining)}
            for sub in polygon_partitions(len(remaining)):
                yield [block] + [tuple(remaining[k] for k in b) for b in sub]

def block_constraints(block, q):
    # angles of block elements = theta + perm/q ; first element gets 0
    for perm in itertools.permutations(range(1, q)):
        yield [(block[0], block[k + 1], Fr(perm[k], q)) for k in range(q - 1)]  # ang[b]-ang[block0] = perm/q

def solve_config(pts):
    pairs = {}
    for a in range(d):
        for b in range(d):
            if a != b: pairs.setdefault((pts[a] - pts[b]) % p, []).append((a, b))
    eqs = []
    for c in range(p):
        P = pairs.get(c, [])
        if c != 0 and c > p - c: continue  # conjugate equation
        if c == 0 and not P: continue
        terms = [('T', a, b) for (a, b) in P]
        if c != 0: terms.append(('C',))  # the constant -1 = e(1/2)
        eqs.append((c, terms))
    eqs.sort(key=lambda t: len(t[1]))
    def tvec(t):
        v = [0] * NV
        if t[0] == 'T': v[t[1]] += 1; v[t[2]] -= 1
        return v, (Fr(1, 2) if t[0] == 'C' else Fr(0))
    results = {'sol': [], 'unres': 0, 'leaves': 0}
    base = Sys(); base.add([1] + [0] * (NV - 1), 0)
    def check(x):
        for c in range(p):
            P = pairs.get(c, [])
            s = sum(e(x[a] - x[b]) for (a, b) in P)
            tgt = 0 if c == 0 else 1
            if abs(s - tgt) > 1e-9: return False
        return True
    def dfs(k, S):
        if S.rank() == NV:
            results['leaves'] += 1
            for x in S.solutions():
                if check(x): results['sol'].append(x)
            return
        if k == len(eqs) or len(eqs[k][1]) > MAXW:
            # remaining equations are not branched; maybe still underdetermined
            results['unres'] += 1; return
        c, terms = eqs[k]
        n = len(terms)
        for part in polygon_partitions(n):
            # each block: choose angle assignment
            opts = [list(block_constraints(b, len(b))) for b in part]
            for choice in itertools.product(*opts):
                S2 = S.copy(); ok = True
                for cons in choice:
                    for (u, v, fr) in cons:
                        vu, cu = tvec(terms[u]); vv, cv = tvec(terms[v])
                        vec = [y - z for y, z in zip(vv, vu)]
                        if not S2.add(vec, fr - (cv - cu)): ok = False; break
                    if not ok: break
                if ok: dfs(k + 1, S2)
    dfs(0, base)
    return results

def canon(S):
    best = None
    for lam in range(1, p):
        for t in S:
            q = tuple(sorted((lam * (x - t)) % p for x in S))
            if best is None or q < best: best = q
    return best

N = d * d - d + 1
seen = set(); tot = Counter()
def gen():
    # multisets of d points with >= 2 distinct values, normalized to contain 0 and 1
    for ms in itertools.combinations_with_replacement(range(p), d - 2):
        yield (0, 1) + ms
for pts in gen():
    cnt = Counter((pts[a] - pts[b]) % p for a in range(d) for b in range(d) if a != b)
    if any(cnt[c] == 0 for c in range(1, p)): continue
    k = canon(pts)
    if k in seen: continue
    seen.add(k)
    r = solve_config(k)
    tot['configs'] += 1; tot['unres'] += (r['unres'] > 0); tot['withsol'] += (len(r['sol']) > 0)
    if r['sol'] or r['unres']:
        print(k, 'sol', len(r['sol']), [[str(v) for v in s] for s in r['sol'][:2]], 'unres', r['unres'], flush=True)
print('d', d, 'p', p, dict(tot))
