# Independent check: no (i, x) with
#   c=0 : sum_{a!=b, i_a=i_b} e(x_a-x_b) = 0
#   c!=0: sum_{(a,b): i_a-i_b=c} e(x_a-x_b) = 1
# Method (valid for all REAL x, not only rational):
#   m_c = #ordered pairs with difference c (equation for -c is the conjugate).
#   m_c = 1 : e(u) = 1            =>  u = 0 (mod 1)
#   m_c = 2 : e(u)+e(v) = 1       =>  |1-e(u)| = |e(v)| = 1 => u = s/6, v = -s/6, s = +-1
#   coincident pair (a,b) (c=0)   : e(u)+e(-u) = 2cos(2 pi u) = 0 => u = s/4
#   These are difference constraints x_a - x_b = label on a graph; branch over signs,
#   propagate potentials (union-find), prune contradictions.
#   For each consistent branch: if the graph is connected, all x are fixed in (1/12)Z and
#   every equation is checked EXACTLY in Z[zeta_12] (= Z[t]/Phi_12(t)).
#   If not connected, the free component offsets w_C = e(t_C) satisfy Laurent equations;
#   we compute a Groebner basis over Q (with zeta_12 as variable z, Phi_12(z)=0 and inverse
#   variables); basis {1} => no complex solution at all => no torus solution.
import sys, json, itertools
from fractions import Fraction as F

def phi12_reduce(coeffs):
    # coeffs: list length 12, element sum c_k t^k ; reduce mod t^4 - t^2 + 1 (Phi_12)
    c = list(coeffs)
    for k in range(len(c) - 1, 3, -1):
        a = c[k]
        if a:
            c[k] = 0
            c[k - 2] += a      # t^k = t^{k-2} - t^{k-4}
            c[k - 4] -= a
    return tuple(c[:4])

def exact_sum_is_one(labels):
    # labels: Fractions mod 1 with denominator | 12. test sum e(l) == 1 exactly.
    c = [0] * 12
    for l in labels:
        k = l * 12
        assert k.denominator == 1
        c[int(k) % 12] += 1
    c[0] -= 1
    return phi12_reduce(c) == (0, 0, 0, 0)

class UF:
    def __init__(self, n):
        self.par = list(range(n)); self.pot = [F(0)] * n  # x_i = x_root + pot_i
    def find(self, i):
        if self.par[i] == i:
            return i, F(0)
        r, pp = self.find(self.par[i])
        return r, (pp + self.pot[i]) % 1
    def copy(self):
        u = UF(0); u.par = self.par[:]; u.pot = self.pot[:]; return u
    def add(self, a, b, lab):
        # impose x_a - x_b = lab (mod 1); return False on contradiction
        ra, pa = self.find(a); rb, pb = self.find(b)
        if ra == rb:
            return (pa - pb - lab) % 1 == 0
        # x_a = x_ra + pa, x_b = x_rb + pb ; x_ra = x_rb + pb + lab - pa
        self.par[ra] = rb; self.pot[ra] = (pb + lab - pa) % 1
        return True

def equations(ms, p):
    d = len(ms)
    P = {}
    for a in range(d):
        for b in range(d):
            if a != b:
                P.setdefault((ms[a] - ms[b]) % p, []).append((a, b))
    return P

def solve_config(ms, p, groebner_fallback=True):
    d = len(ms)
    P = equations(ms, p)
    assert all(c in P for c in range(1, p)), "not covering"
    reps = [c for c in range(1, p) if c <= p - c]
    fixed = []      # (a,b,label)
    choice = []     # list of alternatives, each alternative = list of (a,b,label)
    for c in reps:
        pr = P[c]
        if len(pr) == 1:
            fixed.append((pr[0][0], pr[0][1], F(0)))
        elif len(pr) == 2:
            (a, b), (a2, b2) = pr
            choice.append([[(a, b, F(1, 6)), (a2, b2, F(-1, 6) % 1)],
                           [(a, b, F(-1, 6) % 1), (a2, b2, F(1, 6))]])
    zero_pairs = [(a, b) for (a, b) in P.get(0, []) if a < b]
    zero_classes = {}
    for a in range(d):
        zero_classes.setdefault(ms[a], []).append(a)
    big = [v for v in zero_classes.values() if len(v) > 2]
    assert not big, "triple point: not handled"
    for (a, b) in zero_pairs:
        choice.append([[(a, b, F(1, 4))], [(a, b, F(3, 4))]])
    uf0 = UF(d)
    for (a, b, l) in fixed:
        if not uf0.add(a, b, l):
            return {"branches": 0, "leaves": 0, "solutions": [], "unresolved": []}
    stats = {"leaves": 0, "connected_leaves": 0, "solutions": [], "unresolved": [], "gb_killed": 0}
    def leaf(uf):
        stats["leaves"] += 1
        roots = {}
        info = [uf.find(i) for i in range(d)]
        comps = sorted(set(r for r, _ in info))
        if len(comps) == 1:
            stats["connected_leaves"] += 1
            x = [(info[i][1] - info[0][1]) % 1 for i in range(d)]
            ok = all(exact_sum_is_one([(x[a] - x[b]) % 1 for (a, b) in P[c]]) for c in range(1, p))
            # c = 0
            if ok:
                z = [0] * 12
                for (a, b) in P.get(0, []):
                    z[int(((x[a] - x[b]) % 1) * 12)] += 1
                ok = phi12_reduce(z) == (0, 0, 0, 0)
            if ok:
                stats["solutions"].append([str(v) for v in x])
            return
        # disconnected: Groebner fallback
        if not groebner_fallback:
            stats["unresolved"].append(("disc", len(comps)))
            return
        res = groebner_check(ms, p, P, info, comps)
        if res == "empty":
            stats["gb_killed"] += 1
        else:
            stats["unresolved"].append(res)
    def rec(k, uf):
        if k == len(choice):
            leaf(uf); return
        for alt in choice[k]:
            u2 = uf.copy()
            if all(u2.add(a, b, l) for (a, b, l) in alt):
                rec(k + 1, u2)
    rec(0, uf0)
    return stats

def groebner_check(ms, p, P, info, comps):
    import sympy as sp
    z = sp.Symbol("z")
    ws = {comps[0]: sp.Integer(1)}
    vs = {comps[0]: sp.Integer(1)}
    gens = [z]
    rels = [z**4 - z**2 + 1]
    for j, r in enumerate(comps[1:]):
        w = sp.Symbol(f"w{j}"); v = sp.Symbol(f"v{j}")
        ws[r] = w; vs[r] = v; gens += [w, v]; rels.append(w * v - 1)
    def ez(l, conj=False):
        k = int((l % 1) * 12)
        if conj:
            k = (-k) % 12
        return z**k
    eqs = []
    for c in list(range(1, p)) + [0]:
        tgt = 0 if c == 0 else 1
        e = 0
        for (a, b) in P.get(c, []):
            ra, pa = info[a]; rb, pb = info[b]
            # x_a - x_b = (t_ra - t_rb) + pa - pb
            e += ez(pa - pb) * ws[ra] * vs[rb]
        eqs.append(sp.expand(e - tgt))
    G = sp.groebner(eqs + rels, *gens, order="grevlex")
    if list(G.exprs) == [1]:
        return "empty"
    return ("gb_nontrivial", len(comps), [str(g) for g in G.exprs])

if __name__ == "__main__":
    for p in [int(a) for a in sys.argv[1:]]:
        cs = json.load(open(f"configs_p{p}.json"))
        tot = {"configs": len(cs), "leaves": 0, "connected": 0, "gb_killed": 0, "sol": 0, "unres": 0}
        log = []
        for ms in cs:
            st = solve_config(ms, p)
            tot["leaves"] += st["leaves"]; tot["connected"] += st.get("connected_leaves", 0)
            tot["gb_killed"] += st.get("gb_killed", 0)
            tot["sol"] += len(st["solutions"]); tot["unres"] += len(st["unresolved"])
            if st["solutions"] or st["unresolved"]:
                log.append({"ms": ms, "sol": st["solutions"], "unres": st["unresolved"]})
        print(p, tot, flush=True)
        json.dump({"total": tot, "flagged": log}, open(f"result_p{p}.json", "w"), indent=1)
