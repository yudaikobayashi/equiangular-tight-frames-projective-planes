"""Equation systems for the interval branch and bound (written from scratch).

Vectors are flat, |x_k| = 1, written x_k = e^{i L_k(theta)} with linear forms L_k in the angles.
Orbit representative y_r = (1, e^{i theta_{6r}}, ..., e^{i theta_{6r+d-2}}) (gauge y_0 = 1).
x0 = (1,...,1).  A group element is (pi, conj): (g v)_k = v_{pi^{-1}(k)}, conjugated if conj.
<a,b> = sum_k conj(a_k) b_k = sum_k e^{i (B_k - A_k)}.
Equations: |<a,b>|^2 = d-1 for x0 against every orbit vector and for every pair of distinct orbit
vectors; duplicates (same multiset of phases up to conjugating the whole sum) are removed.

Output format: NV NE D, then per equation: nterms, then per term: nvars (var coef)*.
usage: python gen-equations.py g21|z14|c3|c3k   > file
"""
import sys, itertools

def vec_rep(r, d):
    v = [dict()]
    for k in range(1, d):
        v.append({(d - 1) * r + k - 1: 1})
    return v

def act(g, v):
    pi, conj = g; d = len(v)
    inv = [0] * d
    for k in range(d): inv[pi[k]] = k
    w = [dict(v[inv[k]]) for k in range(d)]
    if conj:
        w = [{a: -b for a, b in L.items()} for L in w]
    return w

def inner(a, b):
    terms = []
    for A, B in zip(a, b):
        L = dict(B)
        for k, cf in A.items(): L[k] = L.get(k, 0) - cf
        terms.append(tuple(sorted((k, cf) for k, cf in L.items() if cf != 0)))
    return terms

def canon(terms):
    t1 = tuple(sorted(terms)); t2 = tuple(sorted(tuple((k, -c) for k, c in t) for t in terms))
    return min(t1, t2)

def system(d, group, nreps):
    ones = [dict() for _ in range(d)]
    orbit = []
    for r in range(nreps):
        for g in group: orbit.append(act(g, vec_rep(r, d)))
    vecs = [ones] + orbit
    eqs = {}
    for i, j in itertools.combinations(range(len(vecs)), 2):
        e = canon(inner(vecs[i], vecs[j]))
        eqs.setdefault(e, 0); eqs[e] += 1
    return (d - 1) * nreps, sorted(eqs), d - 1

def affine(d, mults, conj_too=False):
    G = []
    for a in mults:
        for b in range(d):
            pi = [(a * k + b) % d for k in range(d)]
            G.append((pi, False))
            if conj_too: G.append((pi, True))
    return G

def main():
    which = sys.argv[1]
    if which == "g21": nv, eqs, D = system(7, affine(7, [1, 2, 4]), 1)
    elif which == "z14": nv, eqs, D = system(7, affine(7, [1], True), 1)
    elif which == "c3": nv, eqs, D = system(3, affine(3, [1]), 2)      # d=3, Z3, x0 + 2 orbits
    elif which == "c3k": nv, eqs, D = system(3, affine(3, [1], True), 1)  # d=3, Z3 x <K>, x0 + 1 orbit
    else: raise SystemExit("unknown")
    out = [f"{nv} {len(eqs)} {D}"]
    for e in eqs:
        s = [str(len(e))]
        for t in e:
            s.append(str(len(t)) + "".join(f" {k} {c}" for k, c in t))
        out.append("  ".join(s))
    print("\n".join(out))

if __name__ == "__main__":
    main()
