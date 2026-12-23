"""Numerical cross-check: equation file values vs. inner products computed from explicit matrices."""
import sys, numpy as np
def parse(fn):
    tok = open(fn).read().split(); p = 0
    def nx():
        nonlocal p; p += 1; return int(tok[p-1])
    nv, ne, D = nx(), nx(), nx(); eqs = []
    for _ in range(ne):
        e = []
        for _ in range(nx()):
            e.append([(nx(), nx()) for _ in range(nx())])
        eqs.append(e)
    return nv, eqs
def evals(eqs, th):
    return np.array([abs(sum(np.exp(1j*sum(c*th[k] for k, c in t)) for t in e))**2 for e in eqs])
rng = np.random.default_rng(7)
for name, d, mults, conj, nreps in [("g21", 7, [1,2,4], False, 1), ("z14", 7, [1], True, 1), ("c3", 3, [1], False, 2), ("c3k", 3, [1], True, 1)]:
    nv, eqs = parse(name + ".eq")
    for trial in range(3):
        th = rng.uniform(0, 2*np.pi, nv)
        reps = [np.concatenate([[1], np.exp(1j*th[(d-1)*r:(d-1)*(r+1)])]) for r in range(nreps)]
        vecs = [np.ones(d, complex)]
        for y in reps:
            for a in mults:
                for b in range(d):
                    M = np.zeros((d, d))
                    for k in range(d): M[(a*k+b) % d, k] = 1
                    vecs.append(M @ y)
                    if conj: vecs.append(M @ y.conj())
        direct = sorted(set(np.round([abs(np.vdot(vecs[i], vecs[j]))**2 for i in range(len(vecs)) for j in range(i)], 9)))
        fromeq = sorted(set(np.round(evals(eqs, th), 9)))
        print(name, trial, len(vecs), "values direct", len(direct), "from eq", len(fromeq), "same set:", direct == fromeq)
