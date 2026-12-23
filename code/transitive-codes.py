"""Transitive endpoint ETFs, d<=1000: the ternary cyclic codes used in Lemmas (codes) and (pairs), d = 521, 563, 656, 719, 767.
See the section "Transitive symmetry groups for d<=1000".  Loads transitive-exclusion.py from the same folder.

  python transitive-codes.py words d,P [d,P ...]   for each nontrivial minimal ideal I of F_3[x]/(x^P-1): the weight of its
                                                    generator h=(x^P-1)/f and a word of I whose weight is not in K_3(d)
  python transitive-codes.py pairs                  Lemma (pairs) for d=563, P=61: for each I and each u in I\\0 a word c in I
                                                    with wt(c)+wt(uc) not in K_3(563) (about 5 minutes)

K_3(d) is the set of k such that an element of order 3 outside M with k cycles of length 3 on the lines is allowed by
Lemma elt (the function F_q of transitive-exclusion.py).  Needs Python 3, NumPy, SymPy.
Usage for the paper: words 767,79 656,79 719,31 521,97 563,61 ; pairs.
"""
import sys, os, random, itertools, importlib.util
import numpy as np
from sympy import Poly, symbols, n_order
_spec = importlib.util.spec_from_file_location('tex', os.path.join(os.path.dirname(os.path.abspath(__file__)), 'transitive-exclusion.py'))
tex = importlib.util.module_from_spec(_spec); _spec.loader.exec_module(tex)
x = symbols('x')

def K3(d):
    N = d*d-d+1
    return sorted(set((d-t)//3 for t, _ in tex.F_q(d, 3, N)))

def ideals(P):
    F = Poly(x**P-1, x, modulus=3)
    return F, [g for g, _ in F.factor_list()[1] if g.degree() > 1]

def words(d, P, seed=1):
    random.seed(seed); K = set(K3(d)); F, fs = ideals(P)
    print(f'd={d} P={P} ord_P(3)={n_order(3,P)} nontrivial minimal ideals={len(fs)} K_3(d)={sorted(K)}')
    for g in fs:
        h = F.quo(g); wh = sum(1 for v in h.all_coeffs() if int(v) % 3)
        found = None
        for _ in range(2000):
            a = Poly([random.randrange(3) for _ in range(g.degree())], x, modulus=3)
            if a.is_zero: continue
            w = sum(1 for v in (a*h).rem(F).all_coeffs() if int(v) % 3)
            if w not in K: found = w; break
        print(f'   dim {g.degree()}: wt(h)={wh}{"" if wh in K else " (not in K_3)"}; word of weight {found} not in K_3')

def vec(p, P):
    v = np.zeros(P, np.int64)
    for i, c in enumerate(reversed(p.all_coeffs())): v[i % P] = (v[i % P]+int(c)) % 3
    return v

def pairs(d=563, P=61):
    K = np.zeros(4*d, bool); K[K3(d)] = True
    F, fs = ideals(P); ok = True
    for f in fs:
        k = f.degree(); hv = vec(F.quo(f), P)
        B = np.array([np.roll(hv, i) for i in range(k)], np.int64)                  # basis x^i h of I
        U = (np.array(list(itertools.product(range(3), repeat=k)), np.int64)[1:] @ B) % 3   # all nonzero elements of I
        left = np.ones(len(U), bool); tried = 0; rng = np.random.default_rng(0)
        while left.any() and tried < 200:
            c = U[rng.integers(len(U))]; tried += 1
            circ = np.array([np.roll(c, i) for i in range(P)], np.int64)           # row vector u -> u*c
            tot = np.count_nonzero(c)+np.count_nonzero((U[left] @ circ) % 3, axis=1)
            idx = np.nonzero(left)[0]; left[idx[~K[tot]]] = False
        print(f'f={f.as_expr()} | u left={int(left.sum())} | words c used={tried}', flush=True)
        ok &= not left.any()
    print('ALL OK' if ok else 'FAIL')

if __name__ == '__main__':
    if sys.argv[1] == 'words':
        for a in sys.argv[2:]: words(*map(int, a.split(',')))
    elif sys.argv[1] == 'pairs': pairs()
