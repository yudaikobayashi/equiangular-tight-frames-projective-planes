"""Transitive endpoint ETFs, d<=1000: the tests of transitive-exclusion.py (loaded unchanged from the same folder)
plus four further tests, applied only to the cases (d, |M|, type of A) with |M|>1 that the original tests leave over.

  python transitive-exclusion-1000.py LO HI [I K]              print one line per d (d = I mod K), like the original
  python transitive-exclusion-1000.py LO HI I K --out DIR      write DIR/<d>.out per d (via a .tmp file), skip d already done
  python transitive-exclusion-1000.py --cat DIR FILE           concatenate DIR/*.out in order of d into FILE

Output line: d, N, factorisation of N, OK or LEFT [values of |M|], and the dict of reasons of the original program,
in which a 'LEFT ...' entry is replaced by the reason of an added test if one applies.  With --out a field cpu=<seconds>
is appended; --cat drops it.

Added tests (A = dual of M, n = d-1, r = N/|M|, D and m_c as in Lemma lem:D):
  descent p=..    Lemma sc' (Lemma descent): for a prime p | |M| let Q = prod l^(v_l(n)/2) over the primes l | n of even
                  order mod p.  The image E of D in Z_p is c*Z_p + Q*E' with 1<=c<Q, gcd(c,Q)=1, E'>=0, |E'| = s = (d-pc)/Q,
                  |psi(E')|^2 = n' = n/Q^2 for psi != 1; so sum E'(x)^2 = (s^2+(p-1)n')/p is an integer in
                  [ceil(s^2/p), s^2] of the parity of s.  Excluded if no c survives.
  oneclass m=..   Theorem D: if |M| = p is prime, c = 1 is the only survivor of the descent test and n' = s^2, then
                  D = A + Qs[g], there is exactly one class of size >= 2, of size m = 1+Qs, and C^m has a transitive
                  endpoint ETF; excluded by Theorem 9 (thm:300) if m-1 is not a prime power and m <= 300.
  creg q=..       Lemma elt (a) with Lemma cls, Lemma hall and Lemma sylow: if no element of prime order q of C\\M
                  (C = C_G(M)) can fix an element of X (i.e. no t of type 'fix' in F_q with |M| | t^2-t+1; q runs over the
                  primes dividing N if n is not a square, over all primes <= d if n is a square), C is semiregular on X and
                  |C/M| divides r.  Then for q | r with q not dividing |M|*|Aut M| and v_q(r) <= 2: if 1 is the only divisor
                  of r/q^v_q(r) that is 1 mod q, the Sylow q-subgroup of G lies in C, is normal and abelian, against Lemma sylow.
  NC-cauchy p=..  Test (5) of the paper (Lemma sylow, for n not a square), where an orbit of C/M of length s lies in one class
                  (Lemma cls), so s(s-1) <= r-1 and also s <= max m_c <= d/a + sqrt((a-1)/a*(d+r-1-d^2/a)), a = |A|
                  (Cauchy-Schwarz from sum m_c = d, sum m_c^2 = d+r-1), computed in exact integers.
Order: descent, oneclass, creg, NC-cauchy.  Needs Python 3, NumPy, SymPy.
"""
import sys, os, time, importlib.util
from math import gcd, isqrt
from sympy import factorint, divisors, n_order, primerange, isprime

_here = os.path.dirname(os.path.abspath(__file__))
_spec = importlib.util.spec_from_file_location('te_orig', os.path.join(_here, 'transitive-exclusion.py'))
te = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(te)
sys.setrecursionlimit(100000)


# Speed only: te.multgroup closes the multiplier set H by a search with all |H| elements as generators, which costs
# |<H>|*|H| steps (about 3*10^9 for d=560).  Same set H, same subgroup <H>, closed one generator at a time.
def multgroup_fast(d, r, ex):
    n = d - 1; fn = factorint(n); H = {1}
    for k in range(1, len(fn) + 1):
        for S in te.itertools.combinations(fn, k):
            if te.prod(p ** fn[p] for p in S) > r:
                I = None
                for p in S:
                    P = set(); x = 1
                    while x not in P: P.add(x); x = x * p % ex
                    I = P if I is None else I & P
                H |= I
    G = {1}
    for h in H:
        if h in G: continue
        new = set(G); y = h
        while y not in G:  # G*<h> = union of the cosets G*h^j
            new |= {y * g % ex for g in G}; y = y * h % ex
        G = new
    return G
te.multgroup = multgroup_fast


# Speed only: the same maximum as te.maxv (max sum v_q(m_c!) with sum m_c <= d, sum m_c(m_c-1) <= B; only m_c = kq
# matter), by a knapsack over K = d//q units: g[t][v] = least sum m_c(m_c-1) with sum k <= t and value >= v.
def maxv_fast(q, d, B):
    import numpy as np
    K = d // q; V = te.vfact(d, q); INF = 1 << 62
    val = [0] + [te.vfact(k * q, q) for k in range(1, K + 1)]
    cost = [0] + [k * q * (k * q - 1) for k in range(1, K + 1)]
    g = [np.full(V + 1, INF, dtype=np.int64) for _ in range(K + 1)]
    for t in range(K + 1): g[t][0] = 0
    idx = np.arange(V + 1)
    for t in range(1, K + 1):
        best = g[t - 1].copy()
        for k in range(1, t + 1):
            if cost[k] > B: break
            cand = g[t - k][np.maximum(idx - val[k], 0)] + cost[k]
            np.minimum(best, cand, out=best)
        g[t] = best
    return int(np.nonzero(g[K] <= B)[0].max())
te.maxv = maxv_fast


def is_prime_power(x):
    return x > 1 and len(factorint(x)) == 1


# (6) Lemma descent for one prime p | |M|; returns None if not applicable (Q = 1), else the list of surviving (c, s, n')
def descent(d, p):
    n = d - 1; Q = 1
    for l, e in factorint(n).items():
        if n_order(l, p) % 2 == 0:
            assert e % 2 == 0  # guaranteed by the self-conjugacy test of the original program
            Q *= l ** (e // 2)
    if Q == 1: return None
    n1 = n // (Q * Q); out = []
    for c in range(1, Q):
        if gcd(c, Q) != 1 or d - p * c < 0 or (d - p * c) % Q: continue
        s = (d - p * c) // Q
        num = s * s + (p - 1) * n1
        if num % p: continue
        S2 = num // p
        if -(-s * s // p) <= S2 <= s * s and (S2 - s) % 2 == 0: out.append((c, s, n1, Q))
    return out


def descent_test(d, m):
    for p in factorint(m):
        sol = descent(d, p)
        if sol is not None and not sol: return f'descent p={p}'
    return None


# (7) Theorem D: one class of size >= 2
def oneclass_test(d, m):
    if not isprime(m): return None
    sol = descent(d, m)
    if not sol or len(sol) != 1: return None
    c, s, n1, Q = sol[0]
    if c != 1 or n1 != s * s: return None
    mm = 1 + Q * s; r = (d * d - d + 1) // m
    assert r == mm * mm - mm + 1
    if mm <= 300 and not is_prime_power(mm - 1): return f'oneclass m={mm}'
    return None


# (9) C = C_G(M) semiregular, then a normal abelian Sylow q-subgroup
def creg_test(d, m, tp):
    N = d * d - d + 1; r = N // m; n = d - 1
    qs = primerange(2, d + 1) if isqrt(n) ** 2 == n else factorint(N)
    for q in qs:
        if any(w == 'fix' and (t * t - t + 1) % m == 0 for t, w in te.F_q(d, q, N)): return None
    aut = te.autA(tp)
    for q, e in factorint(r).items():
        if m % q == 0 or aut % q == 0 or e > 2: continue
        rest = r // q ** e
        if all(x == 1 or x % q != 1 for x in divisors(rest)): return f'creg q={q}'
    return None


# (8) exact integer upper bound for max m_c: largest x with (a-1)x^2+(d-x)^2 <= (a-1)(d+r-1)
def max_class(d, r, a):
    S = d + r - 1
    x = (d + isqrt((a - 1) * (a * S - d * d))) // a
    assert (a - 1) * x * x + (d - x) ** 2 <= (a - 1) * S and not (a - 1) * (x + 1) ** 2 + (d - x - 1) ** 2 <= (a - 1) * S
    return x


# (8) the NC part of te.ntest, with the orbit length s also bounded by max m_c; only for n not a square
def nc_cauchy_test(d, m, tp):
    N = d * d - d + 1; r = N // m; pi = list(factorint(N)); aut = te.autA(tp)
    need = frozenset(p for p in factorint(r) if m % p and aut % p)
    if not need: return None
    maxm = max_class(d, r, m)
    opt = {(s, te.badset(ch, pi) & need) for s, ch in te.chains(d, pi)}
    for p in sorted(need, reverse=True):
        if not any(p in b and s * (s - 1) <= r - 1 and s <= maxm for s, b in opt): return f'NC-cauchy p={p}'
    return None


def extra(d, m, tp, sq):
    return descent_test(d, m) or oneclass_test(d, m) or creg_test(d, m, tp) or (None if sq else nc_cauchy_test(d, m, tp))


# same flow as the main block of the original program, then the added tests on what is left
def line(d):
    N, fN, sq, out = te.run(d); left = []
    for key, v in out.items():
        if v.startswith('LEFT'):
            m, tp = (1, []) if key == 1 else key
            w = None if sq else te.ntest(d, m, tp)
            if not w and m > 1: w = extra(d, m, list(tp), sq)
            if w: out[key] = w
            else: left.append(m)
    return f"{d} {N} {'*'.join(f'{p}^{e}' for p, e in fN.items())} {'OK' if not left else f'LEFT {left}'} {out}"


if __name__ == '__main__':
    a = sys.argv[1:]
    if a[0] == '--cat':
        rows = []
        for f in os.listdir(a[1]):
            if f.endswith('.out'):
                rows.append(open(os.path.join(a[1], f)).read().strip().rsplit(' cpu=', 1)[0])
        rows.sort(key=lambda x: int(x.split()[0]))
        with open(a[2], 'w') as f: f.write('\n'.join(rows) + '\n')
        sys.exit()
    outdir = a[a.index('--out') + 1] if '--out' in a else None
    if outdir: a = a[:a.index('--out')]; os.makedirs(outdir, exist_ok=True)
    lo, hi = int(a[0]), int(a[1]); i, k = (int(a[2]), int(a[3])) if len(a) > 3 else (0, 1)
    for d in range(lo, hi + 1):
        if d % k != i or len(factorint(d - 1)) == 1: continue
        if outdir:
            fn = os.path.join(outdir, f'{d}.out')
            if os.path.exists(fn): continue
            t0 = time.process_time(); s = line(d) + f' cpu={time.process_time() - t0:.1f}'
            with open(fn + '.tmp', 'w') as f: f.write(s + '\n')
            os.replace(fn + '.tmp', fn)
            print(s, flush=True)
        else:
            print(line(d), flush=True)
