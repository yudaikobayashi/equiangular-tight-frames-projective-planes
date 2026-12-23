# verify2: independent re-implementation (does not read ../theory code).
from fractions import Fraction
from itertools import permutations, combinations

def factor(n):
    f = {}; q = 2
    while q * q <= n:
        while n % q == 0:
            f[q] = f.get(q, 0) + 1; n //= q
        q += 1
    if n > 1: f[n] = f.get(n, 0) + 1
    return f

def order(a, p):
    a %= p; k = 1; x = a
    while x != 1:
        x = x * a % p; k += 1
    return k

def subgroup(a, p):
    s = {1}; x = a % p
    while x != 1:
        s.add(x); x = x * a % p
    return s

def T_of(d, p):
    n = d - 1
    T = set(range(1, p))
    for q in factor(n):
        T &= subgroup(q, p)
    return T

def orbits(T, p):
    seen = set(); orbs = []
    for g in range(1, p):
        if g in seen: continue
        o = sorted({g * t % p for t in T})
        seen |= set(o); orbs.append(o)
    return orbs

def enum_types(d, p):
    """All multisets E (as count vector length p) with tE=E for t in T,
    sum of elements 0 (mod p), and autocorrelation E*E^(-1) = n + m Z_p."""
    n = d - 1; N = d * d - d + 1; m = N // p
    T = T_of(d, p); w = len(T); orbs = orbits(T, p); s = len(orbs)
    res = []
    # choose k_1..k_s, k_0 determined; prune on sum k_i(k_i-1)
    ks = [0] * s
    def rec(i, rem_d, rem_q):
        # rem_d = d - w*sum(k chosen) ; rem_q = (m-1) - w*sum k(k-1)
        if rem_d < 0 or rem_q < 0: return
        if i == s:
            k0 = rem_d
            if k0 * (k0 - 1) != rem_q: return
            E = [0] * p; E[0] = k0
            for kk, o in zip(ks, orbs):
                for g in o: E[g] += kk
            res.append((k0, tuple(ks), E))
            return
        k = 0
        while w * k <= rem_d and w * k * (k - 1) <= rem_q:
            ks[i] = k
            rec(i + 1, rem_d - w * k, rem_q - w * k * (k - 1))
            k += 1
        ks[i] = 0
    rec(0, d, m - 1)
    good = []
    for k0, kv, E in res:
        assert sum(E) == d
        if sum(g * E[g] for g in range(p)) % p != 0: continue
        ok = all(sum(E[h] * E[(h + g) % p] for h in range(p)) == m for g in range(1, p))
        ok = ok and sum(E[h] * E[h] for h in range(p)) == n + m
        if ok: good.append((k0, kv, E))
    return dict(n=n, N=N, m=m, T=sorted(T), w=w, orbs=orbs, cand=len(res), types=good)

def values(E):
    v = []
    for g, c in enumerate(E): v += [g] * c
    return v

def A_brute(E, p):
    v = values(E); d = len(v); cnt = 0
    for a in range(d):
        for b in range(d):
            if b == a: continue
            for c in range(d):
                if c == a or c == b: continue
                if (2 * v[a] - v[b] - v[c]) % p == 0: cnt += 1
    return cnt

def A_formula(E, p):
    # sum over value x of 'a': E(x) * (#ordered pairs of distinct other positions with sum 2x)
    tot = 0
    for x in range(p):
        if E[x] == 0: continue
        Ep = E[:]; Ep[x] -= 1
        pairs = sum(Ep[s] * Ep[(2 * x - s) % p] for s in range(p)) - Ep[x]
        tot += E[x] * pairs
    return tot
