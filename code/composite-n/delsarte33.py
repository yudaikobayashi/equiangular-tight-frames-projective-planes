from common import *
from fractions import Fraction
import cmath, itertools, random

def kc_counts(v, p, pattern):
    """pattern: multiset of nonzero values placed on distinct coordinates (others 0).
    Returns counts c[j] = #{y in C : y.v = j mod p}, C = all y with that value pattern."""
    d = len(v)
    # distinct assignments: ordered injective maps of pattern slots -> coords, divided by symmetry
    from collections import Counter
    cnt = [0] * p
    pc = Counter(pattern)
    sym = 1
    for k in pc.values():
        for i in range(2, k + 1): sym *= i
    for pos in itertools.permutations(range(d), len(pattern)):
        s = sum(pattern[i] * v[pos[i]] for i in range(len(pattern))) % p
        cnt[s] += 1
    assert all(c % sym == 0 for c in cnt)
    return [c // sym for c in cnt]

def re_value(cnt, p):
    """exact real part of sum_j cnt[j] zeta^j, assuming cnt constant on cosets of the QR subgroup (p=7)."""
    QR = {pow(x, 2, p) for x in range(1, p)}
    NQ = set(range(1, p)) - QR
    a = {cnt[j] for j in QR}; b = {cnt[j] for j in NQ}
    assert len(a) == 1 and len(b) == 1, "not invariant"
    a = a.pop(); b = b.pop()
    # sum zeta^QR + sum zeta^NQ = -1, both have real part -1/2 for p=3 mod 4
    return Fraction(cnt[0]) - Fraction(a + b, 2)

def num_value(cnt, p):
    return sum(c * cmath.exp(2j * cmath.pi * k / p) for k, c in enumerate(cnt))

if __name__ == "__main__":
    # --- sanity test of the Delsarte identity on a real example: d=3, N=p=7, X = F_7*(0,1,3)
    p, d = 7, 3
    X = [tuple(t * g % p for g in (0, 1, 3)) for t in range(p)]
    def bar(x):
        inv = pow(d, -1, p); s = sum(x) * inv % p
        return [(xi - s) % p for xi in x]
    for pattern in [(1,), (1, 2), (1, 1), (2, 3, 6)]:
        if len(pattern) > d: continue
        # direct
        C = set()
        for pos in itertools.permutations(range(d), len(pattern)):
            y = [0] * d
            for i, q in enumerate(pattern): y[pos[i]] = q
            C.add(tuple(y))
        lhs = sum(abs(sum(cmath.exp(2j * cmath.pi * sum(a * b for a, b in zip(y, bar(x))) / p) for x in X)) ** 2 for y in C) / len(X)
        rhs = len(C)
        for x in X:
            for x2 in X:
                if x == x2: continue
                u = [(a - b) % p for a, b in zip(x2, x)]
                rhs += num_value(kc_counts(bar(u), p, list(pattern)), p).real / len(X)
        print(f"sanity d=3 pattern {pattern}: |C|={len(C)} direct={lhs:.6f} formula={rhs:.6f}")

    # --- (33,7)
    d, p = 33, 7
    R = enum_types(d, p)
    types = {}
    for k0, kv, E in R['types']:
        types.setdefault(k0, []).append(E)
    patterns = {"C2": [2, 4, 6], "C3": [3, 4, 4, 6], "C1": [1, 4]}
    Kv = {}
    for name, pat in patterns.items():
        for k0 in sorted(types):
            Es = types[k0]
            assert len(Es) == 2
            vals = []
            for E in Es:
                cnt = kc_counts(values(E), p, pat)
                vals.append(re_value(cnt, p))
                # check numeric agreement
                assert abs(num_value(cnt, p).real - float(vals[-1])) < 1e-6
                Csize = sum(cnt)
            Kv[(name, k0)] = (vals[0] + vals[1]) / 2
            print(f"{name} |C|={Csize} k0={k0}: Re K(E+)={vals[0]}, Re K(E-)={vals[1]}, mean={Kv[(name,k0)]}")
        Kv[(name, 'size')] = Csize
    # B_0 = 2B9 - 594, B3 = 1650 - 3 B9 ; inequality |C| + sum_k B_k * meanK_k >= 0 as  const + coef*B9
    for name in patterns:
        const = Kv[(name, 'size')] + Kv[(name, 0)] * (-594) + Kv[(name, 3)] * 1650
        coef = Kv[(name, 0)] * 2 + Kv[(name, 3)] * (-3) + Kv[(name, 9)]
        print(f"{name}: {const} + ({coef}) B9 >= 0")
