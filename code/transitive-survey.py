# For 3 <= d <= B with d-1 not a prime power: which d are settled for transitive endpoint ETFs in C^d (N = d^2-d+1)?
#   selfconj : Corollary 3 applies (prime p > d dividing N, prime l with v_l(d-1) odd and ord_p(l) even)
#   BR       : all primes of N exceed d, so Theorem 2 gives a plane of order d-1, excluded by Bruck-Ryser
#   abelian  : all primes of N exceed d; Theorem 2 reduces to an abelian planar difference set of order d-1
#   open     : none of these
# usage: python transitive-survey.py [B]
import sys
from math import isqrt
def fac(n):
    f, q = {}, 2
    while q * q <= n:
        while n % q == 0: f[q] = f.get(q, 0) + 1; n //= q
        q += 1
    if n > 1: f[n] = f.get(n, 0) + 1
    return f
def order(a, p):
    e, x = 1, a % p
    while x != 1: x = x * a % p; e += 1
    return e
def sum_two_squares(n): return all(e % 2 == 0 for q, e in fac(n).items() if q % 4 == 3) if n > 1 else True
B = int(sys.argv[1]) if len(sys.argv) > 1 else 80
opn = []
for d in range(3, B + 1):
    n, N = d - 1, d * d - d + 1
    if len(fac(n)) == 1: continue
    f = fac(N)
    sc = [(p, l) for p in f if p > d for l, e in fac(n).items() if e % 2 and l != p and order(l, p) % 2 == 0]
    if sc: st = 'selfconj p=%d l=%d' % sc[0]
    elif all(p > d for p in f): st = 'BR' if n % 4 in (1, 2) and not sum_two_squares(n) else 'abelian'
    else: st = 'open'; opn.append(d)
    print(d, N, f, st)
print('open:', opn)
