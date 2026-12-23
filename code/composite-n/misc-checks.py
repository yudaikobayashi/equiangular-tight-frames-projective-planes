from common import *
from fractions import Fraction

# brute A for all (cross-check of A_formula for d=73,84)
for d, p in [(73, 7), (84, 19)]:
    R = enum_types(d, p)
    for k0, kv, E in R['types']:
        a1, a2 = A_formula(E, p), A_brute(E, p)
        assert a1 == a2
    print(f"({d},{p}) A brute == formula for all {len(R['types'])} types")

# (73,7) integrality
d, p = 73, 7; N = d*d-d+1; m = N//p; need = (d-2)*(m-1)
# sum_{x'!=x} A = d(d-1)(d-2)(m-1) ; (N-1-b)*52788 + b*53436 = (N-1)*need
b = Fraction((N-1)*(need-52788), 53436-52788)
print("(73,7): N-1 =", N-1, " b =", b)

# (73,7) and others: Theorem t:sc  (-1 in <l> for a prime l | n)
for d, p in [(24,7),(33,7),(57,31),(73,7),(84,19),(12,19),(37,43),(45,283),(93,199),(49,181)]:
    n = d-1
    sc = [q for q in factor(n) if (p-1) in subgroup(q, p)]
    print(f"({d},{p}) n={n} primes of n with -1 in <l> mod p: {sc}")

# (12,19) local classes
d, p = 12, 19
R = enum_types(d, p)
classes = {}
for k0, kv, E in R['types']:
    v = values(E)
    for a in range(d):
        z = int(v[a] == 0)
        same = sum(1 for c in range(d) if c != a and v[c] == v[a])
        al = sum(1 for b in range(d) for c in range(d) if len({a,b,c}) == 3 and (2*v[a]-v[b]-v[c]) % p == 0)
        be = sum(1 for b in range(d) for c in range(d) if len({a,b,c}) == 3 and (2*v[b]-v[a]-v[c]) % p == 0)
        classes.setdefault((z, same, al, be), 0)
        classes[(z, same, al, be)] += 1
print("(12,19) local classes (zero?, same, alpha, beta):", sorted(classes))
# solve linear system with Fractions: unknowns n_cls
cls = sorted(classes)
N = d*d-d+1; m = N//p
rows = [[1]*len(cls), [c[1] for c in cls], [c[2] for c in cls], [c[3] for c in cls]]
rhs = [N-1, (d-1)*(m-1), (d-1)*(d-2)*(m-1), (d-1)*(d-2)*(m-1)]
# also rho_a uniform: #{x': rho_a(u)=0} = m-1  (lambda=(a,b) minus 0? not a column difference) -> not used
import itertools
M = [[Fraction(x) for x in r] + [Fraction(b)] for r, b in zip(rows, rhs)]
nv = len(cls)
# Gaussian elimination
r = 0; piv = []
for c in range(nv):
    pr = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
    if pr is None: continue
    M[r], M[pr] = M[pr], M[r]
    M[r] = [x / M[r][c] for x in M[r]]
    for i in range(len(M)):
        if i != r and M[i][c] != 0:
            M[i] = [x - M[i][c]*y for x, y in zip(M[i], M[r])]
    piv.append(c); r += 1
print("   rank", r, "of", nv, "unknowns; solution:", {cls[c]: M[i][-1] for i, c in enumerate(piv)})
