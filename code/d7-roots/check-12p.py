"""For m = 12p, count the Sym(7) x translation classes s of S_m whose reduction mod 12
is not in S_12 (exact arithmetic in Z[zeta_12] = Z[x]/(x^4 - x^2 + 1))."""
import sys

def in_S12(s):
    # sum_{a != b} x^{(s_a - s_b) mod 12} + 1 == 0 modulo Phi_12
    c = [0] * 12
    c[0] += 1
    for a in range(7):
        for b in range(7):
            if a != b:
                c[(s[a] - s[b]) % 12] += 1
    for i in range(11, 3, -1):  # reduce by x^4 = x^2 - 1
        v = c[i]; c[i] = 0
        c[i - 2] += v; c[i - 4] -= v
    return all(v == 0 for v in c[:4])

for fn in sys.argv[1:]:
    tot = bad = 0
    for line in open(fn):
        s = list(map(int, line.split()))
        tot += 1
        if not in_S12(s):
            bad += 1
    print(fn, 'classes', tot, 'not reducing into S_12:', bad)
