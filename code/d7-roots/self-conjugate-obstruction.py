"""Proposition (self-conjugacy, two vectors) for d = 7, n = 6.

For l in {2, 3} write m = l^a m' with l not dividing m'. If l is unramified in Q(zeta_m)
(a <= 1 for l = 2, a = 0 for l = 3; note Q(zeta_{2m'}) = Q(zeta_{m'}) for odd m') and complex
conjugation fixes the primes above l (m' <= 2, or -1 is a power of l mod m'), then
alpha * conj(alpha) = 6 has no solution alpha in Z[zeta_m], since v_l(6) = 1 is odd.
Hence S_m is empty.

usage: python self-conjugate-obstruction.py A B   -> prints the m in [A, B] NOT covered
"""
import sys


def obstructed(m):
    for l in (2, 3):
        a, mp = 0, m
        while mp % l == 0:
            mp //= l
            a += 1
        if (l == 2 and a > 1) or (l == 3 and a > 0):
            continue  # l ramifies in Q(zeta_m): no parity argument
        if mp <= 2:
            return True
        x = 1
        for _ in range(mp):
            x = x * l % mp
            if x == mp - 1:
                return True
            if x == 1:
                break
    return False


if __name__ == "__main__":
    A, B = int(sys.argv[1]), int(sys.argv[2])
    print(" ".join(str(m) for m in range(A, B + 1) if not obstructed(m)))
