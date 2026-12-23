"""Antiunitary involutions of an endpoint ETF of N = d^2-d+1 lines in C^d (independent re-derivation).

g = P_sigma K (diagonal gauge), sigma an involution with t fixed points, c = (d-t)/2 two-cycles.
g fixes f = 2c+1 lines.  Fixed vectors (|x_k| = 1): eps in {+-1} on the fixed points of sigma,
(e^{ia}, e^{-ia}) on each two-cycle.  <x_i,x_j> = 2 sum_m cos(a_i^m - a_j^m) + eps_i.eps_j is real,
so equals s_ij*sqrt(d-1) with s_ij = +-1.  With u_i = (cos a_i^m, sin a_i^m)_m in R^{2c},
  2 u_i.u_j = s_ij sqrt(d-1) - eps_i.eps_j  (i != j),   2 u_i.u_i = 2c.
2c+1 vectors in R^{2c}: det(2 Gram) = 0 is necessary.

det(2 Gram) = det(A + sqrt(d-1) S) with A = 2c I - offdiag(eps eps^T), S = (s_ij), lies in Z[sqrt(d-1)].
For d-1 not a square, Z[sqrt(d-1)] -> F_P, sqrt(d-1) -> w (w^2 = d-1 mod P) is a ring homomorphism,
so det mod P != 0 proves det != 0.  We test every (eps, s), eps normalised by eps_i[last] = +1
(x_i -> -x_i flips the signs s_i*, which are all enumerated anyway).

usage: python antiunitary-det.py d t P     (d-1 a square: then w = sqrt(d-1) exactly, a control)
prints the number of (eps, s) with det = 0 mod P.
"""
import sys, itertools
import numpy as np

def modpow(a, e, P):
    r = np.ones_like(a); b = a % P
    while e:
        if e & 1: r = r * b % P
        b = b * b % P; e >>= 1
    return r

def detmod(A, P):
    A = A.copy() % P; B, n, _ = A.shape
    det = np.ones(B, dtype=np.int64); ar = np.arange(B)
    for col in range(n):
        nz = A[:, col:, col] != 0
        has = nz.any(1); det[~has] = 0
        idx = np.argmax(nz, 1) + col
        sw = idx != col
        rc = A[ar, col, :].copy(); ri = A[ar, idx, :].copy()
        A[ar, col, :] = ri; A[ar, idx, :] = rc
        det[sw] = (P - det[sw]) % P
        piv = A[:, col, col]
        det = det * piv % P
        inv = modpow(np.where(piv == 0, 1, piv), P - 2, P)
        for r in range(col + 1, n):
            fac = A[:, r, col] * inv % P
            A[:, r, :] = (A[:, r, :] - fac[:, None] * A[:, col, :]) % P
    return det

def sqrtmod(a, P):
    for w in range(P):
        if w * w % P == a % P: return w
    return None

def main():
    d, t, P = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    c = (d - t) // 2; f = 2 * c + 1
    r = int(round((d - 1) ** 0.5))
    if r * r == d - 1:
        w = r % P; print("control: d-1 square, w =", r)
    else:
        assert pow(d - 1, (P - 1) // 2, P) == 1, "d-1 is not a square mod P"
        w = sqrtmod(d - 1, P)
    assert (w * w - (d - 1)) % P == 0
    pairs = list(itertools.combinations(range(f), 2)); npair = len(pairs)
    # all sign matrices S as a batch
    bits = ((np.arange(2 ** npair)[:, None] >> np.arange(npair)) & 1)
    S = np.zeros((2 ** npair, f, f), dtype=np.int64)
    for k, (i, j) in enumerate(pairs):
        S[:, i, j] = S[:, j, i] = 1 - 2 * bits[:, k]
    nfree = t - 1
    zero = 0; total = 0
    CH = 1 << 16
    for epsbits in range(2 ** (nfree * f)):
        eps = np.ones((f, t), dtype=np.int64)
        for i in range(f):
            for j in range(nfree):
                if (epsbits >> (i * nfree + j)) & 1: eps[i, j] = -1
        E = eps @ eps.T
        A = -E.copy(); np.fill_diagonal(A, 2 * c)
        for s0 in range(0, len(S), CH):
            M = (A[None] + w * S[s0:s0 + CH]) % P
            dm = detmod(M, P)
            zero += int((dm == 0).sum()); total += len(dm)
    print(f"d={d} t={t} c={c} f={f} P={P} w={w}: combinations {total}, det = 0 mod P: {zero}")

if __name__ == "__main__":
    main()
