# Checks for paper/conjecture.tex, Theorem 2 (ETFs from abelian planar difference sets are infinitesimally rigid).
#  (1) rank of the full linearised system in the phases, d <= 8: the kernel must have the trivial dimension d + N - 1.
#  (2) exact: for a frequency with |L| = L, the kernel is {t : t_k - t_a is constant on cosets of L}; dimension must be 1.
import numpy as np
from sympy import divisors
def diffset(d):
    """planar difference set of size d in Z_N by backtracking (0,1 in D); d - 1 a prime power"""
    N = d*d - d + 1; D = [0, 1]; used = {1, N-1}
    def rec(s):
        if len(D) == d: return True
        for x in range(s, N):
            new = []; ok = True
            for g in D:
                y = (x-g) % N
                if y in used or N-y in used or y in new or N-y in new or 2*y == N: ok = False; break
                new += [y, N-y]
            if ok:
                D.append(x); used.update(new)
                if rec(x+1): return True
                D.pop(); used.difference_update(new)
        return False
    assert rec(2); return D
def full_kernel(D, N):
    d = len(D); R = np.exp(2j*np.pi*np.outer(D, range(N))/N); G = R.conj().T @ R; rows = []
    for i in range(N):
        for j in range(i+1, N):
            v = np.zeros((d, N)); w = np.imag(np.conj(G[i, j])*np.conj(R[:, i])*R[:, j])
            v[:, j] = w; v[:, i] = -w; rows.append(v.ravel())
    A = np.array(rows); s = np.linalg.eigvalsh(A.T @ A)
    return int((s < 1e-7*s[-1]).sum()), s[s >= 1e-7*s[-1]].min()/s[-1]
def rank_mod(rows, d, p=2147483629):
    M = [r[:] for r in rows]; r = 0
    for c in range(d):
        q = next((i for i in range(r, len(M)) if M[i][c] % p), None)
        if q is None: continue
        M[r], M[q] = M[q], M[r]; inv = pow(M[r][c], -1, p); M[r] = [x*inv % p for x in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c]:
                f = M[i][c]; M[i] = [(x-f*y) % p for x, y in zip(M[i], M[r])]
        r += 1
    return r
def coset_kernel(D, N, L):
    d = len(D); F = {0: [0]*d}
    for k in range(d):
        for a in range(d):
            if k != a: v = [0]*d; v[k] = 1; v[a] = -1; F[(D[k]-D[a]) % N] = v
    assert len(F) == N
    rows = {tuple(x-y for x, y in zip(F[z], F[(z+N//L) % N])) for z in range(N)}
    return d - rank_mod([list(r) for r in rows if any(r)], d)
for d in (3, 4, 5, 6, 8, 9, 10, 12):
    D = diffset(d); N = d*d - d + 1
    msg = f'd={d} N={N} D={D} kernel dim by |L|: ' + str({L: coset_kernel(D, N, L) for L in divisors(N) if L > 1})
    if d <= 8:
        k, gap = full_kernel(D, N); msg += f'; full kernel {k}, trivial {d+N-1}, relative gap {gap:.1e}'
    print(msg, flush=True)
