# Composite N (Section "Composite N" of paper/roots-of-unity.pdf)

Python 3, standard library only. Each program prints what is in the `.out` file of the same name.

- `table.py` — the pairs (d, p) with d ≤ 100, N = d²−d+1 not prime, p > 3 a prime divisor of N, that pass Proposition 1 (two vectors), de Launey's condition and the range of r.
- `types-ap.py` — the types of E allowed by the multiplier lemma and the autocorrelation condition, and the AP identity, for the remaining pairs.
- `delsarte33.py` — the Delsarte inequalities for (d, p) = (33, 7) with exact values of K_C.
- `misc-checks.py`, `sanity-rand.py` — further checks: the case (12, 19), and the Delsarte formula against a direct computation for random sets.
- `common.py` — shared functions.

These programs were written independently of the first ones used for the section; both give the same numbers.
