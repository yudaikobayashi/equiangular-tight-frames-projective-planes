# Do d²−d+1 equiangular vectors in C^d force a projective plane of order d−1?

An equiangular tight frame (ETF) of N = d²−d+1 vectors in C^d has the largest size possible below d². All known examples
come from abelian planar difference sets (König 1999; rediscovered by Xia, Zhou and Giannakis 2005), hence from projective planes
of order d−1. (König's paper was not available to us; the priority is as stated by Godsil and Roy, [arXiv:quant-ph/0511004](https://arxiv.org/abs/quant-ph/0511004).)

- **Conjecture A.** All of them do. This is equivalent to a positive answer to a question asked in 2024 by Iosue, Mooney,
  Ehrenberg and Gorshkov ([arXiv:2311.13479](https://arxiv.org/abs/2311.13479), Section 5: "Must the minimal design be a group?").
  The equivalence uses the theorem that all such ETFs are flat
  ([maximal-complex-etf-flat](https://github.com/yudaikobayashi/maximal-complex-etf-flat)).
- **Conjecture B.** If d²−d+1 equiangular vectors exist in C^d, then a projective plane of order d−1 exists.
  The first open case is 43 vectors in C^7.

The same question therefore appears in three subjects: minimal toric designs in quantum information (is the design a group?),
largest equiangular frames below size d² in frame theory, and projective planes in finite geometry. The flatness theorem joins
the first two; the conjecture is the step to the third.

What is proved here:

- **Rigidity** (`paper/conjecture.pdf`, Theorem 1). An ETF from an abelian planar difference set is infinitesimally rigid;
  up to equivalence it is an isolated point in the space of all such ETFs.
- **Transitive ETFs** (`paper/transitive.pdf`, Theorem 2). Conjecture A holds if the symmetry group is transitive on the vectors
  and every prime divisor of N is larger than d.
- **Transitive ETFs for d ≤ 1000** (`paper/transitive.pdf`, Theorems 9 and 18). If such an ETF with a transitive symmetry group exists
  in C^d, d ≤ 1000, then d−1 is a prime power. The proof uses a computer and Gordon's theorem on abelian planar difference sets;
  for d = 325, 677, 785, 901 it also uses the classification of finite simple groups.
- **Entries of prime order** (`paper/roots-of-unity.pdf`). If N = p is prime and all entries are p-th roots of unity, Conjecture B holds.
  Conjecture A holds for all d ≤ 41, using Huang and Schmidt's uniqueness of cyclic planes of order < 41 (and by hand for d = 3, 4, 6, 9).
  The proof uses Hall's multiplier theorem and Rédei's theorem on directions. In general, a counterexample to A of this kind would give
  a non-Desarguesian cyclic projective plane of order d−1 and a non-Desarguesian projective plane of prime order p.
- **Self-conjugate primes** (`paper/roots-of-unity.pdf`). If the Gram matrix lies in Z[ζ_m] and a prime divisor ℓ ∤ m of d−1 has a power
  ≡ −1 mod m, there is no such ETF. For example, none of the 343 vectors in C^19 has entries that are roots of unity of 7-power order.
  When the exponent of ℓ in d−1 is odd and the entries themselves (scaled to modulus 1) lie in Z[ζ_m], this follows from Theorem 18
  of Sustik, Tropp, Dhillon and Heath (Linear Algebra Appl. 426 (2007), 619–635) and self-conjugacy; the example (ℓ = 3, exponent 2)
  is not of this kind.
- **Composite N** (`paper/roots-of-unity.pdf`, Section 4). For d ≤ 100 with N = d²−d+1 not prime, no such ETF has entries that are
  p-th roots of unity (p > 3 prime, up to phases); d = 19 is the corollary above (computer-assisted, two independent programs).
- **Roots of unity in C^7** (`paper/roots-of-unity.pdf`, Section 5). No ETF of 43 vectors in C^7 has entries that are m-th roots of unity
  (up to phases) when the 19-smooth part of m is at most 240 or divides 360 (computer-assisted, two independent programs).
- **Small cases** (`paper/transitive.pdf`). No such ETF in C^7 has a unitary symmetry of order 43, and none in C^11 (111 vectors)
  has one of order 37. The symmetry group of 43 such vectors in C^7 (antiunitary ones included) is cyclic of order 1, 2, 3, 6 or 7;
  the cases Z_7 ⋊ Z_3 and order 14 are excluded by an interval computation with directed rounding (`code/d7-symmetry/`).
  Order 7 is excluded as well by a GPU interval computation in
  [complex-etf-c7-43-symmetries](https://github.com/yudaikobayashi/complex-etf-c7-43-symmetries), so the order is 1, 2, 3 or 6.

The other proofs are by hand, except where a computer is mentioned. The conjectures are open; `paper/conjecture.pdf` lists the evidence and the reasons for caution.
Apart from the attributions above, we did not find these results in the literature we searched; the search did not include MathSciNet, zbMATH or Google Scholar.

> Most derivations and programs were made by AI (Claude, Anthropic) under the author's direction. Not peer reviewed.

## Contents

- `paper/conjecture.tex`, `.pdf` — the conjectures, the evidence, and the rigidity theorem.
- `paper/transitive.tex`, `.pdf` — ETFs with a transitive symmetry group.
- `paper/roots-of-unity.tex`, `.pdf` — ETFs whose entries are roots of unity of prime order.
- `lean/` — Lean 4 (Mathlib) proof of the multiplier theorem (Theorem 4 of `paper/roots-of-unity.pdf`), with Hall's multiplier theorem
  as a hypothesis: `lake exe cache get`, then `lake build`; `AxiomCheck.lean` prints the axioms used.
- `code/rigidity-check.py` — numerical check of the rigidity theorem for small d (NumPy, SymPy).
- `code/transitive-survey.py` — which d are settled for transitive ETFs (Python 3).
- `code/transitive-exclusion.py` — the case check for transitive ETFs with d ≤ 300 (Python 3, NumPy, SymPy).
- `code/transitive-exclusion-1000.py`, `code/transitive-codes.py` — the further tests for 300 < d ≤ 1000 (Theorem 18).
- `code/composite-n/` — the checks for composite N (Python).
- `code/d7-roots/` — the searches for roots of unity in C^7 (C++, Python).
- `code/d7-symmetry/` — the symmetry computations for C^7 (C, Python; `make-table.py` writes the table `interval-bb.c` reads).
- `code/prime-roots-check.cpp` — the check for d = 9, 18, 28 (C++).
- `code/*.out` — their outputs.

## License

Text and papers: CC BY 4.0. Code: MIT (`code/LICENSE`). See `LICENSE`.
