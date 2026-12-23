# Do d²−d+1 equiangular vectors in C^d force a projective plane of order d−1?

An equiangular tight frame (ETF) of N = d²−d+1 vectors in C^d has the largest size possible below d². All known examples
come from abelian planar difference sets, hence from projective planes of order d−1.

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
- **Small cases** (`paper/transitive.pdf`). No such ETF in C^7 has a unitary symmetry of order 43, and none in C^11 (111 vectors)
  has one of order 37. The symmetry group of 43 such vectors in C^7 has order dividing 42.

The proofs are by hand. The conjectures are open; `paper/conjecture.pdf` lists the evidence and the reasons for caution.
The literature search did not include MathSciNet or zbMATH.

> Most derivations and programs were made by AI (Claude, Anthropic) under the author's direction. Not peer reviewed.

## Contents

- `paper/conjecture.tex`, `.pdf` — the conjectures, the evidence, and the rigidity theorem.
- `paper/transitive.tex`, `.pdf` — ETFs with a transitive symmetry group.
- `code/rigidity-check.py` — numerical check of the rigidity theorem for small d (NumPy, SymPy).
- `code/transitive-survey.py` — which d are settled for transitive ETFs (Python 3).
- `code/*.out` — their outputs.

## License

Text and papers: CC BY 4.0. Code: MIT (`code/LICENSE`). See `LICENSE`.
