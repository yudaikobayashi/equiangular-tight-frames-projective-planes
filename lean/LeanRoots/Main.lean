import LeanRoots.Step12
import LeanRoots.Step3

/-!
# Theorem 4 (multipliers) of `roots-of-unity.tex`, combinatorial core

`X` is given by the normalised representatives `x̄` (coordinate sum `0`) of the
points of `X ⊂ F_p^d / F_p 𝟙`; `U` is their span.  Theorem 2(iv) of paper/roots-of-unity.tex enters as the
hypothesis that differences have distinct coordinates, Hall's multiplier theorem
as the hypothesis that `ℓ E` is a translate of `E` for the set `E` of
coordinates of a difference.
-/

namespace LeanRoots

open Finset

/-- From Hall: `ℓ E = E + g` and `∑ E = 0`, `d ≠ 0` in `K`, give a map `σ`
with `ℓ u a = u (σ a)`. -/
theorem perm_of_translate {K : Type*} [Field K] [DecidableEq K] {d : ℕ} (u : Fin d → K)
    (hu : Function.Injective u) (hsum : ∑ a, u a = 0) (hd : (d : K) ≠ 0)
    (ℓ g : K) (hℓ : ℓ ≠ 0)
    (h : univ.image (fun a => ℓ * u a) = univ.image (fun a => u a + g)) :
    ∃ σ : Fin d → Fin d, ∀ a, ℓ * u a = u (σ a) := by
  have inj1 : Set.InjOn (fun a => ℓ * u a) (univ : Finset (Fin d)) := by
    intro a _ b _ hab; exact hu (mul_left_cancel₀ hℓ hab)
  have inj2 : Set.InjOn (fun a => u a + g) (univ : Finset (Fin d)) := by
    intro a _ b _ hab; exact hu (add_right_cancel hab)
  have hs := congrArg (fun s : Finset K => ∑ e ∈ s, e) h
  simp only [sum_image inj1, sum_image inj2] at hs
  rw [← mul_sum, hsum, mul_zero, sum_add_distrib, hsum, zero_add, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hs
  have hg : g = 0 := by
    rcases mul_eq_zero.mp hs.symm with h' | h'
    · exact absurd h' hd
    · exact h'
  subst hg
  have : ∀ a, ∃ b, u b = ℓ * u a := by
    intro a
    have : ℓ * u a ∈ univ.image (fun a => u a + 0) := h ▸ mem_image_of_mem _ (mem_univ a)
    obtain ⟨b, -, hb⟩ := mem_image.mp this
    exact ⟨b, by simpa using hb⟩
  choose σ hσ using this
  exact ⟨σ, fun a => (hσ a).symm⟩

/-- Steps 1 and 2: one `σ` works for every element of `X`. -/
theorem uniform_sigma {K : Type*} [Field K] {d : ℕ} (X : Finset (Fin d → K))
    (hX0 : (0 : Fin d → K) ∈ X)
    (hcard : 1 + d * (d - 2) < X.card)
    (hinj : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Function.Injective (x - y))
    (ℓ : K)
    (hHall : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      ∃ σ : Fin d → Fin d, ∀ a, ℓ * (x - y) a = (x - y) (σ a)) :
    ∃ τ : Fin d → Fin d, ∀ x ∈ X, ∀ a, ℓ * x a = x (τ a) := by
  classical
  have h' : ∀ x y : X, ∃ σ : Fin d → Fin d, x ≠ y →
      ∀ a, ℓ * ((x : Fin d → K) - (y : Fin d → K)) a = ((x : Fin d → K) - (y : Fin d → K)) (σ a) := by
    intro x y
    by_cases hxy : x = y
    · exact ⟨id, fun h => absurd hxy h⟩
    · obtain ⟨σ, hσ⟩ := hHall x x.2 y y.2 (fun e => hxy (Subtype.ext e))
      exact ⟨σ, fun _ => hσ⟩
  choose σ hσ using h'
  have hne : ∀ x y : X, x ≠ y → (x : Fin d → K) ≠ y := fun x y h e => h (Subtype.ext e)
  have injX : ∀ x y : X, x ≠ y → Function.Injective ((x : Fin d → K) - (y : Fin d → K)) :=
    fun x y h => hinj x x.2 y y.2 (hne x y h)
  -- uniqueness of σ a
  have uniq : ∀ x y : X, x ≠ y → ∀ a b, ℓ * ((x : Fin d → K) - (y : Fin d → K)) a = ((x : Fin d → K) - (y : Fin d → K)) b →
      σ x y a = b := by
    intro x y h a b hb
    exact injX x y h ((hσ x y h a).symm.trans hb)
  have ht : ∀ a, ∃ c, ∀ x y : X, x ≠ y → σ x y a = c := by
    intro a
    refine step2 (fun x y => σ x y a) ?_ ?_ ?_
    · intro x y
      by_cases h : x = y
      · rw [h]
      · apply uniq x y h
        have := hσ y x (Ne.symm h) a
        simp only [Pi.sub_apply] at this ⊢
        linear_combination -this
    · intro x y z hxy hyz hxz
      exact step1 ((x : Fin d → K) - (y : Fin d → K)) ((y : Fin d → K) - (z : Fin d → K)) ((x : Fin d → K) - (z : Fin d → K))
        (injX x y hxy) (injX y z hyz) (injX x z hxz) (by abel) ℓ
        (σ x y) (σ y z) (σ x z) (hσ x y hxy) (hσ y z hyz) (hσ x z hxz) a
    · simpa [Fintype.card_coe] using hcard
  choose τ hτ using ht
  refine ⟨τ, fun x hx a => ?_⟩
  by_cases h0 : x = 0
  · subst h0; simp
  · have hxy : (⟨x, hx⟩ : X) ≠ ⟨0, hX0⟩ := fun e => h0 (congrArg Subtype.val e)
    have := hσ ⟨x, hx⟩ ⟨0, hX0⟩ hxy a
    rw [hτ a _ _ hxy] at this
    simpa using this

/-- **Theorem 4** (multiplier bound), combinatorial core:
`r · |M| ≤ d` with `r = dim span X`. -/
theorem multiplier_bound {K : Type*} [Field K] {d : ℕ} (X : Finset (Fin d → K))
    (hX0 : (0 : Fin d → K) ∈ X)
    (hcard : 1 + d * (d - 2) < X.card)
    (hinj : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Function.Injective (x - y))
    (M : Finset K) (hM0 : (0 : K) ∉ M)
    (hHall : ∀ ℓ ∈ M, ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      ∃ σ : Fin d → Fin d, ∀ a, ℓ * (x - y) a = (x - y) (σ a)) :
    Module.finrank K (Submodule.span K (X : Set (Fin d → K))) * M.card ≤ d := by
  classical
  have hτ : ∀ ℓ : K, ∃ τ : Fin d → Fin d, ℓ ∈ M → ∀ x ∈ X, ∀ a, ℓ * x a = x (τ a) := by
    intro ℓ
    by_cases hℓ : ℓ ∈ M
    · obtain ⟨τ, h⟩ := uniform_sigma X hX0 hcard hinj ℓ (hHall ℓ hℓ)
      exact ⟨τ, fun _ => h⟩
    · exact ⟨id, fun h => absurd h hℓ⟩
  choose τ hτ using hτ
  set U := Submodule.span K (X : Set (Fin d → K))
  -- Step 3: extend to the span
  have hspan : ∀ ℓ ∈ M, ∀ v ∈ U, ∀ a, ℓ * v a = v (τ ℓ a) := by
    intro ℓ hℓ v hv
    induction hv using Submodule.span_induction with
    | mem x hx => exact hτ ℓ hℓ x hx
    | zero => intro a; simp
    | add x y _ _ hx hy => intro a; simp [mul_add, hx a, hy a]
    | smul c x _ hx => intro a; simp only [Pi.smul_apply, smul_eq_mul]; rw [← hx a]; ring
  let ρ : Fin d → Module.Dual K U := fun a => (LinearMap.proj a).comp U.subtype
  refine dim_mul_card_le ρ ?_ M hM0 τ ?_
  · intro v hv
    ext a
    simpa [ρ] using hv a
  · intro ℓ hℓ a
    ext v
    simp only [ρ, LinearMap.smul_apply, LinearMap.comp_apply, Submodule.subtype_apply,
      LinearMap.proj_apply, smul_eq_mul]
    exact hspan ℓ hℓ v v.2 a

/-- **Theorem 4** with Hall's multiplier theorem as a hypothesis in its usual form:
for each difference `u = x - y` and `ℓ ∈ M`, the set `ℓ E` is a translate of `E`,
`E = {u_a}`. Representatives have coordinate sum `0`, `p ∤ d`, and `|X| = d² - d + 1`. -/
theorem multiplier_bound_hall {K : Type*} [Field K] [DecidableEq K] {d : ℕ} (hd2 : 2 ≤ d)
    (hd : (d : K) ≠ 0) (X : Finset (Fin d → K))
    (hX0 : (0 : Fin d → K) ∈ X)
    (hsum : ∀ x ∈ X, ∑ a, x a = 0)
    (hcard : X.card = d ^ 2 - d + 1)
    (hinj : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → Function.Injective (x - y))
    (M : Finset K) (hM0 : (0 : K) ∉ M)
    (hHall : ∀ ℓ ∈ M, ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ∃ g : K,
      univ.image (fun a => ℓ * (x - y) a) = univ.image (fun a => (x - y) a + g)) :
    Module.finrank K (Submodule.span K (X : Set (Fin d → K))) * M.card ≤ d := by
  refine multiplier_bound X hX0 ?_ hinj M hM0 ?_
  · rw [hcard]
    have : d * (d - 2) < d * (d - 1) := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    have e : d ^ 2 - d = d * (d - 1) := by
      rw [Nat.mul_sub, mul_one, sq]
    omega
  · intro ℓ hℓ x hx y hy hxy
    obtain ⟨g, hg⟩ := hHall ℓ hℓ x hx y hy hxy
    refine perm_of_translate (x - y) (hinj x hx y hy hxy) ?_ hd ℓ g
      (fun h => hM0 (h ▸ hℓ)) hg
    simp [Finset.sum_sub_distrib, hsum x hx, hsum y hy]

end LeanRoots
