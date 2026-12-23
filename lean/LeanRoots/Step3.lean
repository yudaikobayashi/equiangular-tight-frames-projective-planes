import Mathlib

/-!
# Step 3 of Theorem 4 (multipliers): the linear-algebra count

If the linear forms `ρ a` (`a : Fin d`) separate the points of `V`, and every
`ℓ ∈ M` (a finite set of nonzero scalars) permutes them up to the index map
`σ ℓ`, i.e. `ℓ • ρ a = ρ (σ ℓ a)`, then `dim V * |M| ≤ d`.
-/

namespace LeanRoots

open Module Submodule

theorem dim_mul_card_le {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V]
    {d : ℕ} (ρ : Fin d → Module.Dual K V) (hsep : ∀ v : V, (∀ a, ρ a v = 0) → v = 0)
    (M : Finset K) (hM0 : (0:K) ∉ M) (σ : K → Fin d → Fin d)
    (hσ : ∀ ℓ ∈ M, ∀ a, ℓ • ρ a = ρ (σ ℓ a)) :
    Module.finrank K V * M.card ≤ d := by
  classical
  obtain ⟨b, hbt, -, htb, hli⟩ :=
    exists_linearIndepOn_id_extension (K := K) (linearIndepOn_empty K id)
      (Set.empty_subset (Set.range ρ))
  have hfin : b.Finite := (Set.finite_range ρ).subset hbt
  set B := hfin.toFinset with hB
  have memB : ∀ x, x ∈ B ↔ x ∈ b := fun x => hfin.mem_toFinset
  -- Step A: dim V ≤ |B|
  have hA : Module.finrank K V ≤ B.card := by
    let f : V →ₗ[K] (B → K) := LinearMap.pi (fun x : B => (x.1 : Module.Dual K V))
    have hinj : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro v hv
      apply hsep
      intro a
      have hb0 : ∀ x ∈ b, x v = 0 := fun x hx => by
        have := congrFun hv ⟨x, (memB x).2 hx⟩
        simpa [f] using this
      have hle : span K b ≤ LinearMap.ker (Module.Dual.eval K V v) := by
        rw [span_le]
        intro x hx
        simpa using hb0 x hx
      have := hle (htb ⟨a, rfl⟩)
      simpa using this
    have := LinearMap.finrank_le_finrank_of_injective hinj
    simpa [Module.finrank_fintype_fun_eq_card] using this
  -- Step B: |M| * |B| ≤ d
  have hB' : M.card * B.card ≤ d := by
    let g : K × Module.Dual K V → Module.Dual K V := fun p => p.1 • p.2
    have hinj : Set.InjOn g (M ×ˢ B : Finset _) := by
      rintro ⟨ℓ, x⟩ hx ⟨ℓ', y⟩ hy hxy
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hx hy
      have hxb : x ∈ b := (memB x).1 hx.2
      have hyb : y ∈ b := (memB y).1 hy.2
      have hℓ : ℓ ≠ 0 := fun h => hM0 (h ▸ hx.1)
      have hxy' : ℓ • x = ℓ' • y := hxy
      by_cases hxyeq : x = y
      · subst hxyeq
        have hx0 : x ≠ 0 := by simpa using hli.ne_zero hxb
        have : ℓ = ℓ' := smul_left_injective K hx0 hxy'
        rw [this]
      · exfalso
        have hxs : x = (ℓ⁻¹ * ℓ') • y := by
          rw [mul_smul, ← hxy', smul_smul, inv_mul_cancel₀ hℓ, one_smul]
        apply hli.notMem_span hxb
        have hmem : (ℓ⁻¹ * ℓ') • y ∈ span K (id '' (b \ {x})) :=
          smul_mem _ _ (subset_span
            ⟨y, ⟨hyb, fun h => hxyeq (Set.mem_singleton_iff.1 h).symm⟩, rfl⟩)
        rwa [← hxs] at hmem
    have hsub : (M ×ˢ B).image g ⊆ Finset.univ.image ρ := by
      intro z hz
      obtain ⟨⟨ℓ, x⟩, hp, rfl⟩ := Finset.mem_image.1 hz
      rw [Finset.mem_product] at hp
      obtain ⟨a, rfl⟩ := hbt ((memB x).1 hp.2)
      exact Finset.mem_image.2 ⟨σ ℓ a, Finset.mem_univ _, (hσ ℓ hp.1 a).symm⟩
    calc M.card * B.card = ((M ×ˢ B).image g).card := by
          rw [Finset.card_image_of_injOn hinj, Finset.card_product]
      _ ≤ (Finset.univ.image ρ).card := Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_image_le
      _ = d := by simp
  calc Module.finrank K V * M.card ≤ B.card * M.card := Nat.mul_le_mul_right _ hA
    _ = M.card * B.card := Nat.mul_comm _ _
    _ ≤ d := hB'

end LeanRoots
