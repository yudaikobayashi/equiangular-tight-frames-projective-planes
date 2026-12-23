import Mathlib

/-!
# Steps 1 and 2 of Theorem 4 (multipliers) of `roots-of-unity.tex`
-/

namespace LeanRoots

open Finset

/-- Step 1. `w = u + v`, all three injective, `ℓ • u a = u (σu a)` etc.
Then `σu a, σv a, σw a` are all equal or pairwise different. -/
theorem step1 {K ι : Type*} [Ring K] (u v w : ι → K)
    (hu : Function.Injective u) (hv : Function.Injective v) (hw : Function.Injective w)
    (hwuv : w = u + v) (ℓ : K) (σu σv σw : ι → ι)
    (hσu : ∀ a, ℓ * u a = u (σu a)) (hσv : ∀ a, ℓ * v a = v (σv a))
    (hσw : ∀ a, ℓ * w a = w (σw a)) (a : ι) :
    (σu a = σv a ∧ σv a = σw a) ∨ (σu a ≠ σv a ∧ σv a ≠ σw a ∧ σu a ≠ σw a) := by
  have key : w (σw a) = u (σu a) + v (σv a) := by
    rw [← hσw, ← hσu, ← hσv, hwuv, Pi.add_apply, mul_add]
  have hW : ∀ b, w b = u b + v b := fun b => by rw [hwuv, Pi.add_apply]
  by_cases h1 : σu a = σv a
  · left
    refine ⟨h1, ?_⟩
    have : w (σw a) = w (σv a) := by rw [key, hW, h1]
    exact (hw this).symm
  · right
    refine ⟨h1, ?_, ?_⟩
    · intro h2
      apply h1
      have : u (σu a) = u (σv a) := by
        have := key; rw [← h2, hW] at this; exact (add_right_cancel this).symm
      exact hu this
    · intro h3
      apply h1
      have : v (σv a) = v (σu a) := by
        have := key; rw [← h3, hW] at this; exact (add_left_cancel this).symm
      exact (hv this).symm

/-- Step 2. Edge colouring of a complete graph on `X` with colours in `C`,
every triangle monochromatic or rainbow, `1 + |C| (|C| - 2) < |X|`:
then all edges have one colour. -/
theorem step2 {X C : Type*} [Fintype X] [DecidableEq X] [Fintype C] [DecidableEq C]
    (col : X → X → C) (hsymm : ∀ x y, col x y = col y x)
    (htri : ∀ x y z, x ≠ y → y ≠ z → x ≠ z →
      (col x y = col y z ∧ col y z = col x z) ∨
      (col x y ≠ col y z ∧ col y z ≠ col x z ∧ col x y ≠ col x z))
    (hcard : 1 + Fintype.card C * (Fintype.card C - 2) < Fintype.card X) :
    ∃ c, ∀ x y, x ≠ y → col x y = c := by
  -- two edges at a vertex with the same colour force the third edge
  have two : ∀ x y z, x ≠ y → x ≠ z → y ≠ z → col x y = col x z → col y z = col x y := by
    intro x y z hxy hxz hyz h
    rcases htri y x z hxy.symm hxz hyz with ⟨h1, h2⟩ | ⟨h1, -, -⟩
    · rw [← h2, ← h1, hsymm]
    · exact absurd (by rw [hsymm, h]) h1
  have hX : 0 < Fintype.card X := by omega
  obtain ⟨y⟩ := Fintype.card_pos_iff.mp hX
  -- if all edges at `y` have colour `c`, every edge has colour `c`
  by_cases hstar : ∃ c, ∀ z, z ≠ y → col y z = c
  · obtain ⟨c, hc⟩ := hstar
    refine ⟨c, fun x z hxz => ?_⟩
    by_cases hx : x = y
    · subst hx; exact hc z (Ne.symm hxz)
    by_cases hz : z = y
    · subst hz; rw [hsymm]; exact hc x hx
    rw [two y x z (Ne.symm hx) (Ne.symm hz) hxz (by rw [hc x hx, hc z hz])]
    exact hc x hx
  push Not at hstar
  exfalso
  set k := Fintype.card C
  -- fibre of colour `c` at `y`
  let F : C → Finset X := fun c => univ.filter (fun z => z ≠ y ∧ col y z = c)
  have hF : ∀ c, (F c).card ≤ k - 2 := by
    intro c
    obtain ⟨w, hwy, hwc⟩ := hstar c
    let L : Finset X := insert y (F c)
    have hyF : y ∉ F c := by simp [F]
    have hL : L.card = (F c).card + 1 := card_insert_of_notMem hyF
    -- colour from `w` to points of `L` is injective and avoids `c`
    have memL : ∀ z ∈ L, z = y ∨ (z ≠ y ∧ col y z = c) := by
      intro z hz; simpa [L, F] using hz
    have hwL : w ∉ L := by
      intro h; rcases memL w h with h | ⟨_, h⟩
      · exact hwy h
      · exact hwc h
    have avoid : ∀ z ∈ L, col w z ≠ c := by
      intro z hz hzc
      have hzw : z ≠ w := fun h => hwL (h ▸ hz)
      rcases memL z hz with rfl | ⟨hzy, hyz⟩
      · exact hwc (by rw [hsymm]; exact hzc)
      · -- col z w = c = col z y, so col w y = c
        have := two z w y hzw hzy hwy (by rw [hsymm, hzc, hsymm, hyz])
        exact hwc (by rw [hsymm, this, hsymm, hzc])
    have inj : Set.InjOn (col w) L := by
      intro z hz z' hz' h
      by_contra hne
      have hzw : z ≠ w := fun e => hwL (e ▸ hz)
      have hz'w : z' ≠ w := fun e => hwL (e ▸ hz')
      have hzz : col z z' = col w z :=
        two w z z' (Ne.symm hzw) (Ne.symm hz'w) hne h
      -- but col z z' = c since both in L
      have hc : col z z' = c := by
        rcases memL z hz with rfl | ⟨hzy, hyz⟩
        · rcases memL z' hz' with rfl | ⟨_, hyz'⟩
          · exact absurd rfl hne
          · exact hyz'
        · rcases memL z' hz' with rfl | ⟨hz'y, hyz'⟩
          · rw [hsymm]; exact hyz
          · rw [two y z z' (Ne.symm hzy) (Ne.symm hz'y) hne (by rw [hyz, hyz'])]
            exact hyz
      exact avoid z hz (hzz ▸ hc)
    have hsub : L.image (col w) ⊆ univ.erase c := by
      intro e he
      obtain ⟨z, hz, rfl⟩ := mem_image.mp he
      exact mem_erase.mpr ⟨avoid z hz, mem_univ _⟩
    have := card_le_card hsub
    rw [card_image_of_injOn inj, card_erase_of_mem (mem_univ _), card_univ] at this
    omega
  -- the fibres partition the other points
  have hsum : (univ.erase y).card = ∑ c, (F c).card := by
    rw [card_eq_sum_card_fiberwise (f := col y) (t := univ) (fun _ _ => mem_univ _)]
    refine sum_congr rfl fun c _ => ?_
    congr 1; ext z; simp [F, and_comm]
  have : (univ.erase y).card ≤ k * (k - 2) := by
    rw [hsum]
    calc ∑ c, (F c).card ≤ ∑ _c : C, (k - 2) := sum_le_sum fun c _ => hF c
      _ = k * (k - 2) := by simp [k]
  rw [card_erase_of_mem (mem_univ _), card_univ] at this
  omega

end LeanRoots
