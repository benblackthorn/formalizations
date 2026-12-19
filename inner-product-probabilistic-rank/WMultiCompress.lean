module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Normed.Field.Basic

/-! # Deterministic condensation of weighted sums -/

public section
noncomputable section
open Classical

namespace WalshRank.Product

/-- Condense a weighted sum over `U` to one representative row per label in `V`. -/
theorem condense {U V : Type} [Fintype U] [Fintype V] [Nonempty U]
    (μ : U → ℝ) (a : U → V) (d : ℝ) (F : U → V → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hd : 0 < d)
    (hm : ∀ z, (∑ x, if a x = z then μ x else 0) ≤ d) :
    ∃ (s : V → U) (w : V → ℝ), (∀ z, |w z| ≤ 1) ∧
      (∑ x, μ x * F x (a x)) = d * ∑ z, w z * F (s z) z := by
  have hmax : ∀ z : V, ∃ u : U, ∀ x : U, |F x z| ≤ |F u z| := fun z => by
    obtain ⟨u, _, hu⟩ :=
      Finset.exists_max_image Finset.univ (fun x => |F x z|) Finset.univ_nonempty
    exact ⟨u, fun x => hu x (Finset.mem_univ x)⟩
  choose s hs using hmax
  let S : V → ℝ := fun z => ∑ x, if a x = z then μ x * F x z else 0
  let w : V → ℝ := fun z => S z / (d * F (s z) z)
  have hS_le : ∀ z, |S z| ≤ d * |F (s z) z| := fun z => by
    calc
      |S z| ≤ ∑ x, |if a x = z then μ x * F x z else 0| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x, (if a x = z then μ x else 0) * |F (s z) z| := by
        apply Finset.sum_le_sum
        intro x _
        split_ifs
        · rw [abs_mul, abs_of_nonneg (hμ x)]
          exact mul_le_mul_of_nonneg_left (hs z x) (hμ x)
        · simp
      _ = (∑ x, if a x = z then μ x else 0) * |F (s z) z| :=
        (Finset.sum_mul _ _ _).symm
      _ ≤ d * |F (s z) z| :=
        mul_le_mul_of_nonneg_right (hm z) (abs_nonneg _)
  refine ⟨s, w, ?_, ?_⟩
  · intro z
    rw [abs_div, abs_mul, abs_of_pos hd]
    exact div_le_one_of_le₀ (hS_le z) (mul_nonneg hd.le (abs_nonneg _))
  · calc
      (∑ x, μ x * F x (a x))
          = ∑ x, ∑ z, if a x = z then μ x * F x z else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        symm
        simp
      _ = ∑ z, S z := Finset.sum_comm
      _ = ∑ z, d * (w z * F (s z) z) := by
        apply Finset.sum_congr rfl
        intro z _
        by_cases hF : F (s z) z = 0
        · have hSz : S z = 0 := by
            have hle : |S z| ≤ 0 := by
              simpa [hF] using hS_le z
            exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
          simp [hSz, hF]
        · have hden : d * F (s z) z ≠ 0 := mul_ne_zero hd.ne' hF
          change S z = d * (S z / (d * F (s z) z) * F (s z) z)
          rw [mul_left_comm, div_mul_cancel₀ _ hden]
      _ = d * ∑ z, w z * F (s z) z := (Finset.mul_sum _ _ _).symm

end WalshRank.Product
