module

public import Cyc22TwelveRank
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
noncomputable section
open scoped BigOperators

theorem reindex_scale {I I' J : Type} [Fintype I] [Fintype I']
    (M : I → J → ℂ) (N : I' → J → ℂ) (e : I' ≃ I)
    (row : I' → ℂ) (col : J → ℂ)
    (hr : ∀ i, row i ≠ 0) (hc : ∀ j, col j ≠ 0)
    (h : ∀ i j, M (e i) j = row i * N i j * col j) :
    dropRows M ↔ dropRows N := by
  constructor
  · rintro ⟨d,⟨i,hi⟩,hd⟩
    refine ⟨fun x => d (e x) * row x, ⟨e.symm i, ?_⟩,fun j => ?_⟩
    · simpa only [e.apply_symm_apply] using mul_ne_zero hi (hr (e.symm i))
    · apply mul_right_cancel₀ (hc j)
      rw [zero_mul, Finset.sum_mul]
      calc
        _ = ∑ i, d i * M i j := by
          apply Fintype.sum_equiv e
          intro x
          rw [h]
          ring
        _ = _ := hd j
  · rintro ⟨d,⟨i,hi⟩,hd⟩
    refine ⟨fun x => d (e.symm x) / row (e.symm x), ⟨e i, ?_⟩,fun j => ?_⟩
    · simpa only [e.symm_apply_apply] using div_ne_zero hi (hr i)
    · calc
        _ = ∑ x, d x * N x j * col j := by
          symm
          apply Fintype.sum_equiv e
          intro x
          dsimp only
          rw [e.symm_apply_apply, h, ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ (hr x)]
        _ = (∑ x, d x * N x j) * col j := by rw [Finset.sum_mul]
        _ = 0 := by rw [hd j, zero_mul]

end
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.Twelve
