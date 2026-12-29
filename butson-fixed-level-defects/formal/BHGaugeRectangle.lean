module

public import BHC5Rectangle
public import BHLinearDephase

public section

/-! Complementary column gauge and exact pointwise fixation of every
row-plus-column matrix on the original ordered sites. -/

noncomputable section
open scoped ComplexConjugate
namespace Butson.SheetMeasure

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {A : Matrix ι ι ℂ}

theorem rectangle_fixes_columns
    (flat : ∀ i j, A i j * conj (A i j) = 1)
    (cols : ∀ j s, (∑ k, A k j * conj (A k s)) = if j = s then (Fintype.card ι : ℂ) else 0)
    (b : ι → ℂ) :
    (rectangle A).mulVec (fun p => b p.2) = (fun p => b p.2) := by
  funext p
  obtain ⟨i, j⟩ := p
  simp only [Matrix.mulVec_apply, dotProduct, Matrix.row_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  calc
    _ = ∑ l, ((Fintype.card ι : ℂ)⁻¹ * (A i l * conj (A i j)) * b l) *
        (∑ k, A k j * conj (A k l)) := by
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [rectangle, Matrix.of_apply]
      ring
    _ = _ := by
      rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · rw [cols j j, ite_eq_left rfl, flat i j]
        have nz : (Fintype.card ι : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt Fintype.card_pos)
        calc
          _ = ((Fintype.card ι : ℂ)⁻¹ * (Fintype.card ι : ℂ)) * b j := by ring
          _ = _ := by rw [inv_mul_cancel₀ nz, one_mul]
      · intro l _ hl
        rw [cols j l, ite_eq_right (Ne.symm hl), mul_zero]

theorem rectangle_fixes_gauge
    (flat : ∀ i j, A i j * conj (A i j) = 1)
    (rows : ∀ i r, (∑ l, A i l * conj (A r l)) = if i = r then (Fintype.card ι : ℂ) else 0)
    (cols : ∀ j s, (∑ k, A k j * conj (A k s)) = if j = s then (Fintype.card ι : ℂ) else 0)
    {M : Matrix ι ι ℂ} (hm : M ∈ Butson.LinearDephase.gauge ι ℂ) :
    (rectangle A).mulVec (fun p => M p.1 p.2) = (fun p => M p.1 p.2) := by
  obtain ⟨r, c, rfl⟩ := hm
  let R := fun p : ι × ι => r p.1
  let C := fun p : ι × ι => c p.2
  change (rectangle A).mulVec (R + C) = R + C
  have row : (rectangle A).mulVec R = R := rectangle_fixes_rows flat rows r
  have col : (rectangle A).mulVec C = C := rectangle_fixes_columns flat cols c
  rw [Matrix.mulVec_add, row, col]

end Butson.SheetMeasure
end
