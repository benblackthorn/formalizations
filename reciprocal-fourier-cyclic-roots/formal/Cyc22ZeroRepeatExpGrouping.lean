module

public import Cyc22ZeroRepeatExpPowers

public section

set_option autoImplicit false

namespace RF.CyclicRootRoles.At22.ZeroRepeat

open Matrix Equiv Equiv.Perm
open scoped BigOperators Classical

section Rectangular

variable {R n m : Type*} [CommRing R] [Fintype n] [DecidableEq n] [Fintype m]

local notation "eps " s:arg => ((Equiv.Perm.sign s : ℤ) : R)

/-- Rectangular column expansion: select an actual intermediate index
for every original column. This is not square det_mul. -/
theorem rectangular_det_expand (A : Matrix n m R) (B : Matrix m n R) :
    (A*B).det = ∑ k : n → m, (A.submatrix id k).det * ∏ j, B (k j) j := by
  classical
  calc
    (A*B).det =
        ∑ k : n → m, ∑ s : Perm n, eps s * ∏ j, A (s j) (k j) * B (k j) j := by
      simp only [det_apply', Matrix.mul_apply, Fintype.prod_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [det_apply', Matrix.submatrix_apply, id_eq, Finset.sum_mul,
        Finset.prod_mul_distrib, mul_assoc]

omit [Fintype m] in
/-- Repeated exponents give two identical columns, with no field assumption. -/
theorem det_duplicate_choice (A : Matrix n m R) {k : n → m}
    (bad : ¬ Function.Injective k) : (A.submatrix id k).det = 0 := by
  classical
  have collision : ∃ i j, k i = k j ∧ i ≠ j := by
    by_contra h
    apply bad
    intro i j e
    by_contra ne
    exact h ⟨i, j, e, ne⟩
  obtain ⟨i, j, equal, different⟩ := collision
  apply Matrix.det_zero_of_column_eq different
  intro r
  change A r (k i) = A r (k j)
  rw [equal]

theorem rectangular_det_injective (A : Matrix n m R) (B : Matrix m n R) :
    (A*B).det =
      ∑ k : n → m with Function.Injective k, (A.submatrix id k).det * ∏ j, B (k j) j := by
  classical
  rw [rectangular_det_expand]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro k _ absent
  have noninj : ¬ Function.Injective k := fun h =>
    absent (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  rw [det_duplicate_choice A noninj, zero_mul]

end Rectangular

/-- The exact 5×9 factor retains only injective exponent assignments to the
five original columns; it makes no assertion about any higher Taylor terms. -/
theorem exp8_det_grouped (z L : Fin 5 → F) :
    (exp8 z L).det = ∑ k : Fin 5 → Fin 9 with Function.Injective k,
      ((rowPowers z).submatrix id k).det * ∏ j, columnPowers L (k j) j := by
  rw [exp8_factor, rectangular_det_expand]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro k _ absent
  have noninj : ¬ Function.Injective k := fun h =>
    absent (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  rw [det_duplicate_choice _ noninj, zero_mul]

end RF.CyclicRootRoles.At22.ZeroRepeat
