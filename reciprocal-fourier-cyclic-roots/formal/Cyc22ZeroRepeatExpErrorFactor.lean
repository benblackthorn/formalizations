module

public import Cyc22ZeroRepeatExpGrouping

public section

set_option autoImplicit false

namespace RF.CyclicRootRoles.At22.ZeroRepeat

open Polynomial
open scoped BigOperators

/-- Index for a power column or one of five correction columns. -/
abbrev Choice := Fin 9 ⊕ Fin 5

/-- Error slots belong to their original columns, not to new row-power degrees. -/
@[expose] def extendedWeight : Choice → ℕ :=
  Sum.elim Fin.val (fun _ => 9)

/-- Matrix appending correction entries to the powers in each row. -/
@[expose] noncomputable def extendedRows (z : Fin 5 → F)
    (E : Matrix (Fin 5) (Fin 5) F[X]) : Matrix (Fin 5) Choice F[X] :=
  fun i => Sum.elim (rowPowers z i) (E i)

/-- Factorially weighted powers extended by the identity matrix. -/
@[expose] noncomputable def extendedScalar (L : Fin 5 → F) :
    Choice → Fin 5 → F[X] :=
  fun c j => Sum.elim
    (fun k : Fin 9 => C ((L j)^k.val * (k.val.factorial : F)⁻¹))
    (fun i : Fin 5 => if i = j then 1 else 0) c

/-- Extended column scalars multiplied by the powers prescribed by their indices. -/
@[expose] noncomputable def extendedColumns (L : Fin 5 → F) : Matrix Choice (Fin 5) F[X] :=
  fun k j => extendedScalar L k j * X^(extendedWeight k)

/-- Actual long-entry error factorization with all old column labels retained. -/
theorem exp8_error_factor (z L : Fin 5 → F) (E : Matrix (Fin 5) (Fin 5) F[X]) :
    (exp8 z L + (X:F[X])^9 • E) = extendedRows z E * extendedColumns L := by
  classical
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  have hlow : (∑ k : Fin 9,
      extendedRows z E i (Sum.inl k) * extendedColumns L (Sum.inl k) j) =
      exp8 z L i j := by
    rw [exp8_factor, Matrix.mul_apply]
    rfl
  rw [hlow]
  simp only [extendedRows, extendedColumns, extendedScalar, extendedWeight, Sum.elim_inr,
    Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [ite_mul, one_mul, zero_mul, mul_ite, mul_zero]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j), mul_comm (E i j) (X^9)]

/-- The all-low assignments agree literally with the original determinant expansion. -/
theorem extended_low_term (z L : Fin 5 → F) (E : Matrix (Fin 5) (Fin 5) F[X])
    (k : Fin 5 → Fin 9) :
    ((extendedRows z E).submatrix id (Sum.inl ∘ k)).det *
      ∏ j, extendedColumns L (Sum.inl (k j)) j =
    ((rowPowers z).submatrix id k).det * ∏ j, columnPowers L (k j) j := rfl

/-- Every term factors out the exact sum of its selected slot weights. -/
theorem extended_term_factor (z L : Fin 5 → F) (E : Matrix (Fin 5) (Fin 5) F[X])
    (k : Fin 5 → Choice) :
    ((extendedRows z E).submatrix id k).det * (∏ j, extendedColumns L (k j) j) =
    X^(∑ j, extendedWeight (k j)) *
      (((extendedRows z E).submatrix id k).det * ∏ j, extendedScalar L (k j) j) := by
  classical
  simp only [extendedColumns, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  ac_rfl

/-- Terms with a large weight do not affect any coefficient below degree 15. -/
theorem extended_term_low_zero (z L : Fin 5 → F) (E : Matrix (Fin 5) (Fin 5) F[X])
    (k : Fin 5 → Choice) (heavy : 15 ≤ ∑ j, extendedWeight (k j)) {d : ℕ}
    (hd : d < 15) :
    (((extendedRows z E).submatrix id k).det *
      ∏ j, extendedColumns L (k j) j).coeff d = 0 := by
  rw [extended_term_factor, coeff_X_pow_mul', ite_eq_right (not_le_of_gt (lt_of_lt_of_le hd heavy))]

end RF.CyclicRootRoles.At22.ZeroRepeat
