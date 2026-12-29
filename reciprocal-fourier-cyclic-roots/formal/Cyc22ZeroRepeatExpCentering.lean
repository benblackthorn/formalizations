module

public import Cyc22ZeroRepeatPhysicalGradeTwoFactors

import Mathlib.Algebra.Polynomial.Div

public section

set_option autoImplicit false

namespace RF.CyclicRootRoles.At22.ZeroRepeat

open Matrix Polynomial
open scoped BigOperators

/-- The actual row and column subtractions; no reindexing of either list. -/
@[expose] def centeredKeys (v : Fin 5 → F) (c : F) : Fin 5 → F := fun i => v i-c

/-- Congruence below degree 9 is an ordinary ideal congruence. -/
theorem expPoly8_add_congruence (a b : F) :
    X^9 ∣ expPoly8 a * expPoly8 b - expPoly8 (a+b) := by
  apply X_pow_dvd_iff.mpr
  intro d hd
  rw [coeff_sub]
  exact sub_eq_zero.mpr (expPoly8_mul_coeff a b hd)

private theorem triple_exp_congruence (a b c : F) :
    X^9 ∣ expPoly8 a * expPoly8 b * expPoly8 c - expPoly8 (a+b+c) := by
  obtain ⟨Q,hQ⟩ := expPoly8_add_congruence a b
  obtain ⟨T,hT⟩ := expPoly8_add_congruence (a+b) c
  refine ⟨Q * expPoly8 c + T, ?_⟩
  calc
    _ = (expPoly8 a * expPoly8 b - expPoly8 (a+b)) * expPoly8 c +
        (expPoly8 (a+b) * expPoly8 c - expPoly8 (a+b+c)) := by ring
    _ = _ := by rw [hQ,hT]; ring

/-- The determinant approximation keeps both original index lists. Row
centering contributes a factor for each original column; column centering
contributes a factor for each centered row. -/
theorem centered_det_with_factors (z L : Fin 5 → F) (o m : F) {d : ℕ} (hd : d < 15) :
    ((exp8 z L).det).coeff d =
      (((∏ i, expPoly8 (m * centeredKeys z o i)) *
        (exp8 (centeredKeys z o) (centeredKeys L m)).det) *
        ∏ j, expPoly8 (o * L j)).coeff d := by
  classical
  let left := fun i : Fin 5 => expPoly8 (m * centeredKeys z o i)
  let right := fun j : Fin 5 => expPoly8 (o * L j)
  let core := exp8 (centeredKeys z o) (centeredKeys L m)
  let M := Matrix.diagonal left * core * Matrix.diagonal right
  have matrix_entry (i j : Fin 5) : M i j = left i * core i j * right j := by
    simp [M, Matrix.mul_diagonal, Matrix.diagonal_mul]
  have each (i j : Fin 5) : X^9 ∣ M i j - exp8 z L i j := by
    rw [matrix_entry]
    dsimp only [left, right, core]
    rw [exp8_entry, exp8_entry]
    have e : m * centeredKeys z o i + centeredKeys z o i * centeredKeys L m j +
        o * L j = z i * L j := by
      unfold centeredKeys
      ring
    rw [← e]
    exact triple_exp_congruence _ _ _
  have hex (i j : Fin 5) : ∃ E : F[X], M i j - exp8 z L i j = X^9*E := each i j
  choose E hE using hex
  have matrix_eq : M = exp8 z L + (X^9 : F[X]) • Matrix.of E := by
    apply Matrix.ext
    intro i j
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    exact (sub_eq_iff_eq_add.mp (hE i j)).trans (add_comm _ _)
  calc
    _ = M.det.coeff d := by rw [matrix_eq]; exact (exp8_det_error_low z L (Matrix.of E) hd).symm
    _ = _ := by
      dsimp only [M]
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]

end RF.CyclicRootRoles.At22.ZeroRepeat
