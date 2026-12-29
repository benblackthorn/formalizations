module

public import Cyc22ZeroRepeatExpEntry
public import Cyc22ZeroRepeatExpErrorCompare

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Fintype.BigOperators

public section

set_option autoImplicit false

namespace RF.CyclicRootRoles.At22.ZeroRepeat

open Polynomial
open scoped BigOperators

/-- Compose each original long entry with the single fixed truncation S. -/
@[expose] noncomputable def physicalLongAfter (z L : Fin 5 → F) : Matrix (Fin 5) (Fin 5) F[X] :=
  fun i j => ((expPoly8 1)^((z i).val*(L j).val))

theorem exp8_entry (z L : Fin 5 → F) (i j : Fin 5) :
    exp8 z L i j = expPoly8 (z i * L j) := by
  unfold exp8 expPoly8
  exact Fin.sum_univ_eq_sum_range
    (fun k => C ((z i * L j)^k * (k.factorial : F)⁻¹) * X^k) 9

/-- The difference on each original long entry is divisible by X^9. -/
theorem physicalLong_entry_dvd (z L : Fin 5 → F) (i j : Fin 5) :
    X^9 ∣ physicalLongAfter z L i j - exp8 z L i j := by
  apply X_pow_dvd_iff.mpr
  intro d hd
  rw [coeff_sub, exp8_entry]
  exact sub_eq_zero.mpr (expPoly8_physical_entry (z i) (L j) hd)

/-- The difference between the two matrices is X^9 times an actual
polynomial matrix, entrywise. No infinite series appears. -/
theorem physicalLong_error (z L : Fin 5 → F) :
    ∃ E : Matrix (Fin 5) (Fin 5) F[X], physicalLongAfter z L = exp8 z L + (X : F[X])^9 • E := by
  classical
  have each (i j : Fin 5) : ∃ e : F[X],
      physicalLongAfter z L i j - exp8 z L i j = X^9 * e :=
    physicalLong_entry_dvd z L i j
  choose E hE using each
  refine ⟨E, ?_⟩
  apply Matrix.ext
  intro i j
  change physicalLongAfter z L i j = exp8 z L i j + X^9 * E i j
  exact (sub_eq_iff_eq_add.mp (hE i j)).trans (add_comm _ _)

/-- The determinant inherits agreement through degree 14, even though each
entry is known only through degree eight. The distinct-exponent lower bound,
not naïve entry substitution at degree 14, supplies the improvement. -/
theorem physicalLong_det_low (z L : Fin 5 → F) {d : ℕ} (hd : d < 15) :
    ((physicalLongAfter z L).det).coeff d = ((exp8 z L).det).coeff d := by
  obtain ⟨E, hE⟩ := physicalLong_error z L
  rw [hE]
  exact exp8_det_error_low z L E hd

/-- A directly reusable divisibility form of the long comparison. -/
theorem physicalLong_det_difference (z L : Fin 5 → F) :
    X^15 ∣ (physicalLongAfter z L).det - (exp8 z L).det := by
  apply X_pow_dvd_iff.mpr
  intro d hd
  rw [coeff_sub]
  exact sub_eq_zero.mpr (physicalLong_det_low z L hd)

end RF.CyclicRootRoles.At22.ZeroRepeat
