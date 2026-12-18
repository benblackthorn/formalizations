module

public import ConductorDescent.Interval.TernaryTrace
import ConductorDescent.Boundary.Roots
import ConductorDescent.Interval.EightCodes

/-!
# Evaluating the two ternary examples

At every nonidentity lag the corrected list contains each cube root six
times. The two rows of the larger class can be changed independently to
their adjoints.
-/

public section

namespace ConductorDescent.Interval.Ternary

open Boundary Eight

variable {ω : ℂ}

private theorem uniform (h : IsPrimitiveRoot ω 3) (n : ℕ) :
    evaluate ω (fun _ : Fin 3 => n) = 0 := by
  rw [evaluate, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i => ω ^ i),
    h.geom_sum_eq_zero (by decide), mul_zero]

private theorem inventories : ∀ j,
    Eight.counts (completed first) j = 3 ∧ Eight.counts (completed second) j = 3 ∧
    Eight.counts (completed repeated) j = 3 := by decide

private theorem lag_inventories : ∀ t : CyclicTime 8, t ≠ 1 → ∀ j,
    Eight.counts (corrected first second t) j = 6 ∧
    Eight.counts (corrected repeated repeated t) j = 6 := by decide

/-- The printed ordered pair in the class of size 128. -/
theorem first_pair (h : IsPrimitiveRoot ω 3) :
    (row ω first, row ω second) ∈ normalizedPairs 3 (CyclicTime 8) := by
  refine normalized (a := first) (b := second) h (fun _ => rfl) (fun _ => rfl) ?_ ?_ ?_
  · rw [funext (fun j => (inventories j).1), uniform h]
  · rw [funext (fun j => (inventories j).2.1), uniform h]
  · intro t nt
    rw [funext (fun j => (lag_inventories t nt j).1), uniform h]

/-- The repeated pair in the class of size 256. -/
theorem repeated_pair (h : IsPrimitiveRoot ω 3) :
    (row ω repeated, row ω repeated) ∈ normalizedPairs 3 (CyclicTime 8) := by
  have s : evaluate ω (Eight.counts (completed repeated)) = 0 := by
    rw [funext (fun j => (inventories j).2.2), uniform h]
  refine normalized h (fun _ => rfl) (fun _ => rfl) s s ?_
  intro t nt
  rw [funext (fun j => (lag_inventories t nt j).2), uniform h]

/-- The word `reversed` gives the adjoint of the row defined by `repeated`. -/
theorem adjoint_repeated (h : IsPrimitiveRoot ω 3) :
    row ω reversed = fun x => star (row ω repeated x⁻¹) := by
  have test : ∀ x : CyclicTime 8, reversed x.toAdd + repeated (x⁻¹).toAdd = 0 := by decide
  funext x
  have hW : row ω repeated x⁻¹ ∈ roots 3 := letter_pow h.pow_eq_one
  rw [star_eq_inv (by decide : 3 ≠ 0) hW, ← mul_eq_one_iff_eq_inv₀ (letter_ne_zero
    (by decide : 3 ≠ 0) hW)]
  dsimp only [row]
  rw [← pow_add, ← pow_mod_orderOf ω, ← h.eq_orderOf, ← Fin.val_add, test]
  exact pow_zero ω

end ConductorDescent.Interval.Ternary
