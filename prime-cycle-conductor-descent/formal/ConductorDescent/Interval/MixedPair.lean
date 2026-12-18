module

public import ConductorDescent.Interval.EightCodes
import Mathlib.Tactic.LinearCombination

/-!
# The mixed representative on the cyclic group of order eight

Count the completed and corrected lists directly modulo fifteen. The two
completed supports are three full triangles, with the support of each row
specified separately. At each nonidentity lag the corrected list is
the full alphabet plus one additional triangle.
-/

public section

namespace ConductorDescent.Interval.Eight

/-- Exponents of the first mixed row, starting at site zero. -/
@[expose]
def left : Fin 8 → ℕ := ![1, 5, 11, 6, 14, 10, 4, 9]

/-- Exponents of the second mixed row in the same alphabet. -/
@[expose]
def right : Fin 8 → ℕ := ![2, 3, 8, 10, 13, 12, 7, 5]

private def code (W : Fin 8 → ℕ) (x : Fin 8) : Fin 15 :=
  ⟨W x % 15, Nat.mod_lt _ (by decide)⟩

private theorem rows : ∀ j : Fin 15,
    counts (completed (code left)) j = (if j.val % 5 ∈ [0, 1, 4] then 1 else 0) ∧
    counts (completed (code right)) j = (if j.val % 5 ∈ [0, 2, 3] then 1 else 0) := by
  decide +kernel

private theorem lags : ∀ t : CyclicTime 8, t ≠ 1 → ∀ j : Fin 15,
    counts (corrected (code left) (code right) t) j = (if j.val % 5 = 0 then 2 else 1) := by
  decide +kernel

variable {ξ : ℂ}

private theorem encodes (h : IsPrimitiveRoot ξ 15) (W : Fin 8 → ℕ) :
    Encodes ξ (code W) (eightRow ξ W) := by
  intro x
  change ξ ^ W x.toAdd = ξ ^ (W x.toAdd % 15)
  rw [h.eq_orderOf, pow_mod_orderOf]

/-- The multiplicity of each lift on each completed row. -/
theorem mixed_rows (h : IsPrimitiveRoot ξ 15) (j : Fin 15) :
    occurrences (completedRow (eightRow ξ left)) (ξ ^ j.val) =
      (if j.val % 5 ∈ [0, 1, 4] then 1 else 0) ∧
    occurrences (completedRow (eightRow ξ right)) (ξ ^ j.val) =
      (if j.val % 5 ∈ [0, 2, 3] then 1 else 0) := by
  rw [occurrences_code h (completed_value (encodes h left)),
    occurrences_code h (completed_value (encodes h right))]
  exact rows j

/-- At all seven nonzero lags each cube root occurs twice and every other
fifteenth root occurs once. -/
theorem mixed_lags (h : IsPrimitiveRoot ξ 15) (t : CyclicTime 8) (nt : t ≠ 1) (j : Fin 15) :
    occurrences (correctedList (eightRow ξ left) (eightRow ξ right) t) (ξ ^ j.val) =
      (if j.val % 5 = 0 then 2 else 1) := by
  rw [occurrences_code h (corrected_value h (encodes h left) (encodes h right) t)]
  exact lags t nt j

private theorem triangle (h : IsPrimitiveRoot ξ 15) : 1 + ξ ^ 5 + ξ ^ 10 = 0 := by
  have ht : IsPrimitiveRoot (ξ ^ 5) 3 := h.pow (by decide) rfl
  simpa [Finset.sum_range_succ, ← pow_mul] using ht.geom_sum_eq_zero (by decide)

private theorem sum_formula (ξ : ℂ) (f : ℕ → ℕ) :
    evaluate ξ (fun j : Fin 15 => f j.val) =
      ∑ i ∈ Finset.range 15, (f i : ℂ) * ξ ^ i :=
  Fin.sum_univ_eq_sum_range (fun i => (f i : ℂ) * ξ ^ i) 15

private theorem left_total (h : IsPrimitiveRoot ξ 15) :
    evaluate ξ (counts (completed (code left))) = 0 := by
  rw [funext (fun j => (rows j).1),
    sum_formula ξ (fun i => if i % 5 ∈ [0, 1, 4] then 1 else 0)]
  norm_num [Finset.sum_range_succ]
  linear_combination (1 + ξ + ξ ^ 4) * triangle h

private theorem right_total (h : IsPrimitiveRoot ξ 15) :
    evaluate ξ (counts (completed (code right))) = 0 := by
  rw [funext (fun j => (rows j).2),
    sum_formula ξ (fun i => if i % 5 ∈ [0, 2, 3] then 1 else 0)]
  norm_num [Finset.sum_range_succ]
  linear_combination (1 + ξ ^ 2 + ξ ^ 3) * triangle h

private theorem lag_total (h : IsPrimitiveRoot ξ 15) (t : CyclicTime 8) (nt : t ≠ 1) :
    evaluate ξ (counts (corrected (code left) (code right) t)) = 0 := by
  rw [funext (lags t nt), sum_formula ξ (fun i => if i % 5 = 0 then 2 else 1)]
  have full := h.geom_sum_eq_zero (by decide)
  norm_num [Finset.sum_range_succ] at full ⊢
  linear_combination full + triangle h

/-- The mixed pair is normalized and its first entry is not ternary. -/
theorem mixed_pair (h : IsPrimitiveRoot ξ 15) :
    (eightRow ξ left, eightRow ξ right) ∈ normalizedPairs 15 (CyclicTime 8) \
      normalizedPairs 3 (CyclicTime 8) := by
  refine ⟨normalized h (encodes h left) (encodes h right) (left_total h) (right_total h)
    (lag_total h), ?_⟩
  intro pair
  have eq : (ξ ^ 1) ^ 3 = 1 := pair.1.1 1
  rw [pow_one] at eq
  exact h.pow_ne_one_of_pos_of_lt (by decide) (by decide) eq

end ConductorDescent.Interval.Eight
