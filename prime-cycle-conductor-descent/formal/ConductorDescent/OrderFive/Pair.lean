module

public import ConductorDescent.Statements.Five
import ConductorDescent.OrderFive.Exponents
import ConductorDescent.Boundary.Energy

/-!
# Phasing the pair at order five

A primitive fifteenth root and its square move every entry outside the
third roots. The two row sums determine the phases which undo the move.
-/

public section

namespace ConductorDescent

open Boundary

private theorem lift_row {I : Type*} [Fintype I] {W : I → ℂ} {a : ℂ}
    (hW : IsRow 3 W) (s : rowSum W = -1) (ha : a ∈ roots 15) (outside : a ^ 3 ≠ 1) :
    IsRow 15 (phase a W) ∧ (∀ x, phase a W x ∉ roots 3) ∧
      IsUniqueNormalizingPhase 15 (phase a W) a⁻¹ := by
  have undo : rowSum (phase a⁻¹ (phase a W)) = -1 := by
    rw [undo_phase (by decide : 15 ≠ 0) ha, s]
  refine ⟨phase_row _ ha _ (fun i => letter_of_dvd (by decide : 3 ∣ 15) (hW i)),
    ?_, (invPhase ⟨a, ha⟩).2, undo, fun _ _ e => phase_unique _ e undo⟩
  intro x
  change (a * W x) ^ 3 ≠ 1
  rw [mul_pow, show W x ^ 3 = 1 from hW x, mul_one]
  exact outside

/-- At order five the pooled counts are `2, 4, 4` at each nonzero lag.
Independent phases give a fifteenth-root pair with no cube-root entries. -/
theorem order_five_example :
  ∀ ξ : ℂ, IsPrimitiveRoot ξ 15 →
    let ω := ξ ^ 5
    let A := fiveRow ω ![0, 1, 2, 2, 1]
    let B := fiveRow ω ![0, 2, 1, 1, 2]
    let A' := phase ξ A
    let B' := phase (ξ ^ 2) B
    (A, B) ∈ normalizedPairs 3 (Multiplicative (ZMod 5)) ∧
      (∀ t : Multiplicative (ZMod 5), t ≠ 1 →
        pooledRatioCount A B t 1 = 2 ∧ pooledRatioCount A B t ω = 4 ∧
        pooledRatioCount A B t (ω ^ 2) = 4) ∧
      (A', B') ∈ legendrePairs 15 (Multiplicative (ZMod 5)) ∧
      (∀ x, A' x ∉ roots 3 ∧ B' x ∉ roots 3) ∧
      IsUniqueNormalizingPhase 15 A' ξ⁻¹ ∧ IsUniqueNormalizingPhase 15 B' (ξ ^ 2)⁻¹ := by
  intro ξ hξ
  have cube : IsPrimitiveRoot (ξ ^ 5) 3 := hξ.pow (by decide) rfl
  obtain ⟨norm, counts⟩ := OrderFive.base_pair cube
  have ha : ξ ∈ roots 15 := hξ.pow_eq_one
  have hb : ξ ^ 2 ∈ roots 15 := letter_pow ha
  have e : ξ ^ 3 ≠ 1 := by rw [ne_eq, hξ.pow_eq_one_iff_dvd]; decide
  have f : (ξ ^ 2) ^ 3 ≠ 1 := by rw [ne_eq, ← pow_mul, hξ.pow_eq_one_iff_dvd]; decide
  obtain ⟨rowA, outA, uniqueA⟩ := lift_row norm.1.1 norm.2.1 ha e
  obtain ⟨rowB, outB, uniqueB⟩ := lift_row norm.1.2.1 norm.2.2 hb f
  exact ⟨norm, counts, ⟨rowA, rowB, phase_lags (by decide : 15 ≠ 0) ha hb norm.1.2.2⟩,
    fun x => ⟨outA x, outB x⟩, uniqueA, uniqueB⟩

end ConductorDescent
