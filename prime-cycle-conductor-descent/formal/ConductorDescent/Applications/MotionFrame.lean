module

public import ConductorDescent.Applications.IntegerMotion
public import ConductorDescent.Applications.MotionPartition
import ConductorDescent.Applications.VanishingLists

/-!
# Heights on rows and directed products

A correction has height zero. The product at a directed edge
has height given by the difference of endpoint heights.
-/

public section

namespace ConductorDescent.Motion

/-- The added site is stationary. -/
@[expose]
def completed (U : Heights) : Option (CyclicTime 29) → ℤ := fun i => i.elim 0 U

/-- The height of a product at a physical edge. -/
@[expose]
def difference (U : Heights) (t : CyclicTime 29) : Heights := fun i => U i - U (i * t)

/-- Pool the two rows' displacements, assigning zero to the two corrections. -/
@[expose]
def corrected (U V : Heights) (t : CyclicTime 29) :
    Option (CyclicTime 29) ⊕ Option (CyclicTime 29) → ℤ :=
  Sum.elim (completed (difference U t)) (completed (difference V t))

/-- A single collection of partitions certifying the family. -/
structure Frame (A B : CyclicTime 29 → ℂ) (U V : Heights) (q : ℕ) : Prop where
  first : IsRow q A
  second : IsRow q B
  rows : Partition 6 (completedRow A) (completed U) ∧ Partition 6 (completedRow B) (completed V)
  lags : ∀ t, t ≠ 1 → Partition 12 (correctedList A B t) (corrected U V t)

variable {A B : CyclicTime 29 → ℂ} {U V : Heights} {q : ℕ}

private theorem row (A : CyclicTime 29 → ℂ) (U : Heights) (z : ℂ) :
    completedRow (vary A U z) = fun i => completedRow A i * z ^ completed U i := by
  funext i
  cases i with
  | none => change 1 = 1 * z ^ (0 : ℤ); rw [zpow_zero, one_mul]
  | some i => rfl

private theorem product (A : CyclicTime 29 → ℂ) (U : Heights) (t : CyclicTime 29)
    (z : ℂ) (hz : ‖z‖ = 1) :
    (fun i => vary A U z i * star (vary A U z (i * t))) =
      vary (fun i => A i * star (A (i * t))) (difference U t) z := by
  have hn : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hz]; exact one_ne_zero)
  have he : star z = z⁻¹ := (Complex.inv_eq_conj hz).symm
  funext i
  rw [vary, vary, vary, difference, star_mul, star_zpow₀, he, zpow_sub₀ hn,
    div_eq_mul_inv, inv_zpow]
  ac_rfl

private theorem products (A B : CyclicTime 29 → ℂ) (U V : Heights)
    (t : CyclicTime 29) (z : ℂ) (hz : ‖z‖ = 1) :
    correctedList (vary A U z) (vary B V z) t =
      fun i => correctedList A B t i * z ^ corrected U V t i := by
  unfold correctedList
  rw [product A U t z hz, product B V t z hz, row, row]
  funext i
  cases i <;> rfl

theorem Family.frame (h : Family A B U V q) (hq : q ≠ 0) : Frame A B U V q := by
  refine ⟨h.first, h.second, ⟨?_, ?_⟩, fun t ht => ?_⟩
  · apply partition_of_motion hq (completed_alphabet h.first)
    intro z hz
    rw [← row]
    exact (h.circles z hz).2.2.1
  · apply partition_of_motion hq (completed_alphabet h.second)
    intro z hz
    rw [← row]
    exact (h.circles z hz).2.2.2.1
  apply partition_of_motion hq (corrected_alphabet h.normalized.1 t)
  intro z hz
  rw [← products A B U V t z hz]
  exact (h.circles z hz).2.2.2.2 t ht

theorem Frame.family (h : Frame A B U V q) (hq : q ≠ 0) : Family A B U V q := by
  refine ⟨h.first, h.second, fun z hz => ⟨fun i => ?_, fun i => ?_, ?_, ?_, fun t ht => ?_⟩⟩
  · rw [vary, norm_mul, norm_zpow, hz, one_zpow, mul_one]
    exact Complex.norm_eq_one_of_pow_eq_one (h.first i) hq
  · rw [vary, norm_mul, norm_zpow, hz, one_zpow, mul_one]
    exact Complex.norm_eq_one_of_pow_eq_one (h.second i) hq
  · rw [row]
    exact h.rows.1.moves z hz
  · rw [row]
    exact h.rows.2.moves z hz
  rw [products A B U V t z hz]
  exact (h.lags t ht).moves z hz

end ConductorDescent.Motion
