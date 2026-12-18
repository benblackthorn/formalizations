module

public import ConductorDescent.Applications.ParityLags
public import ConductorDescent.Applications.ParityCounts
import ConductorDescent.Applications.SlotDivisibility

/-!
# Two integer tests at the order-two time character

The identity bin gives one exact quadratic equation. Each other bin
gives divisibility by five. These tests concern only signed histograms,
with no information required at the other time characters.
-/

public section

namespace ConductorDescent

/-- Squared imbalance summed over the letters of a word. -/
@[expose]
noncomputable def signEnergy (W : CyclicTime 24 → ℂ) : ℤ :=
  ∑ u ∈ Finset.univ.image W, imbalance W u ^ 2

variable {A B : CyclicTime 24 → ℂ}

private theorem transfer {W : CyclicTime 24 → ℂ} (hw : ∀ i, ‖W i‖ = 1) :
    signEnergy W = ∑ t, timeParity t * (productCount W t 1 : ℤ) :=
  ((parity_lags hw 1).trans (parity_diagonal W)).symm

theorem SplitPair.parity_energy (hp : SplitPair 5 A B) :
    5 * (signEnergy A + signEnergy B) -
      (signEnergy (fifthWord A) + signEnergy (fifthWord B)) = 200 := by
  rw [transfer hp.1, transfer hp.2.1, transfer (unit_fifth hp.1), transfer (unit_fifth hp.2.1),
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum,
    ← Finset.sum_sub_distrib]
  calc
    _ = ∑ t : CyclicTime 24, timeParity t * ((if t = 1 then 200 else 0) - 8) := by
      apply Finset.sum_congr rfl
      intro t _
      rw [← identity_balance hp]
      ring
    _ = 200 := by
      simp only [mul_sub, mul_ite, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true, parity_one, one_mul, ← Finset.sum_mul, parity_sum, zero_mul,
        sub_zero]

theorem SplitPair.parity_divisible (hp : SplitPair 5 A B) {z : ℂ} (hz : z ≠ 1) :
    (5 : ℤ) ∣ parityBin (fifthWord A) z + parityBin (fifthWord B) z := by
  rw [← parity_lags (unit_fifth hp.1), ← parity_lags (unit_fifth hp.2.1),
    ← Finset.sum_add_distrib]
  apply Finset.dvd_sum
  intro t _
  have h := physical_bins hp (dvd_refl 5) t hz
  rw [label_products, label_products] at h
  rw [← mul_add, ← Nat.cast_add]
  exact dvd_mul_of_dvd_right (by exact_mod_cast h) _

end ConductorDescent
