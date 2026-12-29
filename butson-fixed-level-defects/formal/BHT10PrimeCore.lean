module

public import BHT10PrimeAnchor
public import BHT10PrimeGap

public section

/- The matrix, both full dimensions, the non-strict gap and the actual
   anchored pair. No claim comparing two other order-ten matrices. -/
noncomputable section

namespace BHT10

open Fourier Rational Physical
open scoped ComplexConjugate

attribute [local instance] Butson.ShiftChart.Swap.Graph.All.fivePrime

theorem anchor_five : (realAnchor 5, ratAnchor 5) = (10,5) := by
  rw [real_remove, rat_remove, real_five, rational_five]

theorem inversion_core (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    Fintype.card (Axis p) = 2*p ∧
    (∀ i c, seed p i c * conj (seed p i c) = 1) ∧
    (∀ i c, (seed p i c)^(2*p) = 1) ∧
    (∀ i k, (∑ c, seed p i c * conj (seed p k c)) =
      if i = k then ((2*p : ℕ) : ℂ) else 0) ∧
    Module.finrank ℝ (full p) = (9*p-3)/2 + gamma (p-1) ∧
    Module.finrank ℚ (physical p) = 5*p-1 ∧
    Module.finrank ℚ (physical p) + (2*p-5) ≤ Module.finrank ℝ (full p) ∧
    (p = 5 → (realAnchor p, ratAnchor p) = (10,5)) := by
  obtain ⟨size, unit, level, hh⟩ := inversion_BH p
  refine ⟨size, unit, level, hh, real_inversion p (by omega), rational_inversion p hp, ?_, ?_⟩
  · have h := gap p hp
    omega
  · intro e
    subst p
    exact anchor_five

end BHT10
