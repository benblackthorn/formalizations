module

public import ConductorDescent.Interval.Patterns
import ConductorDescent.Boundary.Roots
import ConductorDescent.Interval.Test

/-!
# Recovering a parameter from two sites

Choose two sites of the same colour at consecutive heights. Their new ratio
is exactly the parameter. This also detects whether a point is in the larger
alphabet, including when the alphabet order has repeated prime factors.
-/

public section

namespace ConductorDescent

open Boundary

universe u

namespace Interval

variable {G : Type u} {p k : ℕ} {W : G → ℂ} {u : G → ℤ} {z : ℂ}

theorem unit_ne_zero (h : ‖z‖ = 1) : z ≠ 0 :=
  norm_ne_zero_iff.mp (by rw [h]; exact one_ne_zero)

/-- The alphabet is closed under all integer powers. -/
theorem root_zpow (h : z ∈ roots k) (j : ℤ) : z ^ j ∈ roots k := by
  change (z ^ j) ^ k = 1
  rw [← zpow_natCast, zpow_comm, zpow_natCast, h, one_zpow]

theorem root_mul {w : ℂ} (hz : z ∈ roots k) (hw : w ∈ roots k) : z * w ∈ roots k := by
  change (z * w) ^ k = 1
  rw [mul_pow, hz, hw, one_mul]

theorem root_div {w : ℂ} (hz : z ∈ roots k) (hw : w ∈ roots k) : z / w ∈ roots k := by
  change (z / w) ^ k = 1
  rw [div_pow, hz, hw, div_one]

/-- The chosen sites do not depend on the parameter. -/
theorem parameter_sites (hp : p ≠ 0) (hW : IsRow p W) (step : UnitStep W u) :
    ∃ x y, ∀ z : ℂ, z ≠ 0 → (W x * z ^ u x) / (W y * z ^ u y) = z := by
  obtain ⟨x, y, eq, diff⟩ := step
  refine ⟨x, y, fun z hz => ?_⟩
  rw [eq, mul_div_mul_left _ _ (letter_ne_zero hp (hW y)), ← zpow_sub₀ hz, diff, zpow_one]

variable [Group G] [Fintype G] {P : OrderedRows G} {U : SiteHeights G}

private theorem normalized_of_parameter (lo : 1 < p)
    (n : Fintype.card G = 4 * p - 1)
    (h : (P, U) ∈ testedAssignments p G (fun a b => AdjacentHeights a ∧ AdjacentHeights b))
    (dvd : p ∣ k) (hz : ‖z‖ = 1) (letter : z ∈ roots k) :
    rephase P U z ∈ normalizedPairs k G := by
  obtain ⟨lags, sums⟩ := circle_test p G lo n P U (forget_rule h)
  obtain ⟨⟨ha, hb, hf⟩, s, t⟩ := h.1
  exact ⟨⟨fun x => root_mul (letter_of_dvd dvd (ha x)) (root_zpow letter (U.1 x)),
    fun x => root_mul (letter_of_dvd dvd (hb x)) (root_zpow letter (U.2 x)),
    fun x hx => (lags z hz x).trans (hf x hx)⟩, (sums z hz).1.trans s, (sums z hz).2.trans t⟩

end Interval

open ConductorDescent.Interval

/-- If each row has consecutive heights, distinct unit parameters give distinct pairs.
For `p ∣ k`, the pair is over `μₖ` exactly when its parameter belongs to `μₖ`. -/
theorem circle_parameters :
  ∀ (k p : ℕ) (G : Type u) [Group G] [Fintype G],
    1 < p → 0 < k → p ∣ k → Fintype.card G = 4 * p - 1 →
    ∀ (P : OrderedRows G) (U : SiteHeights G),
    (P, U) ∈ testedAssignments p G (fun a b => AdjacentHeights a ∧ AdjacentHeights b) →
      Set.InjOn (rephase P U) {z : ℂ | ‖z‖ = 1} ∧
      ∀ z : ℂ, ‖z‖ = 1 → (rephase P U z ∈ normalizedPairs k G ↔ z ∈ roots k) := by
  intro k p G _ _ lo _ dvd n P U h
  obtain ⟨x, y, read⟩ := parameter_sites (by omega) h.1.1.1 (adjacent_steps lo h).1
  have recover (z : ℂ) (hz : ‖z‖ = 1) :
      (rephase P U z).1 x / (rephase P U z).1 y = z := read z (unit_ne_zero hz)
  constructor
  · intro z hz w hw eq
    exact (recover z hz).symm.trans ((congrArg (fun Q : OrderedRows G => Q.1 x / Q.1 y) eq).trans
      (recover w hw))
  · intro z hz
    refine ⟨fun hz' => ?_, normalized_of_parameter lo n h dvd hz⟩
    exact (recover z hz) ▸ root_div (hz'.1.1 x) (hz'.1.1 y)

end ConductorDescent
