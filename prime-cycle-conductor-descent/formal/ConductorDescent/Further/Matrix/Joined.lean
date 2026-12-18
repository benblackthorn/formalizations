module

import ConductorDescent.Further.Matrix.Sides
public import ConductorDescent.Further.Matrix.Four
import ConductorDescent.Further.Matrix.Evaluate
public import ConductorDescent.Further.Matrix.Exponent

/-!
# A determinant containing a prescribed mixed comparison

Including one mixed row makes the bound apply to the entire odd part
of the Smith exponent. At four slots we can also rule out a factor 23.
-/

public section

namespace ConductorDescent.Further.Minors

open Matrix

variable {l n d : ℕ} {M : Comparisons (l+1) n}


theorem joined (yes : HasCross M) :
    ∃ (D : ℤ) (c : ℕ), D ≠ 0 ∧ 1 ≤ c ∧ Split D l c ∧
      KillsComparisonTorsion M D.natAbs := by
  obtain ⟨j, nz, left, right⟩ := cross yes
  obtain ⟨A, h, i, hi⟩ := include_row (row M) j nz
  obtain ⟨s, c, cut, lo⟩ := h.cut hi left right
  obtain ⟨u, v, hu, hv, hc, f⟩ := cut.factors h.nz
  rw [Fintype.card_fin] at hu hv
  exact ⟨A.det, c.card, h.nz, lo, ⟨_, _, u, v, hu, hv, hc, f⟩, annihilates h.clears⟩

theorem bounded_above {M : Comparisons (l+2) n} (yes : HasCross M) :
    ∃ d, IsSmithExponent M d ∧ ∀ u, Odd u → u ∣ d → u ≤ comparisonBound (l+2) := by
  obtain ⟨D, c, nz, lo, split, kill⟩ := joined yes
  obtain ⟨d, h⟩ := minimal (Int.natAbs_pos.mpr nz) kill
  exact ⟨d, h, fun _ odd dvd => split.divisor lo nz odd (dvd.trans (divides h kill))⟩

theorem not_twenty_three {M : Comparisons 4 n} (yes : HasCross M) (h : IsSmithExponent M d) :
    ¬ 23 ∣ d := by
  obtain ⟨D, c, nz, lo, split, kill⟩ := joined yes
  intro dvd
  have div := dvd.trans (divides h kill)
  have limit := split.half lo
  have pos := Int.natAbs_pos.mpr nz
  exact split.no_twenty_three lo (by omega)

end ConductorDescent.Further.Minors
