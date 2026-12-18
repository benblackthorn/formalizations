module

public import ConductorDescent.Applications.OddRepresentative
import ConductorDescent.Applications.OddCoverage

/-!
# The 327 choices suffice for both orders

Cover each mask by an affine image, put the earlier one first
and use the least relative dilation. This retains the row order
up to one interchange.
-/

public section

namespace ConductorDescent.OddCatalog

theorem covers {S T : Finset (ZMod 29)} (ho : Motion.OddPair S T) :
    ∃ r ∈ roster, Relates S T (first r) (second r) ∨ Relates T S (first r) (second r) := by
  obtain ⟨i, hi, a, b, ha, hs⟩ := coverage ho.first
  obtain ⟨j, hj, c, e, hc, ht⟩ := coverage ho.second
  rcases le_total i j with h | h
  · obtain ⟨r, hr, he⟩ := representative ho hi hj h ha hs hc ht
    exact ⟨r, hr, Or.inl he⟩
  · have hr : Motion.OddPair T S := ⟨ho.second, ho.first, fun t => by
      rw [add_comm]
      exact ho.lags t⟩
    obtain ⟨r, hr, he⟩ := representative hr hj hi h hc ht ha hs
    exact ⟨r, hr, Or.inr he⟩

end ConductorDescent.OddCatalog
