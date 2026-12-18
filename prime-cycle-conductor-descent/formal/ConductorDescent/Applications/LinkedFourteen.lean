module

public import ConductorDescent.Statements.ResidueWords
public import ConductorDescent.Applications.MaskCounts
import ConductorDescent.Applications.UnequalBin
import ConductorDescent.Applications.FoldedExclusion
import ConductorDescent.Applications.SharedCoverage
import ConductorDescent.Applications.SharedExchange

/-!
# The four-against-fourteen exclusion

After the preliminary tests, the masks at two differ. The second
has five sites. If the first has five, exchange the masks if needed
to order their differences. If it has fifteen, use reflection to
orient the common part. Both sign tests exclude a lift.
-/

public section

namespace ConductorDescent

open Triples OddCatalog
open Progression (Coeffs)

private theorem no_five {A X Z : Part} {u v : Coeffs} {i : ℕ}
    (h : Unequal.Remaining i A X Z u v) (hx : X.card = 5) : False := by
  rcases le_total (Triples.index (X \ Z)) (Triples.index (Z \ X)) with hs | hs
  · exact SharedSigns.no_ordered h.data hx h.reduced hs
  exact SharedSigns.no_ordered (SharedSigns.exchange h.data hx) h.data.right h.reduced hs

/-- A translated reflection identifies the masks at one. Such a frame with
four and fourteen zeros cannot lift to a normalized pair over the 25th roots. -/
theorem linked_four_fourteen :
  ∀ u v : ResidueWord, occupiedResidues u = {0, 1, 2, 3} → occupiedResidues v = {0, 1, 2, 3} →
    (residueMask u 0).card = 4 → (residueMask v 0).card = 14 →
    (residueMask u 1).card = 5 → (residueMask v 1).card = 5 →
    (∃ t : CyclicTime 29, (residueMask u 1).image (fun j => t * j⁻¹) = residueMask v 1) →
    ¬ ∃ (ξ : ℂ) (A B : CyclicTime 29 → ℂ), IsPrimitiveRoot ξ 25 ∧
      (A, B) ∈ normalizedPairs 25 (CyclicTime 29) ∧
      IsResidueWord ξ A u ∧ IsResidueWord ξ B v := by
  rintro x y hx hy hx₀ hy₀ hx₁ hy₁ ⟨s,ha⟩ ⟨ξ,A,B,hξ,pair,he,hf⟩
  have left := remaining_mask_sizes ξ hξ A x pair.2.1 he hx hx₀ hx₁
  have right := right_mask_sizes hξ pair.2.2 hf hy hy₀ hy₁
  have h : Twin.Low x y s :=
    ⟨hx,hy,hx₀,hy₀,hx₁,hy₁,ha,left.2.2.2.2.2,right.1,right.2,lift_tests hξ pair he hf⟩
  obtain ⟨size,a,b,unit,i,remaining⟩ :=
    (Unequal.frame h.aligned (Unequal.from_bin h)).remaining
  rcases size with five | fifteen
  · apply no_five remaining
    rwa [pull_card unit]
  have n : (pull a b (places x 2)).card = 15 := by rwa [pull_card unit]
  exact Folded.not_fifteen remaining n (SparseRows.reflection remaining n)

end ConductorDescent
