module

public import RFT31PrintedUnmarkedStatement

public import RFT31OriginalSixPackage
import RFT31FaceResult

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open Action.Eighteen
open RFT31.OriginalSix.Pilot.FaceBridge

/-- Every original presentation has a representative, and these 18
representatives are distinct under the displayed signed action. -/
theorem original_roster {ζ : ℂ} (hz : IsPrimitiveRoot ζ 60) :
    let D := originalDisplay ζ
    apart D ∧ ∃ f : Origin → Target, Function.Surjective f ∧
      ∀ i, tracked (supplied D i) (D.circle (f i)) := by
  obtain ⟨_, _, hf, ha, _, _, _, _⟩ := candidate_package hz
  exact ⟨ha, route18, hf.1, hf.2.2⟩

/-- The two original fixed-row results and all unconditional claims
on the supplied circles and their representatives. -/
theorem unmarked_original :
    ternaryClause ∧ ninthClause ∧ ∀ ζ : ℂ, IsPrimitiveRoot ζ 60 → CircleCore ζ := by
  refine ⟨allConductorFixedShore.1, allConductorFixedShore.2.1, ?_⟩
  intro ζ hz
  unfold CircleCore
  obtain ⟨_, _, _, _, _, _, hc, ho⟩ := candidate_package hz
  refine ⟨hc.1.2, ?_⟩
  intro ω hw
  have h := ho ω hw
  exact ⟨fun i => (h.1 i).1, fun j => (h.2 j).2⟩

theorem unmarked_conforms : Unmarked := unmarked_original

/-- Once a historical label has been read, only its all-torsion
full-fibre assertion remains. No label is selected here. -/
theorem clauses_iff_marked (j : Target) : Clauses j ↔ Marked j := by
  change (Unmarked ∧ Marked j) ↔ Marked j
  exact ⟨And.right, And.intro unmarked_conforms⟩

/-- If an authenticated readback identifies the designated index with the
one already certified in the display, that certificate applies verbatim. -/
theorem marked_of_readback {j : Target} (hj : j = candidate18.opposite) : Marked j := by
  unfold Marked
  intro ζ ω hz hw
  subst j
  obtain ⟨_, _, _, _, _, _, hc, _⟩ := candidate_package hz
  exact ((hc.2 ω hw).2.1).1

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered
