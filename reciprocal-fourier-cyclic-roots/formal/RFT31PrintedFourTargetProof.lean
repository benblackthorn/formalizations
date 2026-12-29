module

public import RFT31FaceStatement
public import RFT31PrintedUnmarkedStatement
import RFT31FaceCircles
import RFT31FaceReceive
import RFT31FaceSets
import RFT31OriginalSixPackage
import RFT31P1827Mu12Ends
import RFT31PrintedTwoInsideReaders
import RFT31PrintedTwoTargetClosed

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered

open NinthRoster NinthRoster.LaurentImages
open NinthRoster.P1827Certificate (fullEnds18_mu12 fullEnds27_mu12)
open RFT31.OriginalSix.Pilot.FaceBridge (candidate_package)

private theorem marked_representatives (j : Target)
    (hj : j = 0 ∨ j = 7 ∨ j = 8 ∨ j = 10) : Marked j := by
  rcases hj with rfl | rfl | rfl | rfl
  · exact clauses_zero_and_seven.1.2
  · exact clauses_zero_and_seven.2.2
  · exact marked_eight_of_inside18 (fun _ _ hu hω _ _ h12 => fullEnds18_mu12 hu hω h12)
  · exact marked_ten_of_inside27 (fun _ _ hu hω _ _ h12 => fullEnds27_mu12 hu hω h12)

/-- The four specified original labelled orbits have full reciprocal fibres
both at torsion parameters and at their actual torsion points. -/
theorem four_target_on_actual_orbits :
    Unmarked ∧
      ∀ j : Target, (j = 0 ∨ j = 7 ∨ j = 8 ∨ j = 10) →
        ∀ ζ ω : ℂ, IsPrimitiveRoot ζ 60 → IsPrimitiveRoot ω 26 →
          opposite ((originalDisplay ζ).circle j) ω := by
  refine ⟨clauses_zero_and_seven.1.1, ?_⟩
  intro j hj ζ ω hζ hω
  have shortAll := (readTable hζ (candidate_package hζ).1).2.1
  apply actualMark (shortAll j) hω
  intro t ht b
  obtain ⟨h0, hm, hf, he, hs, hc⟩ := marked_representatives j hj ζ ω hζ hω t ht b
  rw [exactCandidates hm.2.1] at hc
  exact ⟨h0, hm, hf, he, hs, hc⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered
