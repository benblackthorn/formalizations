module

import RFT31FaceResult
public import RFT31FaceStatement
import RFT31OriginalSixCircles
public import RFT31OriginalSixDirections
public import RFT31Mod60Lists
import RFT31OriginalSixSeparated
import RFT31CanonicalPartition

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot.FaceBridge

open Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.LaurentImages
open Legendre.Kary.Signed.Laurent.FourierNewton.Roster
open Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth
open Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action.Eighteen

/-- One candidate, one displayed list, and the original notion of tracking.
This is a specialization, not a replacement for the generic printed claim. -/
theorem candidate_package {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 60) :
    let D := asList (Mod60.display ζ candidate18)
    Displayed.table candidate18 ∧
    Mod60.directions candidate18 ∧
    faithful D route18 ∧
    apart D ∧
    (∀ i j : Origin, tracked (supplied D i) (supplied D j) ↔ block i = block j) ∧
    Displayed.support ζ candidate18 ∧
    Displayed.circles ζ candidate18 ∧
    (∀ ω : ℂ, IsPrimitiveRoot ω 26 → Displayed.each D (Displayed.outside ω)) := by
  have hb : Displayed.ByLeaders.bounded candidate18.extra := by
    rw [extra_exact]
    exact extra_narrow
  have he : Displayed.ByLeaders.exclusions candidate18.extra := by
    rw [extra_exact]
    exact six_exclusions
  have hs := candidate_support hζ
  have hc := Displayed.allConductorFixedShore.2.2 ζ hζ candidate18 candidate_table
  refine ⟨candidate_table, candidate_directions, ?_, candidate_separated hζ,
    Iff.mp (Displayed.ByLeaders.kernel_iff (B := candidate18) hζ hb) he,
    hs, hc, ?_⟩
  · refine ⟨route_onto18, route_anchor18, ?_⟩
    intro i
    have hi : Mod60.narrow (Mod60.input candidate18 i) := by
      cases i with
      | inl j => exact indexed_narrow j
      | inr j => exact extra_narrow j
    rw [Mod60.resource ζ candidate18 i]
    exact (Mod60.complete hζ hi (target_narrow (route18 i))).mp (route_direct18 i)
  · intro ω hω
    exact (hc.2 ω hω).2.2 hs

end RFT31.OriginalSix.Pilot.FaceBridge
