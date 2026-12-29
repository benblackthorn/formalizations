module

public import RFT31PrintedOrdinalTracking
public import RFT31FaceStatement
import RFT31PrintedFourTargetOrbitConformance
import RFT31OriginalSixPackage
import RFT31FaceReceive
import RFT31SignedActionEquivalence
import RFT31MotionTurn

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered

open NinthRoster NinthRoster.LaurentImages
open Action TorsionPoint
open RFT31.OriginalSix.Pilot.FaceBridge

private theorem orbit_subset {F G : Presentation} (hF : clean F)
    (h : tracked F G) {X : Point} (hx : inOrbit G X) : inOrbit F X := by
  obtain ⟨t, ht, k, hk⟩ := hx
  obtain ⟨p, hp⟩ := h
  obtain ⟨g, hg⟩ := hp t ht
  refine ⟨turn p t, turnNorm p ht, compose g k, ?_⟩
  rw [hk, hg]
  exact composeView g k (fun b => (hF _ (turnNorm p ht) b).2)

private theorem marked_index {i : Fin 29} {k : Target}
    (h : PrintedOrdinalTarget i k) : k = 0 ∨ k = 7 ∨ k = 8 ∨ k = 10 := by
  unfold PrintedOrdinalTarget at h
  rcases h with ⟨_, hk⟩ | ⟨_, hk⟩ | ⟨_, hk⟩ | ⟨_, hk⟩
  · exact Or.inl hk
  · exact Or.inr (Or.inr (Or.inl hk))
  · exact Or.inr (Or.inl hk)
  · exact Or.inr (Or.inr (Or.inr hk))

/-- The actual torsion points of each marked native indexed-start presentation
inherit its displayed representative's full reciprocal fibres. -/
theorem printed_four_ordinal_actual_points {ζ ω : ℂ}
    (hζ : IsPrimitiveRoot ζ 60) (hω : IsPrimitiveRoot ω 26)
    (i : Fin 29) (k : Target) (h : PrintedOrdinalTarget i k) :
    ∀ X, inOrbit (supplied (originalDisplay ζ) (.inl i)) X →
      torsionPair X → schemes ω X := by
  intro X hx ht
  have hshort := (readTable hζ (candidate_package hζ).1).2.1 k
  have htrack := (printed_four_ordinal_tracking hζ i k h).2
  have hx' : inOrbit ((originalDisplay ζ).circle k) X :=
    orbit_subset (shortClean hshort) htrack hx
  exact (four_target_orbit_conforms.2 k (marked_index h) ζ ω hζ hω).2 X hx' ht

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered
