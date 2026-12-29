module

public import RFT31PrintedUnmarkedStatement
public import RFT31PrintedUnmarkedProof
import RFT31OriginalSixPackage
import RFT31FaceSets
import RFT31Mod60Lists
import RFT31Mod60Phase
import RFT31MotionTransport

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle
open RFT31.OriginalSix.Pilot.FaceBridge

/-- Reuse the archived P17 certificate on its original normalized target. -/
theorem marked_zero_readback : Marked (0 : Target) :=
  marked_of_readback (j := 0) rfl

/-- Read the original P26 result at its actual target, without assuming
a phase identification between P17 and P26. The row proof is an input. -/
theorem marked_seven_of_p26
    (p26 : ∀ u ω : ℂ, IsPrimitiveRoot u 3 → IsPrimitiveRoot ω 26 →
      ∀ t : ℂ, IsOfFinOrder t → fullEnds ω (started (25 : Fin 29) u t)) :
    Marked (7 : Target) := by
  intro ζ ω hζ hω t ht
  obtain ⟨_, _, _, _, hblocks, _, _, _⟩ := candidate_package hζ
  have htrack : tracked (started (25 : Fin 29) (ζ ^ 20))
      ((originalDisplay ζ).circle (7 : Target)) := by
    have hp := (hblocks (.inl (25 : Fin 29)) (.inl (10 : Fin 29))).2 (by rfl)
    have htarget : candidate18.target (7 : Target) =
        Mod60.input candidate18 (.inl (10 : Fin 29)) := rfl
    change tracked (supplied (asList (Mod60.display ζ candidate18)) (.inl (25 : Fin 29)))
      (Further.source (Mod60.raw ζ (candidate18.target (7 : Target))))
    rw [htarget, ← Mod60.resource ζ candidate18 (.inl (10 : Fin 29))]
    exact hp
  exact fullRead (allTracked hω (p26 (ζ ^ 20) ω (Mod60.third hζ) hω) htrack t ht)

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered
