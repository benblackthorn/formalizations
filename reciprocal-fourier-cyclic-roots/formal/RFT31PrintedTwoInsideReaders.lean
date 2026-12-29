module

public import RFT31PrintedUnmarkedStatement
import RFT31OriginalSixPackage
import RFT31FaceSets
import RFT31Mod60Lists
import RFT31Mod60Phase
import RFT31MotionResult

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle
open RFT31.OriginalSix.Pilot.FaceBridge

/-- Fill the inside guard only. Outside it, use the actual archived
outside theorem on the same original point and on both shores. -/
private theorem fromInside {i : Fin 29} {u ω : ℂ}
    (hu : IsPrimitiveRoot u 3) (hω : IsPrimitiveRoot ω 26)
    (inside : ∀ t : ℂ, IsOfFinOrder t → t ^ 12 = 1 → fullEnds ω (started i u t)) :
    ∀ t : ℂ, IsOfFinOrder t → fullEnds ω (started i u t) := by
  intro t ht
  by_cases h : t ^ 12 = 1
  · exact inside t ht h
  · exact ((actualStart i hu hω).1 t ht).2 h

/-- Target 8 has original representative P18, not a replacement curve. -/
theorem marked_eight_of_inside18
    (inside18 : ∀ u ω : ℂ, IsPrimitiveRoot u 3 → IsPrimitiveRoot ω 26 →
      ∀ t : ℂ, IsOfFinOrder t → t ^ 12 = 1 → fullEnds ω (started (17 : Fin 29) u t)) :
    Marked (8 : Target) := by
  intro ζ ω hζ hω t ht
  obtain ⟨_, _, _, _, hblocks, _, _, _⟩ := candidate_package hζ
  have htrack : tracked (started (17 : Fin 29) (ζ ^ 20))
      ((originalDisplay ζ).circle (8 : Target)) := by
    have hp := (hblocks (.inl (17 : Fin 29)) (.inl (17 : Fin 29))).2 rfl
    have htarget : candidate18.target (8 : Target) =
        Mod60.input candidate18 (.inl (17 : Fin 29)) := rfl
    change tracked (supplied (asList (Mod60.display ζ candidate18)) (.inl (17 : Fin 29)))
      (Further.source (Mod60.raw ζ (candidate18.target (8 : Target))))
    rw [htarget, ← Mod60.resource ζ candidate18 (.inl (17 : Fin 29))]
    exact hp
  have hu := Mod60.third hζ
  have hs := fromInside hu hω (inside18 (ζ ^ 20) ω hu hω)
  exact fullRead (allTracked hω hs htrack t ht)

/-- The supplied inside case is P27. Target 10 remains the actual
original representative P22, using their certified tracked relation. -/
theorem marked_ten_of_inside27
    (inside27 : ∀ u ω : ℂ, IsPrimitiveRoot u 3 → IsPrimitiveRoot ω 26 →
      ∀ t : ℂ, IsOfFinOrder t → t ^ 12 = 1 → fullEnds ω (started (26 : Fin 29) u t)) :
    Marked (10 : Target) := by
  intro ζ ω hζ hω t ht
  obtain ⟨_, _, _, _, hblocks, _, _, _⟩ := candidate_package hζ
  have htrack : tracked (started (26 : Fin 29) (ζ ^ 20))
      ((originalDisplay ζ).circle (10 : Target)) := by
    have hp := (hblocks (.inl (26 : Fin 29)) (.inl (21 : Fin 29))).2 (by rfl)
    have htarget : candidate18.target (10 : Target) =
        Mod60.input candidate18 (.inl (21 : Fin 29)) := rfl
    change tracked (supplied (asList (Mod60.display ζ candidate18)) (.inl (26 : Fin 29)))
      (Further.source (Mod60.raw ζ (candidate18.target (10 : Target))))
    rw [htarget, ← Mod60.resource ζ candidate18 (.inl (21 : Fin 29))]
    exact hp
  have hu := Mod60.third hζ
  have hs := fromInside hu hω (inside27 (ζ ^ 20) ω hu hω)
  exact fullRead (allTracked hω hs htrack t ht)

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered
