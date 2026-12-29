module

public import RFT31PrintedUnmarkedStatement
import RFT31OriginalSixPackage
import RFT31Mod60Lists

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered

open NinthRoster NinthRoster.LaurentImages
open ThreePower.Circle
open Action.Eighteen
open RFT31.OriginalSix.Pilot.FaceBridge

/-- The four original indexed starts (zero-based) and their actual display targets. -/
@[expose] def PrintedOrdinalTarget (i : Fin 29) (k : Target) : Prop :=
  (i = 16 ∧ k = 0) ∨ (i = 17 ∧ k = 8) ∨
    (i = 25 ∧ k = 7) ∨ (i = 26 ∧ k = 10)

private theorem ordinal_tracking {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 60)
    (i j : Fin 29) (k : Target) (hb : block (.inl i) = block (.inl j))
    (hd : candidate18.target k = Mod60.input candidate18 (.inl j)) :
    let D := originalDisplay ζ
    tracked (supplied D (.inl i)) (D.circle k) ∧
      tracked (D.circle k) (supplied D (.inl i)) := by
  obtain ⟨_, _, _, _, hblocks, _, _, _⟩ := candidate_package hζ
  constructor
  · change tracked (supplied (asList (Mod60.display ζ candidate18)) (.inl i))
      (Further.source (Mod60.raw ζ (candidate18.target k)))
    rw [hd, ← Mod60.resource ζ candidate18 (.inl j)]
    exact (hblocks (.inl i) (.inl j)).2 hb
  · change tracked (Further.source (Mod60.raw ζ (candidate18.target k)))
      (supplied (asList (Mod60.display ζ candidate18)) (.inl i))
    rw [hd, ← Mod60.resource ζ candidate18 (.inl j)]
    exact (hblocks (.inl j) (.inl i)).2 hb.symm

/-- The original indexed-start presentation of each marked orbit is tracked in both
directions against its target. This uses the actual selected representative rows. -/
theorem printed_four_ordinal_tracking {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 60)
    (i : Fin 29) (k : Target) (h : PrintedOrdinalTarget i k) :
    let D := originalDisplay ζ
    tracked (supplied D (.inl i)) (D.circle k) ∧
      tracked (D.circle k) (supplied D (.inl i)) := by
  unfold PrintedOrdinalTarget at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ordinal_tracking hζ 16 0 0 rfl rfl
  · exact ordinal_tracking hζ 17 17 8 rfl rfl
  · exact ordinal_tracking hζ 25 10 7 rfl rfl
  · exact ordinal_tracking hζ 26 21 10 rfl rfl

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Displayed.Numbered
