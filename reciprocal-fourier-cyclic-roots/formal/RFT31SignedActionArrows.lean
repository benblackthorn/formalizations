module

import RFT31OriginalSixCandidate
public import RFT31SignedActionVerified
public import RFT31SignedActionResult
public import RFT31Mod60Lists
import RFT31Mod60Result

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

open Mod60

open RFT31.OriginalSix.Pilot.FaceBridge renaming indexed_narrow → shortIndex

/-- The two indexed starts are related by an accepted move. -/
abbrev joinedAt (i j : Fin 29) := direct (indexedStart i) (indexedStart j)

theorem joinedSelf (i : Fin 29) : joinedAt i i := digitRefl (shortIndex i)

/-- Decode the original signed words with the supplied primitive third root. -/
theorem originalStarts {u : ℂ} (hu : IsPrimitiveRoot u 3) (i j : Fin 29) :
    joinedAt i j ↔ related (started i u) (started j u) := by
  obtain ⟨ζ,hζ,rfl⟩ := chooseAlphabet hu
  have h := matching hζ (shortIndex i) (shortIndex j)
  rw [words, words] at h
  exact h

theorem fixedArrows {u : ℂ} (hu : IsPrimitiveRoot u 3) (i : Fin 29) :
    ∃ p g, fixed (started (leader (part i)) u) (started i u) p g :=
  (originalStarts hu _ _).mp (fromLeader i)

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action
