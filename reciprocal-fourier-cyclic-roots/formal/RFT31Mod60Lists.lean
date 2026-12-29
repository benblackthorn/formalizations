module

public import RFT31Mod60Compare
public import RFT31FifthSigned

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Mod60

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

variable {ζ : ℂ}

theorem words (ζ : ℂ) (i : Fin 29) :
    raw ζ (indexedStart i) = raw29 i (ζ^20) := by
  have hc : (raw ζ (indexedStart i)).color = (raw29 i (ζ^20)).color := by
    funext b j
    let k := Finite29.tone (Finite29.AnchorSlot.word i b) j.val
    change (ζ ^ 10) ^ (2 * k) = (ζ ^ 20) ^ k
    rw [pow_mul, ← pow_mul ζ]
  exact congrArg (fun c => Further.Raw.mk c (indexedStart i).height (indexedStart i).base) hc

theorem resource (ζ : ℂ) (B : Inventory) (i : Origin) :
    supplied (asList (display ζ B)) i = Further.source (raw ζ (input B i)) := by
  cases i with
  | inl j =>
    change started j (ζ ^ 20) = Further.source (raw ζ (indexedStart j))
    exact congrArg Further.source (words ζ j).symm
  | inr j => rfl

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Mod60
