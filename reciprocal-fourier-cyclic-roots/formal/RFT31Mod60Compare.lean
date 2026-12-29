module

public import RFT31Mod60Rows
import RFT31FifthFrame
import RFT31FifthSigned

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Mod60

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

variable {ζ : ℂ}

/-- Exact digit comparison before any width assumption. -/
theorem accept_iff (hζ : IsPrimitiveRoot ζ 60) (X Y : Digits) (m : Move60) :
    accept X Y m = true ↔
      Further.source (raw ζ Y) (ζ^12) =
        view m.frame (Further.source (raw ζ X) (turn (phaseTurn hζ m) (ζ^12))) := by
  rw [accept, decide_eq_true_eq]
  constructor
  · intro h
    funext b j
    rw [targetRead hζ, moved hζ]
    exact (exactMod hζ _ _).mp (h b j)
  · intro h b j
    have he := congrFun (congrFun h b) j
    rw [targetRead hζ, moved hζ] at he
    exact (exactMod hζ _ _).mpr he

theorem direct_iff (hζ : IsPrimitiveRoot ζ 60) (X Y : Digits) :
    direct X Y ↔ oneRead (ζ^12) (Further.source (raw ζ X)) (Further.source (raw ζ Y)) := by
  constructor
  · rintro ⟨m,hm⟩
    exact ⟨phaseTurn hζ m,m.frame,(accept_iff hζ X Y m).mp hm⟩
  · rintro ⟨p,g,hg⟩
    obtain ⟨m,he,hf⟩ := allTurns hζ p g
    exact ⟨m,(accept_iff hζ X Y m).mpr (by rw [he,hf]; exact hg)⟩

theorem valid (hζ : IsPrimitiveRoot ζ 60) {X : Digits} (hx : narrow X) :
    shape (raw ζ X) := by
  refine ⟨?_,hx⟩
  intro b j
  change ((ζ ^ 10) ^ X.color b j) ^ 6 = 1
  rw [← pow_mul, Nat.mul_comm, pow_mul, (sixth hζ).pow_eq_one, one_pow]

theorem complete (hζ : IsPrimitiveRoot ζ 60) {X Y : Digits}
    (hx : narrow X) (hy : narrow Y) :
    direct X Y ↔ tracked (Further.source (raw ζ X)) (Further.source (raw ζ Y)) :=
  (direct_iff hζ X Y).trans
    (read_iff (fifth hζ) (shortSigned (valid hζ hx)) (shortSigned (valid hζ hy)))

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Mod60
