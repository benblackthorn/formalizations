module

public import RFT31Mod60Phase
import Mathlib.Algebra.GroupWithZero.Units.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Mod60

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

variable {ζ : ℂ}

theorem letter (hζ : IsPrimitiveRoot ζ 60) (X : Digits) (v : ℤ) (b : Bool) (j : Time) :
    Further.signed (raw ζ X) b (ζ ^ v) j = ζ ^ digit X v b j := by
  have hn := hζ.ne_zero (by decide)
  change (ζ ^ (10 : ℕ)) ^ X.color b j * (ζ ^ v) ^ X.height b j =
    ζ ^ (((10 : ℕ) : ℤ) * (X.color b j : ℤ) + v * X.height b j)
  rw [zpow_add₀ hn, zpow_mul, zpow_mul]
  simp only [zpow_natCast]

theorem quotient (hζ : IsPrimitiveRoot ζ 60) (X : Digits) (v : ℤ) (b : Bool)
    (i j : Time) :
    Further.source (raw ζ X) (ζ ^ v) b i / Further.source (raw ζ X) (ζ ^ v) b j =
      ζ ^ (digit X v b i - digit X v b j) := by
  have hn := hζ.ne_zero (by decide)
  have hu : Further.signed (raw ζ X) b (ζ ^ v) 0 ≠ 0 := by
    rw [letter hζ]
    exact zpow_ne_zero _ hn
  let w := Further.signed (raw ζ X) b (ζ ^ v)
  change (w i / w 0) / (w j / w 0) = _
  rw [div_div_div_cancel_right₀ hu, zpow_sub₀ hn]
  exact congrArg₂ (· / ·) (letter hζ X v b i) (letter hζ X v b j)

theorem targetRead (hζ : IsPrimitiveRoot ζ 60) (Y : Digits) (b : Bool) (j : Time) :
    Further.source (raw ζ Y) (ζ ^ 12) b j = ζ ^ baseDigit Y b j := by
  have hn := hζ.ne_zero (by decide)
  change Further.signed (raw ζ Y) b (ζ ^ (12 : ℕ)) j /
    Further.signed (raw ζ Y) b (ζ ^ (12 : ℕ)) 0 = _
  rw [← zpow_natCast, letter hζ, letter hζ, baseDigit, zpow_sub₀ hn, Nat.cast_ofNat]

theorem moved (hζ : IsPrimitiveRoot ζ 60) (X : Digits) (m : Move60) (b : Bool)
    (j : Time) :
    view m.frame (Further.source (raw ζ X) (turn (phaseTurn hζ m) (ζ ^ 12))) b j =
      ζ ^ movedDigit X m b j := by
  rw [turnRead hζ]
  unfold view sample movedDigit
  cases hr : m.frame.rev b
  · simpa only [Bool.false_eq_true, ite_false] using
      quotient hζ X (shift m) (toggle m.frame.swap b)
        (m.frame.shift b + (m.frame.time : Time) * j) (m.frame.shift b)
  · simpa only [ite_true] using
      quotient hζ X (shift m) (toggle m.frame.swap b)
        (m.frame.shift b) (m.frame.shift b - (m.frame.time : Time) * j)

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Mod60
