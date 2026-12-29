module

public import RFT31SignedActionPosition
import Mathlib.Algebra.GroupWithZero.Units.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

theorem readSample (r : Timeˣ) (s : Time) (e : Bool) (x : Row) (j : Time) :
    sample r s e x j = ratio e (x (pos r s e j)) (x s) := by
  cases e <;> rfl

theorem composedRatio (e f : Bool) (x y z : ℂ) (hz : z ≠ 0) :
    ratio f (ratio e x z) (ratio e y z) = ratio (bit e f) x y := by
  cases e <;> cases f
  · exact div_div_div_cancel_right₀ hz x y
  · exact div_div_div_cancel_right₀ hz y x
  · exact div_div_div_cancel_left₀ x y hz
  · exact div_div_div_cancel_left₀ y x hz

theorem actRow (r q : Timeˣ) (s t : Time) (e f : Bool) {x : Row} (hn : x s ≠ 0) :
    sample q t f (sample r s e x) =
      sample (r*q) (pos r s e t) (bit e f) x := by
  funext j
  rw [readSample, readSample r, readSample r, readSample (r*q),
    composedRatio _ _ _ _ _ hn, composePos]

theorem unitRowAction {x : Row} (h : x 0 = 1) : sample 1 0 false x = x := by
  funext j
  simp [sample,h]

theorem undoRow (r : Timeˣ) (s : Time) (e : Bool) {x : Row} (h : x 0 = 1) (hn : x s ≠ 0) :
    sample r⁻¹ (undoShift r s e) e (sample r s e x) = x := by
  rw [actRow _ _ _ _ _ _ hn,mul_inv_cancel,inversePos,bitCancel,unitRowAction h]

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action
