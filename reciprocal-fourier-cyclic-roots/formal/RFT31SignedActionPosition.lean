module

public import RFT31SignedActionStatement
import Mathlib.Tactic.Abel

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

theorem composePos (r q : Timeˣ) (s t j : Time) (e f : Bool) :
    pos r s e (pos q t f j) = pos (r*q) (pos r s e t) (bit e f) j := by
  cases e <;> cases f <;>
    simp only [pos,bit,Bool.false_eq_true,ite_true,ite_false,Bool.not_false,Bool.not_true,
      Units.val_mul,mul_add,mul_sub,mul_assoc] <;> abel

theorem inversePos (r : Timeˣ) (s : Time) (e : Bool) :
    pos r s e (undoShift r s e) = 0 := by
  cases e <;> simp [pos,undoShift,r.mul_inv_cancel_left]

theorem toggleCompose (e f b : Bool) :
    toggle e (toggle f b) = toggle (bit e f) b := by
  cases e <;> cases f <;> cases b <;> rfl

theorem bitCancel (e : Bool) : bit e e = false := by cases e <;> rfl

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action
