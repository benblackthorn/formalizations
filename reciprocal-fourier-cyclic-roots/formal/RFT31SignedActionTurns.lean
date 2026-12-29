module

public import RFT31SignedActionStatement
public import RFT31MotionTurn
import Mathlib.Algebra.GroupWithZero.Units.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

/-- Composition of two parameter turns. -/
noncomputable abbrev joined (p q : Turn) : Turn :=
  ⟨turn p q.a,(turnTwelfth p q.a).mpr q.twelfth, bit p.reflect q.reflect⟩

/-- Turn undoing the given scale and reflection. -/
noncomputable abbrev reverseTurn (p : Turn) : Turn :=
  ⟨if p.reflect then p.a else p.a⁻¹,by
    split
    · exact p.twelfth
    · rw [inv_pow,p.twelfth,inv_one],p.reflect⟩

theorem turnJoin (p q : Turn) (t : ℂ) : turn p (turn q t) = turn (joined p q) t := by
  cases hp : p.reflect <;> cases hq : q.reflect <;>
    simp [turn, bit, hp, hq, mul_assoc, mul_comm, mul_left_comm]

theorem turnReverse (p : Turn) (t : ℂ) : turn p (turn (reverseTurn p) t) = t := by
  cases hp : p.reflect <;>
    simp [turn, hp, ← mul_assoc, turnNonzero p]
  rw [mul_right_comm, mul_inv_cancel₀ (turnNonzero p), one_mul]

theorem turnPlain (t : ℂ) : turn plainTurn t = t := by simp [turn]

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Action
