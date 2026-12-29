module

public import RFT31LagKeySigns
public import RFT31LagKeyTransfer
import Mathlib.Tactic.Abel

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Mod60.LagKey

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

variable {X Y : Digits} {m : Move60}

theorem pullback (hx : narrow X) (hy : narrow Y) (hm : accept X Y m = true)
    (b : Bool) (d j : Time) :
    shear m.phase.val m.reflect
      (edge X (toggle m.frame.swap b) ((m.frame.time : Time)*d) (anchor m b d j))
      (edge Y b d j) := by
  rw [accept,decide_eq_true_eq] at hm
  have ha := dvd_sub (hm b (j+d)) (hm b j)
  have hb : (60 : ℤ) ∣ (baseDigit Y b (j+d) - baseDigit Y b j) -
      (movedDigit X m b (j+d) - movedDigit X m b j) := by
    rwa [sub_sub_sub_comm]
  rw [targetStep,sourceStep] at hb
  exact decode m (control hx _ _ _) (control hy _ _ _) hb

theorem prev (m : Move60) (b : Bool) (d j : Time) :
    anchor m b d (j-d) =
      if m.frame.rev b then anchor m b d j + (m.frame.time : Time)*d
      else anchor m b d j - (m.frame.time : Time)*d := by
  unfold anchor
  cases he : m.frame.rev b <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, mul_add, mul_sub] <;> abel

theorem nextSlot (m : Move60) (b : Bool) (d j : Time) :
    anchor m b d (j+d) =
      if m.frame.rev b then anchor m b d j - (m.frame.time : Time)*d
      else anchor m b d j + (m.frame.time : Time)*d := by
  unfold anchor
  cases he : m.frame.rev b <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, mul_add] <;> abel

/-- Reversal interchanges the incoming and outgoing arms. It does not
negate the hue, nor is there any independent relabelling of lags. -/
theorem preservedSymbol (hx : narrow X) (hy : narrow Y) (hm : accept X Y m = true)
    (b : Bool) (d j : Time) :
    symbol Y b d j =
    symbol X (toggle m.frame.swap b) ((m.frame.time : Time)*d) (anchor m b d j) := by
  have h := markShear (pullback hx hy hm b d (j-d)) (pullback hx hy hm b d j)
    (pullback hx hy hm b d (j+d))
  rw [prev, nextSlot] at h
  cases he : m.frame.rev b
  · simp only [he, Bool.false_eq_true, ite_false] at h
    exact h
  · simp only [he, ite_true] at h
    exact h.trans (markReverse _ _ _)

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Mod60.LagKey
