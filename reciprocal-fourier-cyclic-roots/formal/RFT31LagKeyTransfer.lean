module

public import RFT31LagKeyStatement
import Mathlib.Tactic.Abel

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Mod60.LagKey

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open ThreePower.Circle ThreePower.Circle.Finite29.Dephase

variable {X Y : Digits} {m : Move60}

theorem control (hx : narrow X) (b : Bool) (d j : Time) :
    -2 ≤ (edge X b d j).rise ∧ (edge X b d j).rise ≤ 2 := by
  have hi := hx b j
  have hj := hx b (j+d)
  change -2 ≤ X.height b (j+d) - X.height b j ∧ X.height b (j+d) - X.height b j ≤ 2
  omega

theorem separate {t h : ℤ} (hl : -4 ≤ h) (hr : h ≤ 4) (he : (60 : ℤ) ∣ 5*t + 12*h) :
    h = 0 ∧ (12 : ℤ) ∣ t := by
  obtain ⟨k,hk⟩ := he
  have hd : (5 : ℤ) ∣ h := ⟨36*k - 3*t - 7*h,by omega⟩
  have hz : h = 0 := by omega
  exact ⟨hz,k,by omega⟩

theorem decode (m : Move60) {x y : Step}
    (hx : -2 ≤ x.rise ∧ x.rise ≤ 2) (hy : -2 ≤ y.rise ∧ y.rise ≤ 2)
    (h : (60 : ℤ) ∣ 5*y.tone + 12*y.rise - (5*x.tone + shift m*x.rise)) :
    shear m.phase.val m.reflect x y := by
  let r := if m.reflect then -x.rise else x.rise
  have hr : -2 ≤ r ∧ r ≤ 2 := by unfold r; split <;> omega
  have hh : 5*y.tone + 12*y.rise - (5*x.tone + shift m*x.rise) =
      5*(y.tone-x.tone-(m.phase.val : ℤ)*x.rise) + 12*(y.rise-r) := by
    unfold r shift
    cases eh : m.reflect <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> ring
  rw [hh] at h
  obtain ⟨he,hs⟩ := separate (by omega) (by omega) h
  exact ⟨sub_eq_zero.mp he,hs⟩

theorem subtract (X : Digits) (b : Bool) (v : ℤ) (d j : Time) :
    digit X v b (j+d) - digit X v b j =
      5*(edge X b d j).tone + v*(edge X b d j).rise := by
  simp only [digit]
  ring

theorem targetStep (Y : Digits) (b : Bool) (d j : Time) :
    baseDigit Y b (j+d) - baseDigit Y b j =
      5*(edge Y b d j).tone + 12*(edge Y b d j).rise := by
  rw [baseDigit, baseDigit, sub_sub_sub_cancel_right, subtract]

/-- The reversed step starts at s−r(j+d), NOT s−rj. Reversal and
inversion together keep the directed colour difference. -/
theorem sourceStep (X : Digits) (m : Move60) (b : Bool) (d j : Time) :
    movedDigit X m b (j+d) - movedDigit X m b j =
      let k := edge X (toggle m.frame.swap b) ((m.frame.time : Time)*d) (anchor m b d j)
      5*k.tone + shift m*k.rise := by
  let r : Time := m.frame.time
  let w := digit X (shift m) (toggle m.frame.swap b)
  let i := anchor m b d j
  have he : movedDigit X m b (j+d) - movedDigit X m b j = w (i+r*d) - w i := by
    unfold i w r anchor movedDigit
    cases h : m.frame.rev b <;>
      simp only [Bool.false_eq_true, ite_true, ite_false, mul_add, add_assoc,
        sub_sub_sub_cancel_right, sub_sub_sub_cancel_left]
    have hs : m.frame.shift b - ((m.frame.time : Time)*j + (m.frame.time : Time)*d) +
        (m.frame.time : Time)*d = m.frame.shift b - (m.frame.time : Time)*j := by abel
    rw [hs]
  rw [he]
  exact subtract X (toggle m.frame.swap b) (shift m) (r*d) i

end Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth.Mod60.LagKey
