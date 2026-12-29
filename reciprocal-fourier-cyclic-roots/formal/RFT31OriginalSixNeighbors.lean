module

public import RFT31OriginalSixData
import RFT31OriginalSixMinority

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot.FaceBridge

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth
open NinthRoster Mod60

private abbrev start31 (b : Bool) : Time := if b then 2 else 0

private abbrev side31 (b : Bool) (v : ℕ) : Time :=
  if b = decide (v = 2) then 13 else 0

/-- The two zero-colour centres are consecutive. For each other static
colour, all occurrences have the same parity, separately on either bit. -/
private theorem static31 (b : Bool) : ∀ j : Time,
    (SixInputs.X 1).height b j = 0 →
      (SixInputs.X 1).color b j < 6 ∧
      ((SixInputs.X 1).color b j = 0 → j = start31 b ∨ j = start31 b + 1) ∧
      ((SixInputs.X 1).color b j ≠ 0 →
        13 * j = side31 b ((SixInputs.X 1).color b j)) := by
  cases b <;> decide

private theorem no_third31 (b : Bool) (u v : Time)
    (hu : (SixInputs.X 1).height b u = 0)
    (hv : (SixInputs.X 1).height b v = 0)
    (hc : (6 : ℤ) ∣ gapC (SixInputs.X 1) b u v)
    (ho : 13 * (v-u) = (13 : Time)) :
    (SixInputs.X 1).height b (u+u-v) ≠ 0 := by
  obtain ⟨lu,cu,pu⟩ := static31 b u hu
  obtain ⟨lv,cv,pv⟩ := static31 b v hv
  have c : (SixInputs.X 1).color b u = (SixInputs.X 1).color b v := by
    unfold gapC at hc
    omega
  have n : (0 : Time) ≠ 13 := by decide
  have ne : u ≠ v := by
    intro e
    rw [e,sub_self,mul_zero] at ho
    exact n ho
  by_cases z : (SixInputs.X 1).color b u = 0
  · have p := cu z
    have q := cv (c.symm.trans z)
    rcases p with rfl|rfl <;> rcases q with rfl|rfl
    · exact (ne rfl).elim
    · cases b <;> decide
    · cases b <;> decide
    · exact (ne rfl).elim
  · have a := pu z
    have e := pv (fun r => z (c.trans r))
    rw [mul_sub,e,a,c,sub_self] at ho
    exact (n ho).elim

/-- Input P31 cannot be sent to P32. In the destination A shore, 0,1
are equal static colours and the further minor site 25 is 0+0−1. -/
theorem not_31_32 : ¬ Mod60.direct (SixInputs.X 1) (SixInputs.X 2) := by
  rintro ⟨m,ok⟩
  have p := same_level18 ok false 0 1 (by decide)
  rw [show gapC (SixInputs.X 2) false 0 1 = 0 by decide] at p
  have h : (6 : ℤ) ∣ gapC (SixInputs.X 1) (sourceBit m false)
      (siteAt m false 0) (siteAt m false 1) := by
    unfold signedGap at p
    cases e : m.frame.rev false <;>
      simp only [e,signAt,P1827Certificate.signed,Bool.false_eq_true,↓reduceIte] at p <;> omega
  have u := (minority18 ok false 0).mp (by decide)
  have v := (minority18 ok false 1).mp (by decide)
  apply no_third31 _ _ _ u v h (site_odd m false)
  rw [← site_triple]
  exact (minority18 ok false (0+0-1)).mp (by decide)

end RFT31.OriginalSix.Pilot.FaceBridge
