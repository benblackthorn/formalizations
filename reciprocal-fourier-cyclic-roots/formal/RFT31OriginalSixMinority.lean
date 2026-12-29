module

public import RFT31OriginalSixSites

public section

noncomputable section
namespace RFT31.OriginalSix.Pilot.FaceBridge

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.Laurent.FourierNewton.Roster.Fifth
open NinthRoster Mod60

/-- Sum of the heights of one strand over all times. -/
abbrev levelSum18 (Y : Digits) (b : Bool) : ℤ := ∑ i : Time, Y.height b i

/-- Twelve literal rows, each with eight static and eighteen moving sites. -/
theorem level_total18 (d : Fin 6) (b : Bool) :
    levelSum18 (SixInputs.X d) b = 18 ∨ levelSum18 (SixInputs.X d) b = -18 := by
  unfold levelSum18
  rw [← Equiv.sum_comp index.symm ((SixInputs.X d).height b)]
  fin_cases d <;> cases b <;> decide

private theorem gap_sum18 (Y : Digits) (b : Bool) (i : Time) :
    (∑ j : Time, gapH Y b i j) = 26 * Y.height b i - levelSum18 Y b := by
  unfold gapH levelSum18
  rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,ZMod.card,nsmul_eq_mul]; norm_num

/-- Orientation sign combining parameter reflection with time reversal. -/
abbrev slope18 (m : Move60) (b : Bool) := signAt m.reflect (signAt (m.frame.rev b) 1)

private theorem level_move18 {a d : Fin 6} {m : Move60}
    (ok : accept (SixInputs.X a) (SixInputs.X d) m = true)
    (b : Bool) (i j : Time) :
    gapH (SixInputs.X d) b i j =
      slope18 m b * gapH (SixInputs.X a) (sourceBit m b)
        (sitePerm18 m b i) (sitePerm18 m b j) := by
  rw [(read_move (extra_narrow a) (extra_narrow d) ok b i j).1]
  change signAt m.reflect (signAt (m.frame.rev b)
    (gapH (SixInputs.X a) (sourceBit m b) (siteAt m b i) (siteAt m b j))) =
    slope18 m b * gapH (SixInputs.X a) (sourceBit m b) (siteAt m b i) (siteAt m b j)
  cases e : m.reflect <;> cases f : m.frame.rev b <;> simp [slope18,signAt,
      P1827Certificate.signed,e,f]

/-- A constant vertical offset cannot exchange the 8-site and 18-site
layers. The sign is arbitrary and both original source bits are allowed. -/
theorem minority18 {a d : Fin 6} {m : Move60}
    (ok : accept (SixInputs.X a) (SixInputs.X d) m = true) (b : Bool) (i : Time) :
    (SixInputs.X d).height b i = 0 ↔
      (SixInputs.X a).height (sourceBit m b) (siteAt m b i) = 0 := by
  have h : (∑ j : Time, gapH (SixInputs.X d) b i j) =
      slope18 m b * ∑ k : Time,
        gapH (SixInputs.X a) (sourceBit m b) (siteAt m b i) k := by
    rw [← Equiv.sum_comp (sitePerm18 m b)
      (gapH (SixInputs.X a) (sourceBit m b) (siteAt m b i)), Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => level_move18 ok b i j)
  rw [gap_sum18,gap_sum18] at h
  have u := level_total18 d b
  have v := level_total18 a (sourceBit m b)
  have g : slope18 m b = 1 ∨ slope18 m b = -1 := by
    cases e : m.reflect <;> cases f : m.frame.rev b <;> simp [slope18,signAt,
        P1827Certificate.signed,e,f]
  rcases g with g|g <;> rw [g] at h <;> omega

/-- P30, P33, P34, P35. -/
abbrev radial18 (i : Fin 6) : Prop := i.val = 0 ∨ 3 ≤ i.val

theorem periodic18 (i : Fin 6) (b : Bool) :
    radial18 i → ∀ j : Time, gapH (SixInputs.X i) b j (j+13) = 0 := by
  fin_cases i <;> cases b <;> decide

theorem no_cross18 {a d : Fin 6} (ha : radial18 a) (hd : ¬ radial18 d) :
    ¬ Mod60.direct (SixInputs.X a) (SixInputs.X d) := by
  rintro ⟨m,ok⟩
  have pair : ∃ j : Time, gapH (SixInputs.X d) false j (j+13) ≠ 0 := by
    have h : d=1 ∨ d=2 := by unfold radial18 at hd; omega
    rcases h with rfl|rfl
    · exact ⟨1,by decide⟩
    · exact ⟨0,by decide⟩
  obtain ⟨j,hj⟩ := pair
  apply hj
  rw [(read_move (extra_narrow a) (extra_narrow d) ok false j (j+13)).1]
  unfold signedGap
  rw [site_half, periodic18 a (sourceBit m false) ha]
  simp [signAt,P1827Certificate.signed]

end RFT31.OriginalSix.Pilot.FaceBridge
