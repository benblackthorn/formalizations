module

public import Cyc22SquareLayer

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

namespace Regular

open Cyc22.LengthInterface

/-- A second lost unit is present only at rank eight when m=10.
A lower rank would invalidate the bound and cannot be hidden here. -/
@[expose] def twoCap (q : ℂ) (m : ℕ) : Prop :=
  ∀ p∈losses q m, m≤(subFourier q p.1 p.2).rank + 2

theorem twice_sum (q : ℂ) (m : ℕ) (cap : twoCap q m) :
    Wt q m=((losses q m).card:ℤ)+((twiceLost q m).card:ℤ) := by
  rw [losses_only]
  calc
    _ = ∑ p∈losses q m, ((1:ℤ) +
        if (subFourier q p.1 p.2).rank+1<m then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro p h
      have t := cap p h
      have b := ((loss_iff q m p).mp h).2.2.2
      rw [on_width q (Finset.mem_filter.mp h).1]
      by_cases two : (subFourier q p.1 p.2).rank + 1 < m
      · have e : m = (subFourier q p.1 p.2).rank + 2 :=
          le_antisymm t (Nat.succ_le_of_lt two)
        rw [ite_eq_left two,e,Nat.cast_add,add_sub_cancel_left]; norm_num
      · have e : m = (subFourier q p.1 p.2).rank + 1 :=
          le_antisymm (le_of_not_gt two) (Nat.succ_le_of_lt b)
        rw [ite_eq_right two,e,Nat.cast_add,add_sub_cancel_left]; norm_num
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,twiceLost]
      congr 1
      exact indicator (losses q m) (fun p => (subFourier q p.1 p.2).rank+1<m)

theorem rank_eight (q : ℂ) (cap : twoCap q 10) (p : Cell) :
    p∈twiceLost q 10 ↔ p∈losses q 10 ∧ (subFourier q p.1 p.2).rank=8 := by
  rw [twiceLost,Finset.mem_filter]
  constructor
  · rintro ⟨h,e⟩
    have t : (subFourier q p.1 p.2).rank + 2 = 8 + 2 :=
      le_antisymm (Nat.succ_le_of_lt e) (cap p h)
    exact ⟨h,Nat.add_right_cancel t⟩
  · rintro ⟨h,e⟩
    exact ⟨h,by rw [e]; decide⟩

end Regular

end Grading

end Cyc22.Rect
