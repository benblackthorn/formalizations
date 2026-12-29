/- The only slope obstruction is at the midpoint of the transposition.
   A single generator suffices at each anchor. -/
module

public import BHT11SwapAllMove

import Mathlib.Algebra.Field.ZMod

public section

namespace Butson.ShiftChart.Swap.Graph.All
noncomputable section
attribute [local instance] fivePrime

private theorem fixed_one {a : F} (ha : twist a = a) : Spoke a 1 := by
  by_cases h : a = 1
  · subst a
    have f0 : twist 0 = 0 := by
      apply twist_fixed
      · intro h3
        apply two_ne
        calc
          (2 : F) = 5 - 3 := by ring
          _ = 0 := by rw [five, ← h3, sub_self]
      · intro h4
        apply (one_ne_zero : (1 : F) ≠ 0)
        calc
          (1 : F) = 5 - 4 := by ring
          _ = 0 := by rw [five, ← h4, sub_self]
    exact ⟨0,zero_ne_one,by rw [twist_one,f0,one_mul]⟩
  exact ⟨1,Ne.symm h,by rw [ha,twist_one,one_mul]⟩

private theorem fixed_ratio {a : F} (ha : twist a = a) :
    ∃ g : F, g ≠ 0 ∧ Ratio a g ∧ (a = 1 → g = -1) ∧ (a ≠ 1 → g^2 = -1) := by
  have h3 : a ≠ 3 := by
    intro e
    subst a
    exact four_three (twist_three.symm.trans ha)
  have h4 : a ≠ 4 := by
    intro e
    subst a
    exact four_three (ha.symm.trans twist_four)
  let g : F := (a-4)/(a-3)
  have hg : g ≠ 0 := div_ne_zero (sub_ne_zero.mpr h4) (sub_ne_zero.mpr h3)
  have step : g * (a-3) = a-4 := div_mul_cancel₀ _ (sub_ne_zero.mpr h3)
  have d : Spoke a g := ⟨3,h3.symm,by rw [ha,twist_three,step]⟩
  have r : Ratio a g := ⟨1,one_ne_zero,fixed_one ha,by rw [mul_one]; exact d⟩
  have ne : g ≠ 1 := by
    intro h
    have e := step
    rw [h,one_mul] at e
    apply four_three
    calc
      (4 : F) = a - (a-4) := by ring
      _ = a - (a-3) := by rw [e]
      _ = 3 := by ring
  have diff : (a-4) + (a-3) = 2*(a-1) := by
    calc
      _ = 2*(a-1) - 5 := by ring
      _ = _ := by rw [five,sub_zero]
  have mid : g = -1 ↔ a = 1 := by
    constructor
    · intro e
      have t := step
      rw [e,neg_one_mul] at t
      have z : (2 : F)*(a-1) = 0 := diff.symm.trans (by rw [← t,neg_add_cancel])
      exact sub_eq_zero.mp ((mul_eq_zero.mp z).resolve_left two_ne)
    · intro e
      apply mul_right_cancel₀ (sub_ne_zero.mpr h3)
      rw [step,neg_one_mul]
      have z := diff
      rw [e,sub_self,mul_zero] at z
      rw [e]
      calc
        _ = (1-4 : F) + (1-3) - (1-3) := by ring
        _ = _ := by rw [z,zero_sub]
  refine ⟨g,hg,r,mid.mpr,?_⟩
  intro h
  apply (sq_split hg).resolve_left
  intro e
  have split := same_sq (y := 1) (e.trans (one_pow 2).symm)
  exact h (mid.mp (split.resolve_left ne))

private theorem moved_ratio {a : F} (ha : twist a ≠ a) : Ratio a 2 := by
  have ab : a = 3 ∨ a = 4 := by
    by_cases h : a = 3
    · exact .inl h
    · exact .inr (Classical.byContradiction (fun k => ha (twist_fixed h k)))
  have twice : twist (twist a) = a := by
    rcases ab with h | h
    · rw [h,twist_three,twist_four]
    · rw [h,twist_four,twist_three]
  let s := 2*a - twist a
  have sa : s ≠ a := by
    intro e
    apply ha
    calc
      _ = 2*a-s := by unfold s; ring
      _ = a := by rw [e]; ring
  have sb : s ≠ twist a := by
    intro e
    apply ha
    apply mul_left_cancel₀ two_ne
    calc
      _ = s + twist a := by rw [e]; ring
      _ = 2*a := by unfold s; ring
  have fs : twist s = s := by
    rcases ab with h | h
    · exact twist_fixed (fun e => sa (e.trans h.symm))
        (fun e => sb (e.trans (by rw [h,twist_three])))
    · exact twist_fixed (fun e => sb (e.trans (by rw [h,twist_four])))
        (fun e => sa (e.trans h.symm))
  refine ⟨2,two_ne,⟨s,sa,?_⟩,⟨twist a,ha,?_⟩⟩
  · rw [fs]
    unfold s
    ring
  · rw [twice, ← pow_two, two_sq]
    ring

theorem generator (a : F) :
    ∃ g : F, g ≠ 0 ∧ Ratio a g ∧ (a = 1 → g = -1) ∧ (a ≠ 1 → g^2 = -1) := by
  by_cases h : twist a = a
  · exact fixed_ratio h
  · exact ⟨2,two_ne,moved_ratio h,
      fun e => False.elim (h (by rw [e,twist_one])),fun _ => two_sq⟩

end
end Butson.ShiftChart.Swap.Graph.All
