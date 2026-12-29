/- The two midpoint cosets have representatives 1 and 2. For every
   other anchor a generator of order four reaches the single chosen tip. -/
module

public import BHT11SwapAllMove
public import BHT11SwapAllStable

import BHT11SwapAllGenerator

public section

namespace Butson.ShiftChart.Swap.Graph.All
noncomputable section
attribute [local instance] fivePrime

/-- Choose a representative slope of the same square class at the exceptional intercept. -/
def chief (a n : F) := if a = 1 ∧ n^2 ≠ 1 then (2 : F) else 1

private theorem near {n a g : F} (hn : n ≠ 0)
    (mid : a = 1 → g = -1) (far : a ≠ 1 → g^2 = -1) :
    n = chief a n ∨ n*g = chief a n ∨
      n*g*g = chief a n ∨ n*g*g*g = chief a n := by
  by_cases h : a = 1
  · have sq : n^2 = (chief a n)^2 := by
      by_cases z : n^2 = 1
      · simp [chief,z]
      · rw [chief, ite_eq_left ⟨h,z⟩, two_sq]
        exact (sq_split hn).resolve_left z
    rcases same_sq sq with e | e
    · exact .inl e
    · refine .inr (.inl ?_)
      calc
        _ = -n := by rw [mid h, mul_neg_one]
        _ = chief a n := (congrArg Neg.neg e).trans (neg_neg _)
  have gg := far h
  rw [show chief a n = 1 by simp [chief,h]]
  rcases sq_split hn with z | z
  · rcases same_sq (y := 1) (z.trans (one_pow 2).symm) with e | e
    · exact .inl e
    · refine .inr (.inr (.inl ?_))
      calc
        _ = n * g^2 := by ring
        _ = 1 := by rw [e,gg]; ring
  · rcases same_sq (z.trans gg.symm) with e | e
    · refine .inr (.inr (.inr ?_))
      calc
        _ = g^2 * g^2 := by rw [e]; ring
        _ = 1 := by rw [gg]; ring
    · refine .inr (.inl ?_)
      calc
        _ = -(g^2) := by rw [e]; ring
        _ = 1 := by rw [gg,neg_neg]

theorem rotate {p n : F} (hp : p ≠ 0) (a : F) (hn : n ≠ 0) :
    Walk 9 (apex p a n) (apex p a (chief a n)) := by
  obtain ⟨g,hg,r,mid,far⟩ := generator a
  have u := move hp hn r
  have v := move hp (mul_ne_zero hn hg) r
  have w := move hp (mul_ne_zero (mul_ne_zero hn hg) hg) r
  rcases near hn mid far with e | e | e | e
  · rw [← e]
    exact .stay _ _
  · rw [← e]
    exact u.trans (.stay 6 _)
  · rw [← e]
    exact (u.trans v).trans (.stay 3 _)
  · rw [← e]
    exact (u.trans v).trans w

/-- Representative in each all-unit component, at block four for nonzero first frequency. -/
@[expose] def rep : Label → State
  | .inl (.inl (s,i)) => ⟨s,i,0,0⟩
  | .inl (.inr (i,q)) => ⟨0,i,0,q.val⟩
  | .inr (p,.inl s) => ⟨s,4,p.val,0⟩
  | .inr (p,.inr none) => apex p.val 1 2
  | .inr (p,.inr (some a)) => apex p.val a 1

theorem apex_label (p : NZ) (a : F) {n : F} (hn : n ≠ 0) :
    label (apex p.val a n) = .inr (p,.inr (tone a n)) := by
  have e : p.val*n / p.val = n := (div_eq_iff p.property).mpr (mul_comm _ _)
  simp only [apex,label,dite_eq_right p.property,ite_eq_right (mul_ne_zero p.property hn),
    e,sub_self,mul_zero,add_zero]

theorem apex_walk (p : NZ) (a : F) {n : F} (hn : n ≠ 0) :
    Walk 9 (apex p.val a n) (rep (label (apex p.val a n))) := by
  have e : rep (label (apex p.val a n)) = apex p.val a (chief a n) := by
    rw [apex_label p a hn]
    by_cases c : a = 1 ∧ n^2 ≠ 1
    · rw [tone,ite_eq_left c,chief,ite_eq_left c,c.1]; rfl
    · rw [tone,ite_eq_right c,chief,ite_eq_right c]; rfl
  rw [e]
  exact rotate p.property a hn

theorem onto (l : Label) : label (rep l) = l := by
  rcases l with l | ⟨p,l⟩
  · rcases l with ⟨s,i⟩ | ⟨i,q⟩
    · simp [rep,label]
    · simp [rep, label, q.property]
  · rcases l with s | w
    · simp only [rep,label,dite_eq_right p.property,ite_true]
    · cases w with
      | none =>
        have ne : (2 : F)^2 ≠ 1 := by
          intro h
          have e : (-1 : F) + 1 = 0 := neg_add_cancel _
          rw [two_sq] at h
          rw [h] at e
          exact two_ne ((by ring : (2 : F) = 1 + 1).trans e)
        rw [rep,apex_label p 1 two_ne,tone,ite_eq_left ⟨rfl,ne⟩]
      | some a =>
        rw [rep,apex_label p a one_ne_zero]
        simp [tone]

end
end Butson.ShiftChart.Swap.Graph.All
