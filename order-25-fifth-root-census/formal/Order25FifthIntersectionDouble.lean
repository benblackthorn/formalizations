module

public import Order25FifthIntersectionRestrict
import Mathlib.Data.Fintype.Sum
import Mathlib.SetTheory.Cardinal.Finite

public section

/- Pair two copies of the chosen image with the entire two-arm carrier
   and its fixed-point subtype. No division or free-action assumption. -/
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.Intersection

open scoped Classical


theorem reverse_kept (x : Centre) (n : ¬ score x ≤ score (reflect x)) :
    score (reflect x) ≤ score (reflect (reflect x)) := by
  rw [reflect_twice]
  exact le_of_lt (lt_of_not_ge n)

theorem fixed_kept (x : Fixed) : score x.val ≤ score (reflect x.val) :=
  (congrArg score x.property).symm.le

/-- Count one copy of each retained class and send the second to its transpose or a fixed point. -/
def send : Kept ⊕ Kept → Centre ⊕ Fixed
  | Sum.inl x => Sum.inl x.val
  | Sum.inr x =>
      if h : reflect x.val = x.val then Sum.inr ⟨x.val,h⟩
      else Sum.inl (reflect x.val)

/-- Recover the retained orientation and the copy from a class or an additional fixed point. -/
def takeBack : Centre ⊕ Fixed → Kept ⊕ Kept
  | Sum.inl x =>
      if h : score x ≤ score (reflect x) then Sum.inl ⟨x,h⟩
      else Sum.inr ⟨reflect x,reverse_kept x h⟩
  | Sum.inr x => Sum.inr ⟨x.val,fixed_kept x⟩

theorem undo_send (p : Kept ⊕ Kept) : takeBack (send p) = p := by
  rcases p with x|x
  · rw [send,takeBack,dite_eq_left x.property]
  rw [send]
  by_cases h : reflect x.val = x.val
  · rw [dite_eq_left h,takeBack]
  · have n : ¬ score (reflect x.val) ≤ score (reflect (reflect x.val)) := by
      intro a
      rw [reflect_twice] at a
      exact h (score_injective (le_antisymm a x.property))
    rw [dite_eq_right h,takeBack,dite_eq_right n]
    exact congrArg Sum.inr (Subtype.ext (reflect_twice x.val))

theorem undo_back (p : Centre ⊕ Fixed) : send (takeBack p) = p := by
  rcases p with x|x
  · rw [takeBack]
    by_cases h : score x ≤ score (reflect x)
    · rw [dite_eq_left h,send]
    · have n : reflect (reflect x) ≠ reflect x := by
        intro a
        rw [reflect_twice] at a
        exact h (congrArg score a).le
      rw [dite_eq_right h,send,dite_eq_right n]
      exact congrArg Sum.inl (reflect_twice x)
  · rw [takeBack,send,dite_eq_left x.property]

/-- Twice the extended count equals the ordinary count plus the number of fixed classes. -/
def doubling : Kept ⊕ Kept ≃ Centre ⊕ Fixed where
  toFun := send
  invFun := takeBack
  left_inv := undo_send
  right_inv := undo_back

theorem count_twice : Nat.card Kept + Nat.card Kept = Nat.card Centre + Nat.card Fixed := by
  have e := Fintype.card_congr doubling
  rw [Fintype.card_sum,Fintype.card_sum] at e
  simpa only [Nat.card_eq_fintype_card] using e

end LegendrePairs.Order25.FifthCensus.Intersection
end
