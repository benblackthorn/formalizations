module

public import Order25TwiceHalf

/-! Describe the closed layouts for a multiplier of order four. -/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry.Twice
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact
open Reversal (choice bit bit_choice determine)
open scoped Classical

variable (m : Quarter.Mult)

theorem orbit : m.val*m.val = 4 ∧ m.val*4 = -m.val ∧ m.val*(-m.val) = 1 :=
  (by decide : ∀ q : F, q=2 ∨ q=3 → q*q=4 ∧ q*4= -q ∧ q*(-q)=1) _ m.property

theorem cases_key (k : F) :
    k = 0 ∨ k = 1 ∨ k = m.val ∨ k = 4 ∨ k = -m.val :=
  (by decide : ∀ q k : F, q=2 ∨ q=3 → k=0 ∨ k=1 ∨ k=q ∨ k=4 ∨ k= -q)
    m.val k m.property

/-- The nonzero-key orbit is read in order 1,q,4,-q.
The line on the next key is pulled back by paint, so the powers are 0,3,2,1. -/
def fan (x : Bool × Line) (k : F) : Line :=
  if k=0 then choice x.1 else
  if k=1 then x.2 else
  if k=m.val then paint (paint (paint x.2)) else
  if k=4 then paint (paint x.2) else paint x.2

variable (x : Bool × Line)

theorem at_zero : fan m x 0 = choice x.1 := by rw [fan,ite_eq_left rfl]

theorem at_one : fan m x 1 = x.2 := by
  rw [fan,ite_eq_right (by decide : (1:F) ≠ 0),ite_eq_left rfl]

theorem at_m : fan m x m.val = paint (paint (paint x.2)) := by
  obtain ⟨a,b⟩ := (by decide : ∀ q : F, q=2 ∨ q=3 → q ≠ 0 ∧ q ≠ 1) m.val m.property
  rw [fan,ite_eq_right a,ite_eq_right b,ite_eq_left rfl]

theorem at_four : fan m x 4 = paint (paint x.2) := by
  have a := (by decide : ∀ q : F, q=2 ∨ q=3 → 4 ≠ q) m.val m.property
  rw [fan,ite_eq_right (by decide : (4:F) ≠ 0),ite_eq_right (by decide : (4:F) ≠ 1),ite_eq_right a,
    ite_eq_left rfl]

theorem at_last : fan m x (-m.val) = paint x.2 := by
  obtain ⟨a,b,c,d⟩ := (by decide :
    ∀ q : F, q=2 ∨ q=3 → -q ≠ 0 ∧ -q ≠ 1 ∧ -q ≠ q ∧ -q ≠ 4) m.val m.property
  rw [fan,ite_eq_right a,ite_eq_right b,ite_eq_right c,ite_eq_right d]

theorem closes (k : F) : paint (fan m x (m.val*k)) = fan m x k := by
  obtain ⟨a,b,c⟩ := orbit m
  rcases cases_key m k with h|h|h|h|h <;> subst k
  · rw [mul_zero,at_zero,paint_choice]
  · rw [mul_one,at_m,at_one,fourth]
  · rw [a,at_four,at_m]
  · rw [b,at_last,at_four]
  · rw [c,at_one,at_last]

/-- For a multiplier of order four, choose an odd direction at zero and any direction at one. -/
@[expose]
def layout : (Bool × Line) ≃ Pattern m.val where
  toFun y := ⟨fan m y,closes m y⟩
  invFun L := (bit (L.val 0),L.val 1)
  left_inv y := by
    change (bit (fan m y 0),fan m y 1) = y
    rw [at_zero,at_one,bit_choice]
  right_inv L := by
    apply Subtype.ext
    funext k
    change fan m (bit (L.val 0),L.val 1) k = L.val k
    obtain ⟨a,b,c⟩ := orbit m
    have end1 := L.property (-m.val)
    have end2 := L.property 4
    have end3 := L.property m.val
    rw [c] at end1
    rw [b] at end2
    rw [a] at end3
    rcases cases_key m k with h|h|h|h|h <;> subst k
    · rw [at_zero]
      exact determine _ (zero_ray L)
    · rw [at_one]
    · rw [at_m]
      change paint (paint (paint (L.val 1))) = L.val m.val
      rw [end1,end2,end3]
    · rw [at_four]
      change paint (paint (L.val 1)) = L.val 4
      rw [end1,end2]
    · rw [at_last]
      exact end1

theorem twelve : Fintype.card (Pattern m.val) = 12 := by
  have h := (Fintype.card_congr (layout m)).symm
  rw [Fintype.card_prod,sizes.2.2,show Fintype.card Bool=2 by decide] at h
  exact h

end Order25.RowIncidence.Geometry.Twice
