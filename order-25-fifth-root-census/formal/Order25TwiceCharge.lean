module

public import Order25TwiceHalf
import Order25TwiceExtra
import Order25ActorIdentity

/-! Sum the phase counts separately for slope −1 and the two slopes of order four. -/

public section

noncomputable section
namespace Order25.RowIncidence.Geometry.Twice
attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact
open scoped Classical

/-- For slope −1 use 125, otherwise 25. The correction multiplies the count by five. -/
@[expose]
def charge (q : F) (L : Labels) : ℕ :=
  (if q= -1 then 125 else 25) * (if Correct q L then 5 else 1)

theorem half_sum : (∑ x : Pattern 4, charge 4 x.val) = 1000 := by
  have h (L : Pattern 4) : charge 4 L.val = 125 := by
    rw [charge,ite_eq_left (by decide : (4:F)= -1),ite_eq_right (no_correction L),mul_one]
  simp only [h,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,eight]; decide

theorem quarter_sum (m : Quarter.Mult) :
    (∑ x : Pattern m.val, charge m.val x.val) = 500 := by
  have h := (by decide : ∀ q : F, q=2 ∨ q=3 → q ≠ -1) m.val m.property
  have a (x : Gain m) : charge m.val x.val.val = 125 := by
    rw [charge,ite_eq_right h,ite_eq_left x.property]
  have b (x : Usual m) : charge m.val x.val.val = 25 := by
    rw [charge,ite_eq_right h,ite_eq_right x.property,mul_one]
  rw [CountAct.split_sum (fun L : Pattern m.val => Correct m.val L.val)]
  change (∑ x : Gain m, charge m.val x.val.val) + (∑ x : Usual m, charge m.val x.val.val) = 500
  simp only [a,b,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,two,ten]; decide

theorem sum (q : F) (hq : q ≠ 0) (hne : q ≠ 1) :
    (∑ x : Pattern q, charge q x.val) = if q=4 then 1000 else 500 := by
  have allq : ∀ x : F, x ≠ 0 → x ≠ 1 → x=4 ∨ x=2 ∨ x=3 := by decide
  rcases allq q hq hne with h|h|h <;> subst q
  · rw [ite_eq_left rfl]
    exact half_sum
  · rw [ite_eq_right (by decide : (2:F) ≠ 4)]
    exact quarter_sum Quarter.twice
  · rw [ite_eq_right (by decide : (3:F) ≠ 4)]
    exact quarter_sum Quarter.thrice

end Order25.RowIncidence.Geometry.Twice
