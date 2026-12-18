module

public import ConductorDescent.Interval.NineteenProducts

/-!
# At most two doubled shifts are cross products

A collision at the double of one generator forces its cube
to be the other generator up to inversion. Collisions on
both sides would give order dividing eight or ten.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Finset
open scoped Classical

universe u

variable {G : Type u} [Fintype G] [CommGroup G] {Y : G → ℤ} {a b c s t : G}

namespace Four

variable (P : Four Y a b)
include P

theorem off : crossed a b 1 = 0 := by
  have x : a*b ≠ 1 := fun eq => P.opposite (mul_eq_one_iff_eq_inv.mp eq)
  have y : a*b⁻¹ ≠ 1 := fun eq => P.different (mul_inv_eq_one.mp eq)
  have avoid {s : G} (ne : s ≠ 1) : both s 1 = 0 := by
    rw [both,pulse,pulse,ite_eq_right ne.symm,ite_eq_right (inv_ne_one.mpr ne).symm,add_zero]
  rw [crossed,avoid x,avoid y,add_zero]

theorem distinct (t : G) : crossed a b t ≤ 1 := by
  have x : a*b ≠ 1 := fun eq => P.opposite (mul_eq_one_iff_eq_inv.mp eq)
  have y : a*b⁻¹ ≠ 1 := fun eq => P.different (mul_inv_eq_one.mp eq)
  have same : a*b ≠ a*b⁻¹ := fun eq => P.signed.distinct P.right (mul_left_cancel eq)
  have inv : a*b ≠ (a*b⁻¹)⁻¹ := by
    rw [mul_inv_rev,inv_inv,mul_comm b a⁻¹]
    exact fun eq => P.signed.distinct P.left (mul_right_cancel eq)
  rw [crossed,both_at (P.signed.distinct x),both_at (P.signed.distinct y)]
  split_ifs with p q
  · exfalso
    rcases p with rfl | rfl <;> rcases q with h | h
    · exact same h
    · exact inv h
    · exact inv (inv_eq_iff_eq_inv.mp h)
    exact same (inv_inj.mp h)
  all_goals decide

omit P [Fintype G] in
private theorem clash (diff : a ≠ b) (inv : a ≠ b⁻¹)
    (hit : crossed a b (a^2) ≠ 0) : a ^ 3 = b ∨ a ^ 3 = b⁻¹ := by
  have direct : a ^ 2 ≠ a*b := fun eq => diff (mul_left_cancel ((sq _).symm.trans eq))
  have reverse : a ^ 2 ≠ a*b⁻¹ := fun eq => inv (mul_left_cancel ((sq _).symm.trans eq))
  by_cases x : a^2 = (a*b)⁻¹
  · right
    rw [pow_succ,x,mul_inv_rev,inv_mul_cancel_right]
  by_cases y : a^2 = (a*b⁻¹)⁻¹
  · left
    rw [pow_succ,y,mul_inv_rev,inv_mul_cancel_right,inv_inv]
  exact (hit (by simp only [crossed,both,pulse,direct,reverse,x,y,ite_false,add_zero])).elim

theorem apart : crossed a b (a^2) = 0 ∨ crossed a b (b^2) = 0 := by
  by_contra! bad
  have first := clash P.different P.opposite bad.1
  have second := clash P.different.symm
    (fun eq => P.opposite (inv_eq_iff_eq_inv.mp eq.symm))
    (by rw [crossed_comm]; exact bad.2)
  have ninth : a ^ 9 = a ∨ a ^ 9 = a⁻¹ := by
    rw [show 9 = 3 * 3 from rfl,pow_mul]
    rcases first with yes | no
    · rw [yes]
      exact second
    rw [no,inv_pow]
    rcases second with eq | eq
    · exact .inr (congrArg Inv.inv eq)
    rw [eq,inv_inv]
    exact .inl rfl
  have order := P.signed.order P.left
  rcases ninth with eq | eq
  · have low : a ^ 8 = 1 := mul_right_cancel ((pow_succ a 8).symm.trans (eq.trans (one_mul _).symm))
    have := orderOf_dvd_of_pow_eq_one low
    rw [order] at this
    exact (by decide : ¬ 19 ∣ 8) this
  have high : a ^ 10 = 1 := by rw [pow_succ,eq,inv_mul_cancel]
  have := orderOf_dvd_of_pow_eq_one high
  rw [order] at this
  exact (by decide : ¬ 19 ∣ 10) this

end Four

end ConductorDescent.Interval.Nineteen
