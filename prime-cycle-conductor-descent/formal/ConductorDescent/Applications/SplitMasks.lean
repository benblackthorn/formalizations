module

public import ConductorDescent.Applications.LiftTests
public import ConductorDescent.Applications.CrossCorrelation
import Mathlib.Tactic.Abel

/-!
# The carry equation on four digits

Subtract the transitions of difference four from all borrows in a lag.
The result counts crossings from digits zero or one to digits two or
three with the transition from one to two removed.
-/

public section

namespace ConductorDescent

variable {G : Type*}

/-- The combined indicator of digits zero and one. -/
@[expose]
def lowerMask (u : G → ZMod 5) : G → ZMod 5 := mask u 0 + mask u 1

private def lo (a : ZMod 5) : ZMod 5 :=
  (if a = 0 then 1 else 0) + (if a = 1 then 1 else 0)

private theorem transition_identity (a b : ZMod 5) (ha : a ≠ 4) (hb : b ≠ 4) :
    borrow a b - bin 4 a b = lo a -
      ((if a = 1 then 1 else 0) * (if b = 2 then 1 else 0) + lo a * lo b) := by
  revert a b
  decide

variable [Fintype G] [Group G]

private theorem carry_sum (u : G → ZMod 5) (hu : ∀ x, u x ≠ 4) (t : G) :
    transitions u t borrow - transitions u t (bin 4) = (∑ x, lowerMask u x) -
      (cross (mask u 1) (mask u 2) t + cross (lowerMask u) (lowerMask u) t) := by
  unfold transitions cross
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => transition_identity _ _ (hu x) (hu _)

/-- The first two masks and the mask at two satisfy a relation at each lag. -/
theorem LiftTests.mask_equation {u v : G → ZMod 5} (h : LiftTests u v)
    (hu : ∀ x, u x ≠ 4) (hv : ∀ x, v x ≠ 4) (t : G) :
    cross (mask u 1) (mask u 2) t + cross (mask v 1) (mask v 2) t +
      (cross (lowerMask u) (lowerMask u) t + cross (lowerMask v) (lowerMask v) t) =
      (∑ x, lowerMask u x) + ∑ x, lowerMask v x := by
  have hb : transitions u t borrow + transitions v t borrow = 0 := h.2 t
  have hc := congrArg₂ (· - ·) hb (h.1.bin_zero (d := 4) (by decide) t)
  rw [sub_zero, add_sub_add_comm, carry_sum u hu, carry_sum v hv,
    sub_add_sub_comm, sub_eq_zero, add_add_add_comm (a := cross _ _ _)] at hc
  exact hc.symm

/-- The autocorrelation of a complemented word only changes by a constant. -/
theorem cross_complement (u : G → ZMod 5) (t : G) :
    cross (1 - u) (1 - u) t = (Fintype.card G : ZMod 5) -
      ((∑ x, u x) + ∑ x, u x) + cross u u t := by
  have ht := Equiv.sum_comp (Equiv.mulRight t) u
  simp only [Equiv.coe_mulRight] at ht
  simp only [cross, Pi.sub_apply, Pi.one_apply, sub_mul, mul_sub, mul_one, one_mul,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ht]
  abel

end ConductorDescent
