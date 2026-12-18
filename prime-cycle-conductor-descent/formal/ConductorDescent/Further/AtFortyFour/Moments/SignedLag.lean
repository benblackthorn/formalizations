module

public import ConductorDescent.Further.AtFortyFour.Moments.Corrections

/-!
# Summing the corrected tests with signs

The identity lag contributes ninety copies of the constant, which
vanish modulo nine. The two corrections cancel after weighting and
summing over all lags, since the lag weights sum to zero.
-/

public section

namespace ConductorDescent.FortyFour

namespace Signed

open Finset

variable {G : Type*} [Fintype G] [CommGroup G] {n q r : ℕ}

/-- A pair of site weights has a product depending only on the lag.
These lag weights sum to zero modulo nine. -/
structure Weight (G : Type*) [Fintype G] [CommGroup G] where
  /-- Weight attached to each physical site modulo nine. -/
  site : G → ZMod 9
  /-- Common product of the site weights on ordered pairs at a given lag. -/
  lag : G → ZMod 9
  product : ∀ x t, site x * site (x*t) = lag t
  zero : ∑ t, lag t = 0

/-- Represent the exponent difference from `x` to `y` by adding the complementary exponent at
`y`. -/
@[expose]
def diff (v : G → Fin q) (x y : G) : ℕ := (v x).val + (q-(v y).val)

/-- Sum the test over ordered site pairs, weighting by the product of their two site weights. -/
@[expose]
def weighted (s : Weight G) (v : G → Fin q) (F : ℕ → ZMod 9) : ZMod 9 :=
  ∑ x, ∑ y, s.site x * s.site y * F (diff v x y)

private theorem at_lag (s : Weight G) (v : G → Fin q) (F : ℕ → ZMod 9) :
    weighted s v F = ∑ t, s.lag t * ∑ x, F (diff v x (x*t)) := by
  simp only [weighted, mul_sum]
  rw [sum_comm (f := fun t x => s.lag t * F (diff v x (x*t)))]
  apply sum_congr rfl
  intro x _
  rw [← Equiv.sum_comp (Equiv.mulLeft x)]
  simp only [Equiv.coe_mulLeft, s.product]

private theorem lag_cancel (H : Higher 3 n G) (hr : r < limit n) (t : G) :
    let F := test n r
    (F 0 + ∑ x, F (diff H.low x (x*t))) +
    (F 0 + ∑ x, F (diff H.high x (x*t))) = 0 := by
  by_cases e : t = 1
  · subst t
    have idlag (v : G → Fin (3^(n+2))) (x) : diff v x (x*1) = 3^(n+2) := by
      rw [diff, mul_one, Nat.add_sub_of_le (v x).isLt.le]
    dsimp only
    simp only [idlag, sum_const, card_univ, H.size, test, Nat.mod_self, Nat.zero_mod]
    exact (by decide : ∀ x : ZMod 9, x + 44 • x + (x + 44 • x) = 0) _
  have h := transfer_lag H.primitive H.low H.high (fun _ => rfl) (fun _ => rfl)
    (H.pair.1.2.2 t e) (test n r) (order_test hr H.primitive)
  simp only [diff, ← Nat.add_sub_assoc (H.low _).isLt.le, ← Nat.add_sub_assoc (H.high _).isLt.le]
  exact h

theorem weighted_zero (s : Weight G) (H : Higher 3 n G) (hr : r < limit n) :
    weighted s H.low (test n r) + weighted s H.high (test n r) = 0 := by
  have h : ∑ t, s.lag t * test n r 0 = 0 := by rw [← sum_mul, s.zero, zero_mul]
  have eq := sum_eq_zero (s := (univ : Finset G))
    (fun t _ => mul_eq_zero_of_right (s.lag t) (lag_cancel H hr t))
  rw [at_lag, at_lag]
  simpa only [mul_add, sum_add_distrib, h, zero_add] using eq

end Signed

end ConductorDescent.FortyFour
