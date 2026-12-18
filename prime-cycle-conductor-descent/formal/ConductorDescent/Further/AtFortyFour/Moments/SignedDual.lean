module

public import ConductorDescent.Further.AtFortyFour.Moments.SignedCoeff
import Mathlib.Algebra.Field.ZMod

/-!
# Inverting exponents and the first nonzero coefficient

At the first nonzero coefficient, inversion multiplies the term
of degree r by (−1)ʳ. Two such leading terms cannot cancel
in a sum of squares over the ternary field.
-/

public section

namespace ConductorDescent.FortyFour

namespace Signed

open Finset

variable {G : Type*} [Fintype G] [CommGroup G] {n r : ℕ}

private theorem inv_table (j r : ℕ) (hj : j < 9) (hr : r < 9) :
    pascal r (9-j) = (-1)^r * ∑ i ∈ range (r+1),
      pascal (r-i) (r-1) * pascal i j := by
  have h : ∀ x y : Fin 9, pascal y.val (9-x.val) =
      (-1)^y.val * ∑ i ∈ range (y.val+1), pascal (y.val-i) (y.val-1) * pascal i x.val :=
    by decide +kernel
  exact h ⟨j,hj⟩ ⟨r,hr⟩

private theorem neg_pascal (a : Fin (3^(n+2))) (hr : r < 9) :
    pascal r (3^(n+2)-a.val) = (-1)^r * ∑ i ∈ range (r+1),
      pascal (r-i) (r-1) * pascal i a.val := by
  have dv : 9 ∣ 3^(n+2) := pow_dvd_pow 3 (show 2 ≤ n+2 by omega)
  have eq : (3^(n+2)-a.val)%9 = (9-a.val%9)%9 := by
    have : 3^(n+2)%9 = 0 := Nat.mod_eq_zero_of_dvd dv
    have := a.isLt
    omega
  have mod (t) : pascal r t = pascal r (t%9) := mod_pascal (n := 2) _ hr
  rw [mod (3^(n+2)-a.val), eq, ← mod, inv_table _ _ (Nat.mod_lt _ (by decide)) hr]
  apply congrArg (_ * ·)
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  exact congrArg (_ * ·) (mod_pascal (n := 2) a.val (show i < 9 by omega)).symm

private theorem leading (s : Weight G) (v : G → Fin (3^(n+2))) (hr : r < 9)
    (h : ∀ i < r, coeff s (left v) i = 0) :
    coeff s (right v) r = (-1)^r * coeff s (left v) r := by
  have eq : coeff s (right v) r = (-1)^r * ∑ i ∈ range (r+1),
      pascal (r-i) (r-1) * coeff s (left v) i := by
    simp only [coeff_eq, right, left, neg_pascal _ hr, mul_sum]
    rw [sum_comm (s := range (r+1))]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro i _
    ring
  rw [eq, sum_range_succ]
  have van : ∑ i ∈ range r, pascal (r-i) (r-1) * coeff s (left v) i = 0 :=
    sum_eq_zero fun i hi => mul_eq_zero_of_right _ (h _ (mem_range.mp hi))
  rw [van, zero_add, Nat.sub_self]
  simp [pascal]

private theorem below (s : Weight G) (v : G → Fin (3^(n+2))) (hr : r < 9)
    (h : ∀ i < r, coeff s (left v) i = 0) :
    ∀ i < r, coeff s (right v) i = 0 := by
  intro i hi
  rw [leading s v (hi.trans hr) (fun j hj => h _ (hj.trans hi)), h _ hi, mul_zero]

theorem vanishing (s : Weight G) (H : Higher 3 n G) :
    ∀ r < limit n, coeff s (left H.low) r = 0 ∧ coeff s (left H.high) r = 0 := by
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro hr
    have small : r < 9 := by unfold limit at hr; split at hr <;> omega
    have a (i) (hi : i < r) := (ih _ hi (hi.trans hr)).1
    have b (i) (hi : i < r) := (ih _ hi (hi.trans hr)).2
    have h := weighted_zero s H hr
    rw [pivot s H.low hr a (below s _ small a),
      pivot s H.high hr b (below s _ small b),
      ← mul_add, three_mul, map_add, map_mul, map_mul] at h
    change coeff s (left H.low) r * coeff s (right H.low) r +
      coeff s (left H.high) r * coeff s (right H.high) r = 0 at h
    rw [leading s _ small a, leading s _ small b, mul_left_comm, mul_left_comm
      (coeff s (left H.high) r), ← mul_add] at h
    have rule : ∀ x y : ZMod 3, x*x + y*y = 0 → x = 0 ∧ y = 0 := by decide
    have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    exact rule _ _ ((mul_eq_zero.mp h).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))

end Signed

end ConductorDescent.FortyFour
