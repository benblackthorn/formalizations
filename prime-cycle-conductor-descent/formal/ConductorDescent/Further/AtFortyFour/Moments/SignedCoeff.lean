module

public import ConductorDescent.Further.AtFortyFour.Moments.SignedLag
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Convolution of signed binomial sums
-/

public section

namespace ConductorDescent.FortyFour

namespace Signed

open Finset

variable {G : Type*} [Fintype G] [CommGroup G] {n q r : ℕ}

/-- The exponent at the starting site of an ordered pair. -/
@[expose]
def left (v : G → Fin q) (x : G) : ℕ := (v x).val

/-- The alphabet order minus the exponent, representing the conjugate letter. -/
@[expose]
def right (v : G → Fin q) (x : G) : ℕ := q - (v x).val

/-- Sum the binomial coefficients of degree `i` against the site weights modulo nine. -/
@[expose]
def moment (s : Weight G) (e : G → ℕ) (i : ℕ) : ZMod 9 :=
  ∑ x, s.site x * choose i (e x)

private theorem expand (s : Weight G) (v : G → Fin q) (k : ℕ) :
    weighted s v (choose k) = ∑ ij ∈ antidiagonal k,
      moment s (left v) ij.1 * moment s (right v) ij.2 := by
  simp only [weighted, moment, left, right, choose, diff, Nat.add_choose_eq, Nat.cast_sum,
    Nat.cast_mul, sum_mul, mul_sum]
  conv_lhs => rw [sum_comm]
  rw [sum_comm (s := antidiagonal k)]
  apply sum_congr rfl
  intro x _
  rw [sum_comm (s := antidiagonal k)]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro ij _
  ring

private theorem combine (s : Weight G) (v : G → Fin (3^(n+2))) (hr : r < limit n) :
    weighted s v (test n r) = 3 * weighted s v (choose (2*r)) +
    ∑ i ∈ range r, correction n r i * weighted s v (choose i) := by
  have formula' (x y) : test n r (diff v x y) = formula n r (diff v x y) := by
    apply test_formula hr
    unfold diff
    have lt := (v x).isLt
    omega
  have step (x y : G) : s.site x * s.site y * test n r (diff v x y) =
      3 * (s.site x * s.site y * choose (2*r) (diff v x y)) +
      ∑ i ∈ range r, correction n r i * (s.site x * s.site y * choose i (diff v x y)) := by
    rw [formula', formula, mul_add, mul_left_comm, mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => mul_left_comm _ _ _
  simp only [weighted, step, sum_add_distrib, ← mul_sum]
  simp only [mul_sum]
  rw [sum_comm (s := range r)]
  apply congrArg (_ + ·)
  apply sum_congr rfl
  intro x _
  rw [sum_comm (t := range r)]

/-- The signed binomial moment reduced to the ternary field. -/
@[expose]
def coeff (s : Weight G) (e : G → ℕ) (i : ℕ) : ZMod 3 := reduce (moment s e i)

theorem coeff_eq (s : Weight G) (e : G → ℕ) (i : ℕ) :
    coeff s e i = ∑ x, reduce (s.site x) * pascal i (e x) := by
  simp only [coeff, moment, map_sum, map_mul, choose, map_natCast, pascal]

theorem pivot (s : Weight G) (v : G → Fin (3^(n+2))) (hr : r < limit n)
    (a : ∀ i < r, coeff s (left v) i = 0)
    (b : ∀ i < r, coeff s (right v) i = 0) :
    weighted s v (test n r) = 3 * (moment s (left v) r * moment s (right v) r) := by
  rw [combine s v hr]
  have lower (i : ℕ) (hi : i ∈ range r) :
      correction n r i * weighted s v (choose i) = 0 := by
    rw [expand]
    apply mul_eq_zero_of_right
    apply sum_eq_zero
    rintro ⟨j,k⟩ hk
    have h : j+k = i := mem_antidiagonal.mp hk
    have := mem_range.mp hi
    exact kill_product _ _ (a j (by omega)) (b k (by omega))
  rw [sum_eq_zero lower, add_zero, expand, mul_sum,
    sum_eq_single_of_mem (r,r) (mem_antidiagonal.mpr (by dsimp; omega))]
  rintro ⟨j,k⟩ h ne
  have eq : j+k = 2*r := mem_antidiagonal.mp h
  rw [three_mul, map_mul]
  rcases show j < r ∨ k < r by
    by_contra! no
    exact ne (Prod.ext (by dsimp; omega) (by dsimp; omega)) with hj | hk
  · exact mul_eq_zero_of_left (a j hj) _
  exact mul_eq_zero_of_right _ (b k hk)

end Signed

end ConductorDescent.FortyFour
