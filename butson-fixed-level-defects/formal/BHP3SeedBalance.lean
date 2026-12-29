module

public import BHP3GaussMotions

public import BHPrimeFiveFact
public import BHP3GaussScalar

public import BHP3GaussCentered
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators

public section

/-! Orthogonality on the actual Bool × ZMod 5 row and column labels.
Each pair of opposite-bit labels reduces to two quadratic sums at the
same signed phase. The column argument has its own vertex and shifts. -/

noncomputable section
open BHP3Rect BHP3Rect.Gauss
namespace Butson.SheetMeasure

open BHP3Rect.Transport renaming cell → seedDigit

namespace SeedBalance

attribute [local instance] Butson.ShiftChart.Swap.Graph.All.fivePrime

private theorem units : (2 : F) ≠ 0 ∧ (3 : F) ≠ 0 := by
  have e : (2 : F) * 3 = 1 := by
    calc
      (2 : F) * 3 = 5 + 1 := by ring
      _ = 1 := by
        rw [five_zero, zero_add]
  constructor
  · intro h
    rw [h, zero_mul] at e
    exact zero_ne_one e
  · intro h
    rw [h, mul_zero] at e
    exact zero_ne_one e

/-- Reindex a finite-field sum by multiplication by a nonzero scalar. -/
private def stretch (a : F) (ha : a ≠ 0) : F ≃ F where
  toFun x := a * x
  invFun y := a⁻¹ * y
  left_inv x := inv_mul_cancel_left₀ ha x
  right_inv y := mul_inv_cancel_left₀ ha y

/-- Translate the summation index by a fixed field element. -/
private def shift (a : F) : F ≃ F where
  toFun x := x + a
  invFun y := y - a
  left_inv x := by ring
  right_inv y := by ring

private theorem complementary (χ : Phase ℂ) (hn : χ.val 1 ≠ 1) :
    G χ (-1) + G χ 2 = 0 ∧ G χ 2 + G χ 1 = 0 := by
  have reindex : G χ (-1) = G χ 1 := by
    unfold G
    refine Fintype.sum_equiv (stretch 2 units.1) _ _ ?_
    intro x
    change χ.val ((-1) * x ^ 2) = χ.val (1 * (2 * x) ^ 2)
    apply congrArg χ.val
    linear_combination -(x ^ 2) * five_zero
  have sq := square_product χ hn (u := 1) (v := 1) (one_mul _)
  have tw := twist_product χ hn (u := 1) (v := 1) (one_mul _)
  rw [one_mul] at tw
  have nz : G χ 1 ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at sq
    norm_num at sq
  have c : G χ 1 + G χ 2 = 0 := by
    apply mul_left_cancel₀ nz
    rw [mul_add, sq, tw, mul_zero, add_neg_cancel]
  exact ⟨by rw [reindex, c], by rw [add_comm, c]⟩

private theorem linear (χ : Phase ℂ) (hn : χ.val 1 ≠ 1) (a c : F) (ha : a ≠ 0) :
    (∑ x : F, χ.val (a * x + c)) = 0 := by
  have changeVar : (∑ x : F, χ.val (a * x)) = ∑ x : F, χ.val x :=
    Equiv.sum_comp (stretch a ha) χ.val
  simp only [χ.add, ← Finset.sum_mul, changeVar, phase_zero χ hn, zero_mul]

private theorem shiftG (χ : Phase ℂ) (u c d : F) :
    (∑ x : F, χ.val (u * (x + c) ^ 2 + d)) = G χ u * χ.val d := by
  have changeVar : (∑ x : F, χ.val (u * (x + c) ^ 2)) = G χ u :=
    Equiv.sum_comp (shift c) (fun x : F => χ.val (u * x ^ 2))
  simp only [χ.add, ← Finset.sum_mul, changeVar]

private theorem across (χ : Phase ℂ) (hn : χ.val 1 ≠ 1) (s r : F) :
    (∑ x : F, χ.val (s*x - s^2 - (3*r^2 + x^2 + 3*r*x))) +
    (∑ x : F, χ.val (s*x - (3*x^2 - r*x))) = 0 := by
  let d : F := -2 * (s + r) ^ 2
  have one (x : F) : s*x - s^2 - (3*r^2 + x^2 + 3*r*x) =
      (-1) * (x + (2*s-r)) ^ 2 + d := by
    unfold d
    linear_combination (s ^ 2 + (s - r)*x) * five_zero
  have two (x : F) : s*x - (3*x^2 - r*x) =
      2 * (x + (-s-r)) ^ 2 + d := by
    unfold d
    linear_combination (x * (s+r-x)) * five_zero
  simp only [one, two, shiftG]
  rw [← add_mul, (complementary χ hn).1, zero_mul]

/-- Character obtained by evaluating the original character at the negative argument. -/
private def reflected (χ : Phase ℂ) : Phase ℂ where
  val x := χ.val (-x)
  zero := by rw [neg_zero, χ.zero]
  add x y := by rw [show -(x + y) = -x + -y by ring, χ.add]

private theorem reflected_ne (χ : Phase ℂ) (hn : χ.val 1 ≠ 1) :
    (reflected χ).val 1 ≠ 1 := by
  intro h
  change χ.val (-1) = 1 at h
  have e : χ.val (-1) * χ.val 1 = 1 := by rw [← χ.add, neg_add_cancel, χ.zero]
  exact hn (by simpa only [h, one_mul] using e)

theorem off (χ : Phase ℂ) (hn : χ.val 1 ≠ 1) (i k : Axis) (ne : i ≠ k) :
    (∑ l : Axis, χ.val (seedDigit i l - seedDigit k l)) = 0 := by
  obtain ⟨p, s⟩ := i
  obtain ⟨q, r⟩ := k
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  cases p <;> cases q
  · have d : s - r ≠ 0 := sub_ne_zero.mpr (fun e => ne (by rw [e]))
    have a (x : F) : s*x - s^2 - (r*x - r^2) = (s-r)*x + (r^2-s^2) := by ring
    have b (x : F) : s*x - r*x = (s-r)*x + 0 := by ring
    simp only [seedDigit, E, a, b]
    rw [linear χ hn _ _ d, linear χ hn _ _ d, add_zero]
  · exact across χ hn s r
  · simpa only [reflected, seedDigit, E, neg_sub] using
      across (reflected χ) (reflected_ne χ hn) r s
  · have d : s - r ≠ 0 := sub_ne_zero.mpr (fun e => ne (by rw [e]))
    have a (x : F) : 3*s^2 + x^2 + 3*s*x - (3*r^2 + x^2 + 3*r*x) =
        3*(s-r)*x + 3*(s^2-r^2) := by ring
    have b (x : F) : 3*x^2 - s*x - (3*x^2 - r*x) = -(s-r)*x + 0 := by ring
    simp only [seedDigit, E, a, b]
    rw [linear χ hn _ _ (mul_ne_zero units.2 d), linear χ hn _ _ (neg_ne_zero.mpr d), add_zero]

private theorem across_columns (χ : Phase ℂ) (hn : χ.val 1 ≠ 1) (a b : F) :
    (∑ x : F, χ.val (3*a^2 - x*a - (3*x^2 + b^2 + 3*x*b))) +
    (∑ x : F, χ.val (x*a - (x*b - x^2))) = 0 := by
  let d : F := (a - b) ^ 2
  have one (x : F) : x*a - (x*b - x^2) =
      1 * (x + (-2*a+2*b)) ^ 2 + d := by
    unfold d
    linear_combination ((a-b)*x - (a-b)^2) * five_zero
  have two (x : F) : 3*a^2 - x*a - (3*x^2 + b^2 + 3*x*b) =
      2 * (x + (a-2*b)) ^ 2 + d := by
    unfold d
    linear_combination (-x^2 - (a-b)*x + 2*b*(a-b)) * five_zero
  simp only [one, two, shiftG]
  rw [← add_mul, (complementary χ hn).2, zero_mul]

theorem off_columns (χ : Phase ℂ) (hn : χ.val 1 ≠ 1) (j l : Axis) (ne : j ≠ l) :
    (∑ k : Axis, χ.val (seedDigit k j - seedDigit k l)) = 0 := by
  obtain ⟨p, a⟩ := j
  obtain ⟨q, b⟩ := l
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  cases p <;> cases q
  · have d : a - b ≠ 0 := sub_ne_zero.mpr (fun e => ne (by rw [e]))
    have h (x : F) : 3*a^2 - x*a - (3*b^2 - x*b) =
        -(a-b)*x + 3*(a^2-b^2) := by ring
    have k (x : F) : x*a - x*b = (a-b)*x + 0 := by ring
    simp only [seedDigit, E, h, k]
    rw [linear χ hn _ _ (neg_ne_zero.mpr d), linear χ hn _ _ d, add_zero]
  · exact across_columns χ hn a b
  · simpa only [reflected, seedDigit, E, neg_sub] using
      across_columns (reflected χ) (reflected_ne χ hn) b a
  · have d : a - b ≠ 0 := sub_ne_zero.mpr (fun e => ne (by rw [e]))
    have h (x : F) : 3*x^2 + a^2 + 3*x*a - (3*x^2 + b^2 + 3*x*b) =
        3*(a-b)*x + (a^2-b^2) := by ring
    have k (x : F) : x*a - x^2 - (x*b - x^2) = (a-b)*x + 0 := by ring
    simp only [seedDigit, E, h, k]
    rw [linear χ hn _ _ (mul_ne_zero units.2 d), linear χ hn _ _ d, add_zero]

end SeedBalance
end Butson.SheetMeasure
end
