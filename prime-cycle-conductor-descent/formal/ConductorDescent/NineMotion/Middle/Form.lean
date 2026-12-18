module

public import ConductorDescent.Applications.DifferenceCounts
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# A positive test on two disjoint levels

The two integer coordinates correspond to 1 and a primitive sixth root.
Only the identity for the norm form enters the proof. The test works for
any integer weights, including rational approximations after scaling.
-/

public section

namespace ConductorDescent.NineMotion.Middle

open Finset

/-- Time coordinate modulo 29. -/
abbrev Site := ZMod 29
/-- Set of time coordinates occupied by one level. -/
abbrev Mask := Finset Site
/-- An integer weight at each of the 29 time coordinates. -/
abbrev Weights := Site → ℤ

/-- Two overlaps and one directed comparison. -/
@[expose] def score (S T : Mask) (d : Site) : ℤ :=
  (differenceCount S S d : ℤ) + differenceCount T T d + differenceCount S T d

/-- The bilinear form whose diagonal is the sixth-root norm. -/
@[expose] def form (a b c d : ℤ) : ℤ := a*c + 2*a*d - b*c + b*d

private theorem positive (a b c d : ℤ) :
    0 ≤ form a b a b + form c d c d + form a b c d := by
  have h : 4 * (form a b a b + form c d c d + form a b c d) =
      (2*(c-b) + (d+a+b))^2 + 3*(d+a+b)^2 := by
    unfold form
    ring
  linarith [sq_nonneg (2*(c-b) + (d+a+b)), sq_nonneg (d+a+b)]

/-- A directed integer test at each lag. -/
@[expose] def test (a b : Weights) (d : Site) : ℤ :=
  ∑ i, form (a (i+d)) (b (i+d)) (a i) (b i)

theorem differences {R : Type} [Semiring R] (S T : Mask) (f : Site → R) :
    (∑ d, (differenceCount S T d : R) * f d) =
      ∑ x ∈ S, ∑ y ∈ T, f (x-y) := by
  let g (p : Site × Site) := p.1 - p.2
  have h : (∑ p ∈ S ×ˢ T, f (g p)) = ∑ d, (differenceCount S T d : R) * f d := by
    rw [← sum_fiberwise _ g]
    refine sum_congr rfl fun d _ => ?_
    rw [differenceCount, ← nsmul_eq_mul, ← sum_const]
    refine sum_congr rfl fun p hp => ?_
    exact congrArg f (mem_filter.mp hp).2
  rw [← h, sum_product]

private def part (S : Mask) (a : Weights) (i : Site) : ℤ := ∑ x ∈ S, a (i+x)

private theorem shift (a b : Weights) (x y : Site) :
    test a b (x-y) = ∑ i, form (a (i+x)) (b (i+x)) (a (i+y)) (b (i+y)) := by
  symm
  apply Fintype.sum_equiv (Equiv.addRight y)
  intro i
  simp [show i+y+(x-y)=i+x by ring]

private theorem bilinear (S T : Mask) (a b : Weights) :
    (∑ d, (differenceCount S T d : ℤ) * test a b d) =
      ∑ i, form (part S a i) (part S b i) (part T a i) (part T b i) := by
  rw [differences]
  simp_rw [shift]
  conv_lhs =>
    enter [2, x]
    rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  simp only [form, part, ← sum_add_distrib, ← sum_sub_distrib, mul_sum, sum_mul]
  exact sum_comm

theorem test_nonneg (S T : Mask) (a b : Weights) :
    0 ≤ ∑ d, score S T d * test a b d := by
  simp_rw [score, add_mul, sum_add_distrib, bilinear, ← sum_add_distrib]
  exact sum_nonneg fun _ _ => positive _ _ _ _

private theorem square (a b c d : ℤ) :
    3 * form a b a b ≤
      2 * ((form a b a b + form c d c d + form a b c d) +
        (form c d c d + form a b a b + form c d a b)) := by
  have h := positive (a + 2*c) (b + 2*d) 0 0
  unfold form at *
  linarith

theorem test_single (S T : Mask) (a b : Weights) :
    3 * (∑ d, (differenceCount S S d : ℤ) * test a b d) ≤
    2 * ((∑ d, score S T d * test a b d) + ∑ d, score T S d * test a b d) := by
  simp_rw [score, add_mul, sum_add_distrib, bilinear, ← sum_add_distrib, mul_sum]
  exact sum_le_sum fun _ _ => square _ _ _ _

theorem test_zero {a b : Weights} (ha : ∑ i, a i = 0) (hb : ∑ i, b i = 0) :
    ∑ d, test a b d = 0 := by
  unfold test
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  have h (w : Weights) : (∑ d, w (i+d)) = ∑ d, w d :=
    Fintype.sum_equiv (Equiv.addLeft i) _ _ (by intros; rfl)
  simp only [form, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, h, ha, hb,
    mul_zero, zero_mul, zero_add, sub_zero]

end ConductorDescent.NineMotion.Middle
