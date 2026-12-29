module

public import BHP9FreshMarked

import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.Module.Defs

public section

namespace BHP9.Fresh.Scan
open BHP9.Packing (station)
open scoped Matrix

/-- Ordered product of twist matrices with each denominator six removed. -/
@[expose] noncomputable def large (xs : List Unit12) : Mat :=
  xs.foldr (fun u X => D u * X) 1

/-- The selected signed branch equals the conjugation prescribed by its word. -/
@[expose] def Ordered (j : Grid.N) : Prop :=
  (sign j : ℂ) • visible (place j) (column j) =
    push (large (Grid.word j)) (active (D (station (Grid.station j))))

theorem push_one (Y : Mat) : push 1 Y = Y := by
  simp [push]

theorem push_product (X Y Z : Mat) : push (X*Y) Z = push X (push Y Z) := by
  simp only [push, Matrix.conjTranspose_mul, mul_assoc]

theorem push_neg (X Y : Mat) : push X (-Y) = -push X Y := by
  simp only [push, mul_neg, neg_mul]

theorem active_adj (X : Mat) : active (Xᴴ) = -active X := by
  unfold active
  rw [← Matrix.conjTranspose_pow, Matrix.conjTranspose_conjTranspose, neg_sub]

theorem positive_center (k : K) (v : Unit12)
    (h : ((power k * 1 : ℕ):ZMod 12) = (v:ZMod 12)) :
    active (view k (gen 1)) = active (D v) := by
  rw [oriented k 1 v h]

theorem negative_center (k : K) (v : Unit12)
    (h : ((power k * 1 : ℕ):ZMod 12) = -(v:ZMod 12)) :
    active (view k (gen 1)) = -active (D v) := by
  rw [reflected k 1 v h, active_adj]

private theorem word0 : Ordered 0 := by
  change ((1:ℤ):ℂ) • (active (view 0 (gen 1))) =
    push (1) (active (D 1))
  rw [positive_center 0 1 (by decide)]
  simp only [Int.cast_one, one_smul, push_one]

private theorem word1 : Ordered 1 := by
  change ((1:ℤ):ℂ) • (active (view 1 (gen 1))) =
    push (1) (active (D Grid.u5))
  rw [positive_center 1 Grid.u5 (by decide)]
  simp only [Int.cast_one, one_smul, push_one]

private theorem word2 : Ordered 2 := by
  change ((1:ℤ):ℂ) • (push (view 0 (gen 5)) (active (view 0 (gen 1)))) =
    push (D Grid.u5 * (1)) (active (D 1))
  rw [positive_center 0 1 (by decide),
    oriented 0 5 Grid.u5 (by decide)]
  simp only [Int.cast_one, one_smul, mul_one]

private theorem word3 : Ordered 3 := by
  change ((-1:ℤ):ℂ) • (push (view 3 (gen 5)) (active (view 3 (gen 1)))) =
    push (D Grid.u7 * (1)) (active (D 1))
  rw [negative_center 3 1 (by decide),
    oriented 3 5 Grid.u7 (by decide)]
  simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul, push_neg, neg_neg, mul_one]

private theorem word4 : Ordered 4 := by
  change ((1:ℤ):ℂ) • (push (view 1 (gen 5)) (active (view 1 (gen 1)))) =
    push (D 1 * (1)) (active (D Grid.u5))
  rw [positive_center 1 Grid.u5 (by decide),
    oriented 1 5 1 (by decide)]
  simp only [Int.cast_one, one_smul, mul_one]

private theorem word5 : Ordered 5 := by
  change ((-1:ℤ):ℂ) • (push (view 2 (gen 5)) (active (view 2 (gen 1)))) =
    push (D Grid.u11 * (1)) (active (D Grid.u5))
  rw [negative_center 2 Grid.u5 (by decide),
    oriented 2 5 Grid.u11 (by decide)]
  simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul, push_neg, neg_neg, mul_one]

private theorem word6 : Ordered 6 := by
  change ((1:ℤ):ℂ) • (push (view 0 (gen 1)) (push (view 0 (gen 5)) (active (view 0 (gen 1))))) =
    push (D 1 * (D Grid.u5 * (1))) (active (D 1))
  rw [positive_center 0 1 (by decide),
    oriented 0 1 1 (by decide), oriented 0 5 Grid.u5 (by decide)]
  simp only [Int.cast_one, one_smul, mul_one, push_product]

private theorem word7 : Ordered 7 := by
  change ((1:ℤ):ℂ) • (push (view 0 (gen 5)) (push (view 0 (gen 5)) (active (view 0 (gen 1))))) =
    push (D Grid.u5 * (D Grid.u5 * (1))) (active (D 1))
  rw [positive_center 0 1 (by decide),
    oriented 0 5 Grid.u5 (by decide)]
  simp only [Int.cast_one, one_smul, mul_one, push_product]

private theorem word8 : Ordered 8 := by
  change ((1:ℤ):ℂ) • (push (view 0 (gen 11)) (push (view 0 (gen 5)) (active (view 0 (gen 1))))) =
    push (D Grid.u11 * (D Grid.u5 * (1))) (active (D 1))
  rw [positive_center 0 1 (by decide),
    oriented 0 11 Grid.u11 (by decide), oriented 0 5 Grid.u5 (by decide)]
  simp only [Int.cast_one, one_smul, mul_one, push_product]

private theorem word9 : Ordered 9 := by
  change ((-1:ℤ):ℂ) • (push (view 3 (gen 11)) (push (view 3 (gen 5)) (active (view 3 (gen 1))))) =
    push (D 1 * (D Grid.u7 * (1))) (active (D 1))
  rw [negative_center 3 1 (by decide),
    oriented 3 11 1 (by decide), oriented 3 5 Grid.u7 (by decide)]
  simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul, push_neg,
    neg_neg, mul_one, push_product]

private theorem word10 : Ordered 10 := by
  change ((-1:ℤ):ℂ) • (push (view 3 (gen 5)) (push (view 3 (gen 5)) (active (view 3 (gen 1))))) =
    push (D Grid.u7 * (D Grid.u7 * (1))) (active (D 1))
  rw [negative_center 3 1 (by decide),
    oriented 3 5 Grid.u7 (by decide)]
  simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul, push_neg,
    neg_neg, mul_one, push_product]

private theorem word11 : Ordered 11 := by
  change ((-1:ℤ):ℂ) • (push (view 3 (gen 1)) (push (view 3 (gen 5)) (active (view 3 (gen 1))))) =
    push (D Grid.u11 * (D Grid.u7 * (1))) (active (D 1))
  rw [negative_center 3 1 (by decide),
    oriented 3 1 Grid.u11 (by decide), oriented 3 5 Grid.u7 (by decide)]
  simp only [Int.cast_neg, Int.cast_one, neg_smul, one_smul, push_neg,
    neg_neg, mul_one, push_product]

private theorem word12 : Ordered 12 := by
  change ((1:ℤ):ℂ) • (push (view 1 (gen 5)) (push (view 1 (gen 5)) (active (view 1 (gen 1))))) =
    push (D 1 * (D 1 * (1))) (active (D Grid.u5))
  rw [positive_center 1 Grid.u5 (by decide),
    oriented 1 5 1 (by decide)]
  simp only [Int.cast_one, one_smul, mul_one, push_product]

private theorem word13 : Ordered 13 := by
  change ((1:ℤ):ℂ) • (push (view 1 (gen 1)) (push (view 1 (gen 5)) (active (view 1 (gen 1))))) =
    push (D Grid.u5 * (D 1 * (1))) (active (D Grid.u5))
  rw [positive_center 1 Grid.u5 (by decide),
    oriented 1 1 Grid.u5 (by decide), oriented 1 5 1 (by decide)]
  simp only [Int.cast_one, one_smul, mul_one, push_product]

private theorem word14 : Ordered 14 := by
  change ((1:ℤ):ℂ) • (push (view 1 (gen 11)) (push (view 1 (gen 5)) (active (view 1 (gen 1))))) =
    push (D Grid.u7 * (D 1 * (1))) (active (D Grid.u5))
  rw [positive_center 1 Grid.u5 (by decide),
    oriented 1 11 Grid.u7 (by decide), oriented 1 5 1 (by decide)]
  simp only [Int.cast_one, one_smul, mul_one, push_product]

theorem ordered (j : Grid.N) : Ordered j := by
  fin_cases j
  · exact word0
  · exact word1
  · exact word2
  · exact word3
  · exact word4
  · exact word5
  · exact word6
  · exact word7
  · exact word8
  · exact word9
  · exact word10
  · exact word11
  · exact word12
  · exact word13
  · exact word14

end BHP9.Fresh.Scan
