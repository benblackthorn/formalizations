module

public import BHT11DirectGround

import Mathlib.Algebra.BigOperators.Ring.Finset

public section

noncomputable section
namespace BHT11Direct.Ground
open scoped Classical
open BHT11Direct.Sectors
open BHT11Levels (Axis)
open scoped ComplexConjugate

variable {q p r : ℕ} {ζ η : ℂ} [NeZero q] [NeZero p]

private theorem front (X : ↥(Once q p r ζ η)) (i t : Axis q p r) (h : i ≠ t) :
    (∑ j, H q p r ζ η i j * conj (H q p r ζ η t j) *
      (X.val i j - X.val t j)) = 0 := by
  simpa only [response,summand,pow_one] using X.property 1 rfl i t h

private theorem back (X : ↥(Once q p r ζ η)) (i t : Axis q p r) (h : i ≠ t) :
    (∑ j, H q p r ζ η i j * conj (H q p r ζ η t j) *
      (conj (X.val t j) - conj (X.val i j))) = 0 := by
  have two (z : ℂ) : conj (conj z) = z := by simp
  have e := congrArg (starRingEnd ℂ) (front X t i h.symm)
  simp only [map_sum,map_mul,map_sub,map_zero,two] at e
  refine Eq.trans ?_ e
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (H q p r ζ η i j) (conj (H q p r ζ η t j))]

/-- Select the imaginary part for true and the real part for false. -/
@[expose] def part (b : Bool) (z : ℂ) : ℝ := if b then z.im else z.re

/-- Multiplier of the forward difference when extracting twice its real or imaginary part. -/
private def L (b : Bool) : ℂ := if b then -Complex.I else 1
/-- Multiplier of the reversed conjugate difference in the same component identity. -/
private def R (b : Bool) : ℂ := if b then -Complex.I else -1

private theorem component_identity (b : Bool) (x y : ℂ) :
    (2 : ℂ) * (Complex.ofRealHom (part b x) - Complex.ofRealHom (part b y)) =
      L b * (x-y) + R b * (conj y - conj x) := by
  change (2 : ℂ) * ((part b x : ℂ) - (part b y : ℂ)) = _
  cases b <;> apply Complex.ext <;> simp [part,L,R] <;> ring

theorem part_mem (b : Bool) (X : ↥(Once q p r ζ η)) :
    (Matrix.of fun i j => part b (X.val i j)) ∈
      kernel Complex.ofRealHom (H q p r ζ η) := by
  intro i t h
  let A := H q p r ζ η
  let Y := Matrix.of fun i j => part b (X.val i j)
  have e : (2 : ℂ) * test Complex.ofRealHom A Y i t =
      L b * (∑ j, A i j * conj (A t j) * (X.val i j - X.val t j)) +
      R b * (∑ j, A i j * conj (A t j) * (conj (X.val t j) - conj (X.val i j))) := by
    unfold test
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    let C := A i j * conj (A t j)
    calc
      _ = C * ((2 : ℂ) *
          (Complex.ofRealHom (part b (X.val i j)) - Complex.ofRealHom (part b (X.val t j)))) := by
        simp only [Y,Matrix.of_apply,C]
        ring
      _ = _ := by rw [component_identity]; unfold C; ring
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 by norm_num)
  change (2 : ℂ) * test Complex.ofRealHom A Y i t = 2 * 0
  rw [e]
  unfold A
  rw [front X i t h,back X i t h]
  simp

/-- A real tangent vector obtained by taking one component of a complex row solution. -/
@[expose] def component (b : Bool) (X : ↥(Once q p r ζ η)) :
    ↥(kernel Complex.ofRealHom (H q p r ζ η)) := ⟨_,part_mem b X⟩

end BHT11Direct.Ground
