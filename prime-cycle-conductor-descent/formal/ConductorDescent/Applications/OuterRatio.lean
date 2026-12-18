module

public import ConductorDescent.Applications.OuterSquare
import Mathlib.Tactic.LinearCombination

/-!
# Comparing the two mixed steps

At a frequency where the outer test gives a nonsquare, y² is
one. Squaring the conjugate ratio of the third step removes
the sign. The same relation for step four uses no exceptional
frequency.
-/

public section

namespace ConductorDescent.Progression

variable {K : Type*} [Field K] [CharP K 5] {a b c d e t y z : K}

private theorem third_identity (ha : Stable a) (hb : Stable b) (hz : Unitary z)
    (hy : y ^ 2 = 1) :
    let R := third a b (z * y * b) (z ^ 2 * a)
    R ^ 2 = (z ^ 2) ^ 3 * bar K R ^ 2 := by
  let R := third a b (z * y * b) (z ^ 2 * a)
  have hy' : bar K y = y := by
    rcases sq_eq_one_iff.mp hy with rfl | rfl <;> simp
  have hr : R = y * z ^ 3 * bar K R := by
    unfold R third
    unfold Stable at ha hb
    simp only [map_mul, map_add, map_pow, ha, hb, hy']
    have he : z ^ 3 * bar K z ^ 2 = z := by
      rw [pow_succ, mul_right_comm, ← mul_pow, hz, one_pow, one_mul]
    have hd : z ^ 3 * bar K z = z ^ 2 := by
      rw [pow_succ, mul_assoc, hz, mul_one]
    linear_combination -(y * b * bar K a) * he - (a * bar K b * y ^ 2) * hd -
      (z ^ 2 * a * bar K b) * hy
  change R ^ 2 = _
  exact (congrArg (· ^ 2) hr).trans (by rw [mul_pow, mul_pow, hy]; ring)

theorem outer_ratio (ht : IsPrimitiveRoot t 29) (ha : Stable a) (hb : Stable b)
    (hc : Stable c) (hn : b ≠ 0) (hf : Five a b c d (t * a))
    (hs : ¬ FixedSquare (outerValue (t + t⁻¹))) :
    third a b d (t * a) ^ 2 = t ^ 3 * bar K (third a b d (t * a)) ^ 2 := by
  let z := t ^ 15
  have hz : Unitary z := (unitary_of_primitive ht).pow 15
  have he : z ^ 2 = t := half_exponent ht
  let x := z * (a / b)
  let y := bar K z * (d / b)
  have hx : bar K z * x = a / b := by
    unfold x
    rw [← mul_assoc, mul_comm (bar K z), hz, one_mul]
  have hy : z * y = d / b := by
    unfold y
    rw [← mul_assoc, hz, one_mul]
  have hf' : Five (bar K z * x) 1 (c / b) (z * y) (z * x) := by
    have h := hf.divide b
    rw [div_self hn] at h
    rw [hx, hy, show z * x = t * a / b by unfold x; rw [← mul_assoc, ← sq, he, mul_div_assoc]]
    exact h
  have hy' : y ^ 2 = 1 := by
    by_contra h
    have := outer_square hz (hz.stable.mul (ha.div hb)) (hc.div hb) hf' h
    rw [he] at this
    exact hs this
  have h := third_identity ha hb hz hy'
  rw [hy, div_mul_cancel₀ _ hn, he] at h
  exact h

theorem fourth_ratio (ht : IsPrimitiveRoot t 29) (ha : Stable a) :
    fourth a (t * a) = t ^ 2 * bar K (fourth a (t * a)) := by
  unfold fourth
  rw [map_mul, map_mul, ha, bar_primitive ht]
  have hi := ht.ne_zero (by decide)
  linear_combination -(t * a * bar K a) * (mul_inv_cancel₀ hi)

theorem fourth_ne (ha : a ≠ 0) (he : e ≠ 0) : fourth a e ≠ 0 :=
  mul_ne_zero he ((map_ne_zero (bar K)).mpr ha)

end ConductorDescent.Progression
