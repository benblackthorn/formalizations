module

public import ConductorDescent.Applications.TimeCharacter
public import ConductorDescent.Applications.BinaryOverlap
public import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.CharP.Lemmas

/-!
# Frobenius propagates an indicator zero

The powers of five give the fourteen square frequencies. For any
nonsquare slope the product with the reflected dilation then
vanishes at both types of nonzero frequency.
-/

public section

namespace ConductorDescent.BinaryOverlap

variable {K : Type*} [Field K] {ω : K} {S : Finset (ZMod 29)}

private theorem square_orbit :
    ∀ a : ZMod 29, a ^ 14 = 1 → ∃ j : Fin 14, ((5 ^ j.val : ℕ) : ZMod 29) = a := by
  decide

variable [CharP K 5]

private theorem square_zero (hω : IsPrimitiveRoot ω 29)
    (hz : ∑ x ∈ S, ω ^ x.val = 0) {a : ZMod 29} (ha : a ^ 14 = 1) :
    ∑ x ∈ S, χ ω (a * x) = 0 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨j, rfl⟩ := square_orbit a ha
  have he := congrArg (iterateFrobenius K 5 j.val) hz
  rw [map_sum, map_zero] at he
  simp_rw [char_smul hω, χ]
  simpa only [iterateFrobenius_def] using he

theorem zero_product (hω : IsPrimitiveRoot ω 29) (hm : 5 ∣ S.card)
    (hz : ∑ x ∈ S, ω ^ x.val = 0) {r : ZMod 29} (hr : r ∈ slopes) (a : ZMod 29) :
    (∑ x ∈ S, χ ω (a * x)) * (∑ y ∈ S, χ ω (-r * a * y)) = 0 := by
  by_cases ha : a = 0
  · simp only [ha, mul_zero, zero_mul, char_zero, Finset.sum_const, nsmul_eq_mul,
      (CharP.cast_eq_zero_iff K 5 _).mpr hm]
  rcases sign_cases a ha with hu | hu
  · rw [square_zero hω hz hu, zero_mul]
  have hv : (-r * a) ^ 14 = 1 := by
    rw [mul_pow, Even.neg_pow (by decide : Even 14), (Finset.mem_filter.mp hr).2, hu,
      neg_mul_neg, one_mul]
  rw [square_zero hω hz hv, mul_zero]

end ConductorDescent.BinaryOverlap
