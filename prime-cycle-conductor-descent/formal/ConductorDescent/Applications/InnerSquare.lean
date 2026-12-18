module

public import ConductorDescent.Applications.FiveValues
public import ConductorDescent.Applications.OrbitEvaluation
import ConductorDescent.Applications.InnerIdentity
import Mathlib.Tactic.LinearCombination

/-!
# The square forced by an inner translation

Divide all five values by z times the second one. The two inner
values become the inverse pair z⁻¹ and z. The difference between
the central value and its conjugate changes sign, just as the
difference of the two opposite powers does.
-/

public section

namespace ConductorDescent.Progression

variable {K : Type*} [Field K] [CharP K 5] {a b c d e z : K}

private theorem inner_reduced (hz : Unitary z) (ha : Stable a) (hc : Stable c)
    (hf : Five a (bar K z) c z e) :
    ((z ^ 2 + bar K z ^ 2 - 1) * (c - bar K c)) ^ 2 =
      3 * (z ^ 2 + bar K z ^ 2) *
        ((z ^ 2 + bar K z ^ 2) ^ 2 + (z ^ 2 + bar K z ^ 2) + 2) := by
  have hz' : bar K (bar K z) = z := hz.stable
  unfold Stable at ha hc
  unfold Unitary at hz
  have hs : a + c + e + (z + bar K z) = 0 := by
    linear_combination hf.total
  have hs' := congrArg (bar K) hs
  simp only [map_add, hz', map_zero] at hs'
  rw [add_comm (bar K z) z] at hs'
  have hp : bar K a + e + z ^ 2 * (c + bar K c) = 0 := by
    have h := hf.first
    rw [hz'] at h
    linear_combination z * h - (bar K a + e) * hz
  have hp' := congrArg (bar K) hp
  simp only [map_add, map_mul, map_pow, ha, hc, map_zero] at hp'
  rw [add_comm (bar K c) c] at hp'
  have hq := hf.second
  rw [hz', ← sq] at hq
  have hq' := congrArg (bar K) hq
  simp only [map_add, map_mul, map_pow, ha, hc, map_zero] at hq'
  have hh : (z + bar K z) ^ 2 = z ^ 2 + bar K z ^ 2 + 2 := by
    linear_combination 2 * hz
  rw [inner_identity hs hs' hp hp' hq hq' hh]
  linear_combination (z ^ 2 + bar K z ^ 2) ^ 2 * (1 - (z ^ 2 + bar K z ^ 2)) * five_zero K

private theorem inner_normalized (hz : Unitary z) (ha : Stable a) (hc : Stable c)
    (hf : Five a (bar K z) c z e) :
    FixedSquare (innerValue (z ^ 2 + (z ^ 2)⁻¹)) := by
  rw [← inv_pow, ← hz.inverse]
  have hz' : bar K (bar K z) = z := hz.stable
  have hunit : z * bar K z = 1 := hz
  unfold Stable at hc
  let k := z ^ 2 + bar K z ^ 2
  refine ⟨(k - 1) * (c - bar K c) * (z ^ 2 - bar K z ^ 2), ?_, ?_⟩
  · simp only [k, map_mul, map_sub, map_add, map_pow, map_one, hc, hz']
    ring
  have hh : (z ^ 2 - bar K z ^ 2) ^ 2 = k ^ 2 - 4 := by
    unfold k
    linear_combination -4 * (z * bar K z + 1) * hunit
  rw [mul_pow, inner_reduced hz ha hc hf, hh]
  rfl

theorem inner_square (ht : IsPrimitiveRoot d 29) (ha : Stable a) (hb : Stable b)
    (hc : Stable c) (hn : b ≠ 0) (hf : Five a b c (d * b) e) :
    FixedSquare (innerValue (d + d⁻¹)) := by
  let z := d ^ 15
  have hz : Unitary z := (unitary_of_primitive ht).pow 15
  have hd : z ^ 2 = d := half_exponent ht
  have hs := hz.stable.mul hb
  have hh := hf.divide (z * b)
  have h₁ : b / (z * b) = bar K z := by
    rw [hz.inverse, div_mul_eq_div_div_swap, div_self hn, one_div]
  have h₂ : d * b / (z * b) = z := by
    rw [mul_div_mul_right _ _ hn, ← hd, sq, mul_div_cancel_right₀ _ hz.ne]
  rw [h₁, h₂] at hh
  have h := inner_normalized hz (ha.div hs) (hc.div hs) hh
  rwa [hd] at h

end ConductorDescent.Progression
