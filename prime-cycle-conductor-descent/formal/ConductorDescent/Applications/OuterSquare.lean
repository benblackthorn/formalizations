module

public import ConductorDescent.Applications.FiveValues
public import ConductorDescent.Applications.OrbitEvaluation
import ConductorDescent.Applications.OuterIdentity
import Mathlib.Tactic.LinearCombination

/-!
# The square forced away from the two exceptional outer values

After normalizing the second entry to one, the two endpoints
have values z⁻¹x and zx. The second equation makes y fixed under
conjugation. The quadratic identity therefore supplies a fixed
square root of the discriminant.
-/

public section

namespace ConductorDescent.Progression

variable {K : Type*} [Field K] [CharP K 5] {z x y c h : K}

private theorem discriminant (hh : bar K h = h) (hy : bar K y = y)
    (he : h ^ 3 * (1 + y ^ 2) + (3 - h ^ 4) * y = 0) :
    FixedSquare (outerValue (h ^ 2 - 2)) := by
  refine ⟨2 * h ^ 3 * y + (3 - h ^ 4), ?_, ?_⟩
  · simp only [map_add, map_mul, map_pow, map_sub, map_ofNat, hh, hy]
  unfold outerValue
  linear_combination 4 * h ^ 3 * he + (1 - 3 * h ^ 4 + 2 * h ^ 2) * five_zero K

private theorem outer_second (hz : Unitary z) (hx : Stable x) (hc : Stable c)
    (hf : Five (bar K z * x) 1 c (z * y) (z * x)) :
    bar K y = y ∧ y = 2 * (z + bar K z) * x * bar K x +
      (1 + z * y) * bar K x + (1 + bar K z * y) * x := by
  have hz' : bar K (bar K z) = z := hz.stable
  have h₀ : y = -(c * bar K x + x * bar K c) := by
    have h := hf.second
    rw [map_one, map_mul, hz'] at h
    apply mul_left_cancel₀ hz.ne
    linear_combination h
  have hy : bar K y = y := by
    have h₁ := congrArg (bar K) h₀
    unfold Stable at hx hc
    rw [map_neg, map_add, map_mul, map_mul, hx, hc] at h₁
    exact h₁.trans (by rw [h₀]; ring)
  have he : c = -(z + bar K z) * x - 1 - z * y := by
    linear_combination hf.total
  have he' := congrArg (bar K) he
  simp only [map_sub, map_mul, map_neg, map_add, map_one, hy, hz'] at he'
  refine ⟨hy, ?_⟩
  rw [he', he] at h₀
  linear_combination h₀

private theorem outer_first (hz : Unitary z) (hy : bar K y = y)
    (hf : Five (bar K z * x) 1 c (z * y) (z * x)) :
    (y - (z + bar K z)) * x + z * (1 - (z + bar K z) * y) * bar K x =
      1 + 2 * z * y + y ^ 2 := by
  have hz' : bar K (bar K z) = z := hz.stable
  have hu : z * bar K z = 1 := hz
  have h := hf.first
  simp only [map_one, map_mul, hz', hy] at h
  have he := congrArg (bar K) hf.total
  simp only [map_zero, map_one, map_add, map_mul, hz', hy] at he
  linear_combination h - hf.total - (z * y) * he + (y ^ 2 - x * y) * hu

theorem outer_square (hz : Unitary z) (hx : Stable x) (hc : Stable c)
    (hf : Five (bar K z * x) 1 c (z * y) (z * x)) (hy : y ^ 2 ≠ 1) :
    FixedSquare (outerValue (z ^ 2 + (z ^ 2)⁻¹)) := by
  obtain ⟨hy', hq⟩ := outer_second hz hx hc hf
  have hp := outer_first hz hy' hf
  have hp' := congrArg (bar K) hp
  have hz' : bar K (bar K z) = z := hz.stable
  unfold Stable at hx
  simp only [map_one, map_mul, map_add, map_sub, map_pow, map_ofNat, hy', hz', hx] at hp'
  rw [add_comm (bar K z) z] at hp'
  have he := outer_identity hz rfl hy hp hp' hq
  have hh : bar K (z + bar K z) = z + bar K z := by rw [map_add, hz', add_comm]
  have hk : z ^ 2 + (z ^ 2)⁻¹ = (z + bar K z) ^ 2 - 2 := by
    rw [← inv_pow, ← hz.inverse]
    have hu : z * bar K z = 1 := hz
    linear_combination -2 * hu
  rw [hk]
  exact discriminant hh hy' he

end ConductorDescent.Progression
