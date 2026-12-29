module

public import BHSeedExact
public import BHRamificationStatement
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

public section
noncomputable section

namespace BHRamification.Eighth

open scoped ComplexConjugate Topology

private def scale (z : Quad) := (1 + s z * conj (s z)) ^ 2 * c6 z * conj (c6 z)

private def difference (θ : ℝ) := c3 (move θ) ^ 2 - 4 * scale (move θ)

private theorem diff_jet : At difference 0 (16384,0,0,0) := by
  have four : At (fun _ => 4) (4,0,0,0) 0 := At.fixed (by norm_num [val])
  exact At.reduce (topH.sub (four.mul bottomH)) (by decide +kernel) (by decide +kernel)

private theorem scale_value :
    (34 + 24 * (Real.sqrt 2 : ℂ)) * scale (move 0) = 16384 := by
  have h : scale (move 0) = val (139264,-98304,0,98304) := bottomH.1
  have h' := combine 139264 (-98304)
  norm_num at h'
  rw [h, h']
  linear_combination -2359296 * sqrt_square

private theorem formula (z : Quad) (e : scale z ≠ 0) :
    omega z = (c3 z ^ 2 - 4 * scale z) / scale z := by
  unfold scale at e
  have h := mul_ne_zero_iff.mp e
  have g := mul_ne_zero_iff.mp h.1
  have u := h.2
  have v := g.2
  have t : 1 + s z * conj (s z) ≠ 0 := fun K => g.1 (by rw [K]; norm_num)
  unfold omega U V scale
  field_simp

/-- The normalized discriminant crosses zero with the displayed real velocity. -/
theorem disc_derivative : HasDerivAt (fun θ : ℝ => omega (move θ))
    (34 + 24 * (Real.sqrt 2 : ℂ)) 0 := by
  have n : scale (move 0) ≠ 0 := (mul_ne_zero_iff.mp
    (show (34 + 24 * (Real.sqrt 2 : ℂ)) * scale (move 0) ≠ 0 by
      rw [scale_value]; norm_num)).2
  have d : HasDerivAt (fun θ => scale (move θ)) (val (-122880,86016,0,-86016)) 0 :=
    bottomH.2
  have u := diff_jet.2.div d n
  have h : HasDerivAt (fun θ => difference θ / scale (move θ))
      (34 + 24 * (Real.sqrt 2 : ℂ)) 0 := by
    apply u.congr_deriv
    rw [diff_jet.1, val_zero, zero_mul, sub_zero, val_int]
    norm_num
    rw [div_eq_iff (pow_ne_zero 2 n), pow_two, ← mul_assoc, scale_value]
  apply h.congr_of_eventuallyEq
  filter_upwards [d.continuousAt.eventually_ne n] with θ hn
  exact formula (move θ) hn

theorem derivative : derivativeTest := by
  have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) disc_derivative
  change HasDerivAt (fun θ : ℝ => (omega (move θ)).re) (34 + 24 * Real.sqrt 2) 0
  apply h.congr_deriv
  change (34 + 24 * (Real.sqrt 2 : ℂ)).re = _
  norm_num

end BHRamification.Eighth
end
