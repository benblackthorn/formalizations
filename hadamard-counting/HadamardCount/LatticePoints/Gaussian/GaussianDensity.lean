/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.LatticePoints.Gaussian.GaussianRadial
import HadamardCount.LatticePoints.Gaussian.GaussianMaximum
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The Gaussian density of a lattice

`periodicGaussianDensity T a x = e^{-a‖x‖²}/G(x)`, where `G(x) = basisGaussianMass T a x` is
the Gaussian mass of the translate `x + L`. For `a > 0`, the density is positive, has
periodization one over `L`, and equals `1/G(0)` divided by `basisMomentRatio T a x`.
-/

public section

noncomputable section
open Set
open scoped ENNReal InnerProductSpace
namespace HadamardCount.LatticePoints
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
variable (T : (Fin n → ℝ) ≃L[ℝ] E) (a : ℝ)

/-- `e^{-a‖x‖²}` divided by the Gaussian mass of the translate `x + L`. -/
@[expose]
def periodicGaussianDensity (x:E) : ℝ := Real.exp (-a*‖x‖^2)/basisGaussianMass T a x

theorem periodicGaussianDensity_pos (ha : 0<a) (x:E) : 0<periodicGaussianDensity T a x :=
  div_pos (Real.exp_pos _) (basisGaussianMass_pos T a ha _)

theorem periodicGaussianDensity_period (ha : 0<a) (x:E) :
    (∑' z, ENNReal.ofReal (periodicGaussianDensity T a (basisIntegerMap T z+x)))=1 := by
  have hg (z) : periodicGaussianDensity T a (basisIntegerMap T z+x) =
      Real.exp (-a*‖basisIntegerMap T z+x‖^2)/basisGaussianMass T a x := by
    rw [periodicGaussianDensity,basisGaussianMass_periodic]
  have he : Summable (fun z => periodicGaussianDensity T a (basisIntegerMap T z+x)) :=
    ((summable_basis_gaussian T a ha x).div_const _).congr (fun z => (hg z).symm)
  rw [←ENNReal.ofReal_tsum_of_nonneg (fun _ => (periodicGaussianDensity_pos T a ha _).le) he,
    tsum_congr hg,tsum_div_const]
  change ENNReal.ofReal (basisGaussianMass T a x/basisGaussianMass T a x) = _
  rw [div_self (basisGaussianMass_pos T a ha x).ne',ENNReal.ofReal_one]

theorem periodicGaussianDensity_mul_ratio (ha:0<a) (x:E) :
    periodicGaussianDensity T a x*basisMomentRatio T a x=(basisGaussianMass T a 0)⁻¹ := by
  unfold periodicGaussianDensity basisMomentRatio
  rw [show -a*‖x‖^2=-(a*‖x‖^2) by ring,Real.exp_neg]
  field_simp [(basisGaussianMass_pos T a ha _).ne',Real.exp_ne_zero]

theorem periodicGaussianDensity_transfer (ha:0<a) (x y:E) :
    periodicGaussianDensity T a x =
      (basisMomentRatio T a y/basisMomentRatio T a x)*periodicGaussianDensity T a y := by
  apply (mul_left_cancel₀ (basisMomentRatio_pos T a ha x).ne')
  calc _ = (basisGaussianMass T a 0)⁻¹ := by rw [mul_comm,periodicGaussianDensity_mul_ratio T a ha]
    _ = basisMomentRatio T a y*periodicGaussianDensity T a y :=
          (mul_comm _ _).trans (periodicGaussianDensity_mul_ratio T a ha y) |>.symm
    _ = _ := by field_simp [(basisMomentRatio_pos T a ha x).ne']

end HadamardCount.LatticePoints
