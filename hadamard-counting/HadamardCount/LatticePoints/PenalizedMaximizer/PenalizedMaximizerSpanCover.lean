/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.LatticePoints.PenalizedMaximizer.PenalizedMaximizerRational
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Analysis.InnerProductSpace.Subspace
import HadamardCount.LatticePoints.Gaussian.DyadicCover
import HadamardCount.LatticePoints.Gaussian.Quartic
import HadamardCount.LatticePoints.PenalizedMaximizer.PenalizedMaximizerSpan
import HadamardCount.LatticePoints.Gaussian.GaussianDensity

/-!
# The covering radius of the lattice points in the span of a maximizer

At a maximizer `B` of the penalized Gaussian mass, the covariance bound and the
fourth-power doubling of the moment ratio bound the Gaussian density `f` of the lattice
points in the span of `B` by `f(y) ≤ e^{-(3K/8)‖y‖²} f(y/2)`, with `K` from the covariance
bound. Since `f` has periodization one, the covering argument of `DyadicCover` bounds the
squared covering radius of that lattice by `spanRadiusFactor s` times its rank.
-/

public section

noncomputable section
open Set Module
open scoped ENNReal InnerProductSpace BigOperators
namespace HadamardCount.LatticePoints
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {n k d : ℕ}

/-- The constant `32/(π²s²)` in the bound on the squared covering radius. -/
@[expose]
def spanRadiusFactor (s:ℝ) := 8/(Real.pi^2*s^2/4)

private theorem numerical_cover_factor {K : ℝ} (hK:0<K) {k:ℕ} (hk:0<k) :
    ENNReal.ofReal (Real.exp (-(3*K/8)*((8/K)*k))) * (2:ℝ≥0∞)^k < 1 := by
  have h2k : (2:ℝ)^k < Real.exp (3*(k:ℝ)) := by
    rw [mul_comm (3:ℝ),Real.exp_nat_mul]
    exact pow_lt_pow_left₀ (by linarith [Real.add_one_le_exp (3:ℝ)]) (by norm_num) hk.ne'
  have hr : -(3*K/8)*((8/K)*k) = -(3*(k:ℝ)) := by field_simp
  rw [hr,Real.exp_neg,←show ENNReal.ofReal ((2:ℝ)^k) = (2:ℝ≥0∞)^k by
    rw [ENNReal.ofReal_pow (by norm_num : (0:ℝ)≤2)]; norm_num,
      ←ENNReal.ofReal_mul (by positivity)]
  rw [←ENNReal.ofReal_one,ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
  simpa only [inv_mul_eq_div,div_lt_one (Real.exp_pos _)] using h2k

/-- At a maximizer `B`, let `v` be a basis of the span of `B`, of dimension `k > 0`, whose
integer combinations are the lattice points in that span. Every point of the span lies
within squared distance `spanRadiusFactor s · k` of one of them. -/
theorem maximizer_span_covers (b:Basis (Fin n) ℝ E) {s:ℝ} (hs:0<s)
    (B:Fin d→E)
    (hbest : ∀ C : Fin d→E, penalizedGaussianMass b.equivFunL.symm s C ≤
      penalizedGaussianMass b.equivFunL.symm s B)
    (v:Basis (Fin k) ℝ (familySpan B))
    (hblock : Set.range (fun z => ((basisIntegerMap v.equivFunL.symm z : familySpan B):E)) =
      Set.range (basisIntegerMap b.equivFunL.symm) ∩ (familySpan B : Set E))
    (hk:0<k) (x:familySpan B) :
    ∃z, ‖basisIntegerMap v.equivFunL.symm z+x‖^2 ≤ spanRadiusFactor s*k := by
  let W := familyWhitener B
  let T := whitenedSubspaceBasis B v
  let Z := basisIntegerMap v.equivFunL.symm
  let H := basisGaussianMass T Real.pi 0
  let K := Real.pi^2*s^2/4
  let R := Real.sqrt ((8/K)*k)
  let m := fun y:familySpan B => basisMomentRatio T Real.pi (W y)
  let F := fun y:familySpan B => periodicGaussianDensity T Real.pi (W y)
  have hK : 0<K := by dsimp only [K]; positivity
  have hH : 0<H := basisGaussianMass_pos T Real.pi Real.pi_pos _
  have hR : R^2=(8/K)*k := Real.sq_sqrt (by positivity)
  have hlow (y:familySpan B) : 1+K*‖y‖^2 ≤ m y := by
    let S := ∑'z,
      Real.exp (-Real.pi*‖basisIntegerMap T z‖^2)*⟪basisIntegerMap T z,W y⟫_ℝ^2
    have hb : (s^2/2*‖y‖^2)*H ≤ S :=
      le_trans (mul_le_mul_of_nonneg_right (by nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg ‖y‖)])
        hH.le) (maximizer_span_second_ge b hs B hbest v hblock y)
    have hS : 0 ≤ S := tsum_nonneg fun z => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    have hvar : s^2/2*‖y‖^2 ≤ S/H := (le_div_iff₀ hH).mpr hb
    calc
      _ = 1+(Real.pi^2/2)*(s^2/2*‖y‖^2) := by dsimp only [K]; ring
      _ ≤ 1+(Real.pi^2/2)*(S/H) := by gcongr
      _ = 1+(Real.pi^2/2)*S/H := by ring
      _ ≤ 1+2*Real.pi^2*S/H := by
        have hSH : 0 ≤ S/H := div_nonneg hS hH.le
        have hpi : 0 ≤ Real.pi^2 := sq_nonneg _
        rw [mul_div_assoc, mul_div_assoc]
        nlinarith
      _ ≤ _ := basisMomentRatio_second_lower T Real.pi Real.pi_pos (W y)
  have hd (y:familySpan B) : m y^4 ≤ m ((2:ℝ) • y) := by
    simpa only [m,map_smul] using basisMomentRatio_quartic T Real.pi Real.pi_pos (W y)
  have hperiod (y:familySpan B) : (∑' z,ENNReal.ofReal (F (Z z+y)))=1 := by
    have hZ (z : Fin k → ℤ) : W (Z z) = basisIntegerMap T z := rfl
    simpa only [F,map_add,hZ] using periodicGaussianDensity_period T Real.pi Real.pi_pos (W y)
  let c := Real.exp (-(3*K/8)*R^2)
  have hrad (y:familySpan B) (hy:R<‖y‖) : ENNReal.ofReal (F y) ≤
      ENNReal.ofReal c*ENNReal.ofReal (F ((1/2:ℝ) • y)) := by
    have hra : m ((1/2:ℝ) • y)/m y ≤ c :=
      (ratio_half_of_quartic_doubling m K hK.le hlow hd y).trans (by
        apply Real.exp_le_exp.mpr
        have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hy.le 2
        nlinarith [mul_nonneg (show 0≤3*K/8 by positivity) (sub_nonneg.mpr hsq)])
    rw [←ENNReal.ofReal_mul (Real.exp_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    have hrel : F y = (m ((1/2:ℝ) • y)/m y)*F ((1/2:ℝ) • y) :=
      periodicGaussianDensity_transfer T Real.pi Real.pi_pos (W y) (W ((1/2:ℝ) • y))
    rw [hrel]
    exact mul_le_mul_of_nonneg_right hra (periodicGaussianDensity_pos T Real.pi Real.pi_pos _).le
  have hc : ENNReal.ofReal c*(2:ℝ≥0∞)^k<1 := by
    dsimp only [c]; rw [hR]; exact numerical_cover_factor hK hk
  obtain ⟨z,hz⟩ := cover_of_dyadic_period Z (fun y => ENNReal.ofReal (F y)) hperiod R
    (ENNReal.ofReal c) hrad hc x
  exact ⟨z,(pow_le_pow_left₀ (norm_nonneg _) hz 2).trans_eq hR⟩

end HadamardCount.LatticePoints
