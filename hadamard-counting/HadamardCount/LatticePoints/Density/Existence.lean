/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Statements.LatticePoints
public import HadamardCount.LatticePoints.Density.MaximizerDensity
import HadamardCount.LatticePoints.Density.Glue
import HadamardCount.LatticePoints.Gaussian.Periodization
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The log-concave density of Theorem 1.1 of Letwin, Reis and Rothvoss

`LogConcaveDensity b` is a positive, smooth, even probability density `f` on `E` with
`-log f - (π/e)‖x‖²` convex. Its periodization over the lattice `L` spanned by `b` is
`1/covol(L)`. The image of `densityMeasure f` modulo `L` is invariant under translation.
A `PeriodicDensity` with curvature `2π/e`, divided by the covolume, is one. So every lattice
of full rank whose dual is weakly stable has one (`logConcaveDensity_of_dualWeaklyStable`).
This is the existence direction of Theorem 1.1 of Letwin, Reis and Rothvoss, which the
proof of Proposition 2.3 uses; `Hessian` states its curvature as a bound on the Hessian of
`-log f`.
-/

public section

noncomputable section
open Module MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal InnerProductSpace
namespace HadamardCount.LatticePoints.Density

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A positive, smooth, even probability density with `-log f - (π/e)‖x‖²` convex,
periodization `1/covol(L)` over the lattice `L` spanned by `b`, symmetric law, and image
modulo `L` invariant under translation. -/
structure LogConcaveDensity (b : Basis (Fin n) ℝ E) where
  /-- The underlying real-valued probability density function. -/
  density : E → ℝ
  positive : ∀ x, 0 < density x
  smooth : ContDiff ℝ ⊤ density
  even : ∀ x, density (-x) = density x
  curvature : StrongLogConcavity densityCurvature density
  periodization : ∀ x, (∑' z : basisLattice b, density ((z:E)+x)) =
    (volume (ZSpan.fundamentalDomain b)).toReal⁻¹
  probability : IsProbabilityMeasure (densityMeasure density)
  symmetric : Measure.map (fun x : E => -x) (densityMeasure density) = densityMeasure density
  uniform :
    (Measure.map ((↑) : E → E ⧸ basisLattice b) (densityMeasure density)).IsAddLeftInvariant

theorem LogConcaveDensity.integral_one {b : Basis (Fin n) ℝ E} (P : LogConcaveDensity b) :
    (∫ x, P.density x) = 1 := by
  have hm := P.probability.measure_univ
  rw [densityMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at hm
  rw [integral_eq_lintegral_of_nonneg_ae
    (Filter.Eventually.of_forall (fun x => (P.positive x).le))
    P.smooth.continuous.aestronglyMeasurable, hm, ENNReal.toReal_one]

private lemma fundamentalDomain_measure_ne_top (b : Basis (Fin n) ℝ E) :
    (volume (ZSpan.fundamentalDomain b) : ℝ≥0∞) ≠ ⊤ := by
  have hpar : (volume (_root_.parallelepiped b) : ℝ≥0∞) < ⊤ := by
    rw [← Basis.coe_parallelepiped b]
    exact b.parallelepiped.isCompact.measure_lt_top
  exact ((measure_mono (ZSpan.fundamentalDomain_subset_parallelepiped b)).trans_lt hpar).ne

private lemma fundamentalDomain_toReal_pos (b : Basis (Fin n) ℝ E) :
    0 < (volume (ZSpan.fundamentalDomain b) : ℝ≥0∞).toReal :=
  ENNReal.toReal_pos (ZSpan.measure_fundamentalDomain_ne_zero b)
    (fundamentalDomain_measure_ne_top b)

private lemma ofPeriodicDensity_period_ennreal (b : Basis (Fin n) ℝ E)
    (P : PeriodicDensity densityCurvature (Submodule.span ℤ (Set.range b))) (x : E) :
    (∑' z : basisLattice b,
      ENNReal.ofReal ((volume (ZSpan.fundamentalDomain b) : ℝ≥0∞).toReal⁻¹ * P.f ((z : E) + x))) =
      (volume (ZSpan.fundamentalDomain b) : ℝ≥0∞)⁻¹ := by
  have hcv := fundamentalDomain_toReal_pos b
  have hcT := fundamentalDomain_measure_ne_top b
  have hc : 0 < (volume (ZSpan.fundamentalDomain b) : ℝ≥0∞).toReal⁻¹ := inv_pos.mpr hcv
  have hcp : ENNReal.ofReal (volume (ZSpan.fundamentalDomain b) : ℝ≥0∞).toReal⁻¹ =
      (volume (ZSpan.fundamentalDomain b) : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos hcv, ENNReal.ofReal_toReal hcT]
  simp only [ENNReal.ofReal_mul hc.le, ENNReal.tsum_mul_left]
  have hl : (∑' z : basisLattice b, ENNReal.ofReal (P.f ((z : E) + x))) = 1 := P.period x
  rw [hl, mul_one, hcp]

/-- A `PeriodicDensity` with curvature `2π/e` for the lattice spanned by a basis `b` of
`E`, divided by the covolume of that lattice, is a `LogConcaveDensity b`. -/
@[expose]
def LogConcaveDensity.ofPeriodicDensity (b : Basis (Fin n) ℝ E)
    (P : PeriodicDensity densityCurvature (Submodule.span ℤ (Set.range b))) :
    LogConcaveDensity b where
  density x := (volume (ZSpan.fundamentalDomain b) : ℝ≥0∞).toReal⁻¹ * P.f x
  positive x := by
    exact mul_pos (inv_pos.mpr (fundamentalDomain_toReal_pos b)) (P.positive x)
  smooth := by
    exact contDiff_const.mul P.smooth
  even x := by
    simp only [P.even]
  curvature := by
    let c := (volume (ZSpan.fundamentalDomain b) : ℝ≥0∞).toReal⁻¹
    have hc : 0 < c := inv_pos.mpr (fundamentalDomain_toReal_pos b)
    have H := ConvexOn.add P.curvature
      (convexOn_const (-Real.log c) (convex_univ : Convex ℝ (univ : Set E)))
    have hfun :
        (fun x : E => -Real.log (c * P.f x) - densityCurvature / 2 * ‖x‖ ^ 2) =
          (fun x : E => -Real.log (P.f x) - densityCurvature / 2 * ‖x‖ ^ 2) +
          (fun _ : E => -Real.log c) := by
      funext x
      change -Real.log (c * P.f x) - densityCurvature / 2 * ‖x‖ ^ 2 =
        (-Real.log (P.f x) - densityCurvature / 2 * ‖x‖ ^ 2) + (-Real.log c)
      rw [Real.log_mul hc.ne' (P.positive x).ne']
      ring
    unfold StrongLogConcavity
    change ConvexOn ℝ univ (fun x : E => -Real.log (c * P.f x) - densityCurvature / 2 * ‖x‖ ^ 2)
    rw [hfun]
    exact H
  periodization x := by
    let c := (volume (ZSpan.fundamentalDomain b) : ℝ≥0∞).toReal⁻¹
    have hcv := fundamentalDomain_toReal_pos b
    have hcT := fundamentalDomain_measure_ne_top b
    have hc : 0 < c := inv_pos.mpr hcv
    have hcp : ENNReal.ofReal c = (volume (ZSpan.fundamentalDomain b) : ℝ≥0∞)⁻¹ := by
      dsimp only [c]
      rw [ENNReal.ofReal_inv_of_pos hcv, ENNReal.ofReal_toReal hcT]
    have hh := congrArg ENNReal.toReal (ofPeriodicDensity_period_ennreal b P x)
    rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top), ← hcp] at hh
    simpa only [c, ENNReal.toReal_ofReal (mul_pos hc (P.positive _)).le,
      ENNReal.toReal_ofReal hc.le] using hh
  probability := by
    let K := basisLattice b
    let F := ZSpan.fundamentalDomain b
    let ν : Measure E := volume
    let c := (ν F).toReal⁻¹
    let w := fun x : E => ENNReal.ofReal (c * P.f x)
    have : Countable K := Countable.of_equiv (Fin n → ℤ) (integerBasisEquiv b)
    have hc0 : ν F ≠ 0 := ZSpan.measure_fundamentalDomain_ne_zero b
    have hcT : ν F ≠ ⊤ := fundamentalDomain_measure_ne_top b
    have hF : IsAddFundamentalDomain K F ν := ZSpan.isAddFundamentalDomain' b ν
    have hw : Measurable w := (contDiff_const.mul P.smooth).continuous.measurable.ennreal_ofReal
    have hπ : Measurable ((↑) : E → E ⧸ K) := QuotientAddGroup.measurable_coe
    have heq := quotient_map_of_constant_periodization K ν F hF w hw ((ν F)⁻¹)
      (ofPeriodicDensity_period_ennreal b P)
    have hm := congrArg (fun μ : Measure (E ⧸ K) => μ univ) heq
    change (Measure.map ((↑) : E → E ⧸ K) (ν.withDensity w)) univ =
      ((ν F)⁻¹ • Measure.map ((↑) : E → E ⧸ K) (ν.restrict F)) univ at hm
    have hmass : (ν.withDensity w) univ = (ν F)⁻¹ * ν F := by
      simpa only [Measure.map_apply hπ MeasurableSet.univ, preimage_univ,
        smul_apply, Measure.restrict_apply_univ, smul_eq_mul] using hm
    exact ⟨hmass.trans (ENNReal.inv_mul_cancel hc0 hcT)⟩
  symmetric := by
    let ν : Measure E := volume
    let c := (ν (ZSpan.fundamentalDomain b)).toReal⁻¹
    let w := fun x : E => ENNReal.ofReal (c * P.f x)
    have hw : Measurable w := (contDiff_const.mul P.smooth).continuous.measurable.ennreal_ofReal
    change Measure.map Neg.neg (ν.withDensity w) = ν.withDensity w
    ext s hs'
    rw [map_apply measurable_neg hs', withDensity_apply _ (measurable_neg hs'),
      withDensity_apply _ hs']
    have heven := (measurePreserving_neg ν).setLIntegral_comp_preimage hs' hw
    have hwe (x : E) : w (-x) = w x := congrArg ENNReal.ofReal (by simp only [P.even])
    simpa only [hwe] using heven
  uniform := by
    let K := basisLattice b
    let F := ZSpan.fundamentalDomain b
    let ν : Measure E := volume
    let c := (ν F).toReal⁻¹
    let w := fun x : E => ENNReal.ofReal (c * P.f x)
    have : Countable K := Countable.of_equiv (Fin n → ℤ) (integerBasisEquiv b)
    have hF : IsAddFundamentalDomain K F ν := ZSpan.isAddFundamentalDomain' b ν
    have hmF : MeasurableSet F := ZSpan.fundamentalDomain_measurableSet b
    have hw : Measurable w := (contDiff_const.mul P.smooth).continuous.measurable.ennreal_ofReal
    exact uniform_quotient_of_constant_periodization K ν F hF hmF w hw _
      (ofPeriodicDensity_period_ennreal b P)

/-- The existence direction of Theorem 1.1 of Letwin, Reis and Rothvoss
(arXiv:2610.29238v2): if the dual of the lattice spanned by the basis `b` is weakly
stable, that lattice has a `LogConcaveDensity`. -/
theorem logConcaveDensity_of_dualWeaklyStable (b : Basis (Fin n) ℝ E)
    (h : DualWeaklyStable (Submodule.span ℤ (Set.range b))) : Nonempty (LogConcaveDensity b) := by
  obtain ⟨P⟩ := periodicDensity_of_dualWeaklyStable (Submodule.span ℤ (Set.range b)) h
  exact ⟨LogConcaveDensity.ofPeriodicDensity b P⟩

end HadamardCount.LatticePoints.Density
