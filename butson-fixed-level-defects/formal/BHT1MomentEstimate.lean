module

public import BHT1PhaseEstimate
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Algebra.Monoid

import Mathlib.MeasureTheory.Integral.IntegrableOn

public section

/- Both moments use the very same measure and scalar-valued trace.
   The comparison itself does not require probability or invariance. -/
namespace Butson.TensorScale

open MeasureTheory

variable {G : Type*} [MeasurableSpace G] (μ : Measure G) (z : G → ℂ)

/-- Moment of the squared modulus for the conjugate-paired action. -/
@[expose] noncomputable def paired (r : ℕ) : ℝ := ∫ g, mass (z g)^r ∂μ

/-- Real part of the ordinary complex trace moment. -/
@[expose] noncomputable def signed (r : ℕ) : ℝ := ∫ g, (z g ^ r).re ∂μ

variable [TopologicalSpace G] [CompactSpace G] [T2Space G]
  [OpensMeasurableSpace G] [IsFiniteMeasureOnCompacts μ]

private theorem integrable_real {f : G → ℝ} (hf : Continuous f) : Integrable f μ :=
  integrableOn_univ.mp (ContinuousOn.integrableOn_compact isCompact_univ hf.continuousOn)

theorem compare_moments (hz : Continuous z) {K : ℝ} (h : ∀ g, PhaseBound K (z g))
    {m k : ℕ} (hm : 0 < m) (hk : k < 12) :
    |signed μ z (12*m+k) - paired μ z (6*m)| ≤ err K m * paired μ z m := by
  have cp (r : ℕ) : Continuous fun g => mass (z g)^r :=
    (continuous_pow r).comp ((continuous_pow 2).comp hz.norm)
  have cs : Continuous fun g => (z g ^ (12*m+k)).re :=
    Complex.continuous_re.comp ((continuous_pow _).comp hz)
  have major : Integrable (fun g => err K m * mass (z g)^m) μ :=
    integrable_real μ (continuous_const.mul (cp m))
  have b : ‖∫ g, ((z g ^ (12*m+k)).re - mass (z g)^(6*m)) ∂μ‖ ≤
      ∫ g, err K m * mass (z g)^m ∂μ := by
    apply norm_integral_le_of_norm_le major
    exact Filter.Eventually.of_forall fun g => by
      rw [Real.norm_eq_abs]
      exact sample (h g) hm hk
  rw [integral_sub (integrable_real μ cs) (integrable_real μ (cp (6*m))),
    Real.norm_eq_abs,integral_const_mul] at b
  exact b

end Butson.TensorScale
