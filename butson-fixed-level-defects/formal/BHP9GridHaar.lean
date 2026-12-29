module

public import BHP9GridPack
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Analysis.Complex.Basic

import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Data.Fintype.BigOperators

public section

/- Count left translates of a single Haar integrand, not independent letters. -/
noncomputable section
namespace BHP9.Packing
open MeasureTheory

variable {G : Type} [Group G] [TopologicalSpace G] [ContinuousMul G] [CompactSpace G]
    [T2Space G] [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]

theorem translated_integral {n : ℕ} (z : Grid n → G) (F : G → ℂ)
    (hc : Continuous F) :
    (∫ g, ∑ i : Grid n, F ((z i)⁻¹ * g) ∂μ) =
      (n : ℂ)^15 * ∫ g, F g ∂μ := by
  have hi (i : Grid n) : Integrable (fun g => F ((z i)⁻¹ * g)) μ := by
    have ci : Continuous fun g => F ((z i)⁻¹ * g) :=
      hc.comp (continuous_const.mul continuous_id)
    exact integrableOn_univ.mp
      (ContinuousOn.integrableOn_compact isCompact_univ ci.continuousOn)
  have shift (i : Grid n) : (∫ g, F ((z i)⁻¹ * g) ∂μ) = ∫ g, F g ∂μ :=
    integral_mul_left_eq_self (μ := μ) F ((z i)⁻¹)
  rw [integral_finsetSum Finset.univ (f := fun i g => F ((z i)⁻¹ * g)) (fun i _ => hi i)]
  simp only [shift, Finset.sum_const, Finset.card_univ, Grid, Fintype.card_fun,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]

theorem haar_bound {C D : ℝ} {f : G → ℂ} {d : G → G → ℝ}
    (hc : Continuous f) (h : Geometry f d C) (hd : 0 < D) (hm : Mesh d D)
    {n r : ℕ} (hn : 0 < n) (hr : n^2 ≤ r) :
    (n : ℝ)^15 * ‖∫ g, (f g)^r ∂μ‖ ≤ budget C D := by
  obtain ⟨z,hz⟩ := hm n hn
  have tor (g : G) :
      ‖∑ i : Grid n, f ((z i)⁻¹ * g)^r‖ ≤ budget C D := by
    refine le_trans (norm_sum_le _ _) ?_
    simp only [norm_pow]
    exact translates h hd hn hr z hz g
  have e := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun g => ∑ i : Grid n, f ((z i)⁻¹ * g)^r)
    (C := budget C D) (Filter.Eventually.of_forall tor)
  rw [translated_integral μ z (fun g => (f g)^r) ((continuous_pow r).comp hc),
    norm_mul, norm_pow, Complex.norm_natCast, probReal_univ, mul_one] at e
  exact e

end BHP9.Packing
end
