module

public import BHP8PeakPhase
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Analysis.Complex.Basic

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.Topology.Algebra.Support

public section

/- Averaging the actual shifts of a continuous observable is enough.
   There is no separate continuity or integrability assumption on its
   piecewise expression. In particular no measure on ticks is postulated. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge.Coordinates

open MeasureTheory

variable {G D : Type} [Group G] [Group D] [TopologicalSpace G] [TopologicalSpace D]
    {q : ℕ} [NeZero q] [CompactSpace G] [ContinuousMul G]
    [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
    (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
    (c : Coordinates G D q)

/-- Cyclic translation of the exponent summation variable by a fixed residue. -/
private def slide (u : Fin q) : Fin q ≃ Fin q where
  toFun t := t + u
  invFun t := t - u
  left_inv t := add_sub_cancel_right t u
  right_inv t := sub_add_cancel t u

theorem finite_mean (F : G → ℝ) (hc : Continuous F)
    (K : Fin q → D → ℝ) (ck : ∀ i, Continuous (K i))
    (read : ∀ g, F g = K (c.tick g) (c.angle g)) :
    (∫ g, F g ∂μ) = (∑ i : Fin q, ∫ g, K i (c.angle g) ∂μ) / q := by
  classical
  let v (i : Fin q) := Classical.choose (c.cover 1 i)
  have hv (i : Fin q) : c.angle (v i) = 1 := (Classical.choose_spec (c.cover 1 i)).1
  have tv (i : Fin q) : c.tick (v i) = i := (Classical.choose_spec (c.cover 1 i)).2
  have sum_shift (g : G) :
      (∑ i : Fin q, F (v i * g)) = ∑ i : Fin q, K i (c.angle g) := by
    calc
      _ = ∑ i : Fin q, K (i + c.tick g) (c.angle g) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [read, c.step, tv, map_mul, hv, one_mul]
      _ = _ := (slide (c.tick g)).sum_comp (fun i => K i (c.angle g))
  have tr (i : Fin q) : (∫ g, F (v i * g) ∂μ) = ∫ g, F g ∂μ :=
    integral_mul_left_eq_self (μ := μ) F (v i)
  have h1 (i : Fin q) : Integrable (fun g => F (v i * g)) μ :=
    (hc.comp (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h2 (i : Fin q) : Integrable (fun g => K i (c.angle g)) μ :=
    ((ck i).comp c.cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply (eq_div_iff (by exact_mod_cast (NeZero.ne q : q ≠ 0) : (q : ℝ) ≠ 0)).mpr
  calc
    _ = ∑ i : Fin q, ∫ g, F (v i * g) ∂μ := by
      simp_rw [tr]; simp [mul_comm]
    _ = ∫ g, ∑ i : Fin q, F (v i * g) ∂μ :=
      (integral_finsetSum Finset.univ (f := fun i g => F (v i * g)) (fun i _ => h1 i)).symm
    _ = ∫ g, ∑ i : Fin q, K i (c.angle g) ∂μ := by simp_rw [sum_shift]
    _ = _ := integral_finsetSum Finset.univ (f := fun i g => K i (c.angle g))
      (fun i _ => h2 i)

theorem complex_mean (F : G → ℂ) (hc : Continuous F)
    (K : Fin q → D → ℝ) (ck : ∀ i, Continuous (K i))
    (read : ∀ g, F g = (K (c.tick g) (c.angle g) : ℂ)) :
    (∫ g, F g ∂μ) = (((∑ i : Fin q, ∫ g, K i (c.angle g) ∂μ) / q : ℝ) : ℂ) := by
  have e (g : G) : (F g).re = K (c.tick g) (c.angle g) := by rw [read]; rfl
  have l : F = fun g => ((F g).re : ℂ) := by
    funext g
    rw [e]
    exact read g
  have h := finite_mean μ c (fun g => (F g).re) (Complex.continuous_re.comp hc) K ck e
  calc
    _ = ∫ g, ((F g).re : ℂ) ∂μ := congrArg (fun f : G → ℂ => ∫ g, f g ∂μ) l
    _ = _ := by rw [integral_complex_ofReal, h]

end Butson.EightMoment.PeakBridge.Coordinates
end
