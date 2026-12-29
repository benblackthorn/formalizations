module

public import BHP8SpinDifference
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Topology.Algebra.Support
import Mathlib.MeasureTheory.Function.LocallyIntegrable

public section

/- Continuity of the divided integral follows on one compact product,
   independently of n tending to infinity: n is fixed throughout. -/
noncomputable section
namespace Butson.EightMoment.PeakBridge.Spin

open MeasureTheory Filter
open scoped Topology

theorem step_ne {t : ℝ} (ht : t ≠ 0) : step t ≠ 0 :=
  div_ne_zero (mul_ne_zero (by norm_num) ht) (by positivity)

theorem step_cont : Continuous step := by
  unfold step
  exact (continuous_const.mul continuous_id).div
    (continuous_const.add (continuous_id.pow 2)) (fun t => by positivity)

theorem split_cont {A : Type} [TopologicalSpace A] {a b : A → ℝ}
    (ha : Continuous a) (hb : Continuous b) (n : ℕ) :
    Continuous (fun p => splitPow (a p) (b p) n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact (ha.pow n).add (hb.mul ih)

variable {G : Type} [TopologicalSpace G] {X Y Z : G → ℝ}

theorem diff_cont (cx : Continuous X) (cy : Continuous Y) (cz : Continuous Z) (n : ℕ) :
    Continuous (Function.uncurry (fun (t : ℝ) (g : G) => diff n t (X g) (Y g) (Z g))) := by
  have x : Continuous (fun p : ℝ × G => X p.2) := cx.comp continuous_snd
  have y : Continuous (fun p : ℝ × G => Y p.2) := cy.comp continuous_snd
  have z : Continuous (fun p : ℝ × G => Z p.2) := cz.comp continuous_snd
  have t : Continuous (fun p : ℝ × G => p.1) := continuous_fst
  have a := y.sub (t.mul z)
  have b := x.add ((step_cont.comp t).mul a)
  exact ((y.mul a).mul (split_cont b x n)).sub ((z.add (t.mul y)).mul (b.pow n))

variable [CompactSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ]

theorem integrable {f : G → ℝ} (cf : Continuous f) : Integrable f μ :=
  cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem at_origin {F : ℝ → G → ℝ} (cf : Continuous F.uncurry)
    (zero : ∀ t : ℝ, t ≠ 0 → (∫ g, F t g ∂μ) = 0) :
    (∫ g, F 0 g ∂μ) = 0 := by
  have k : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ (Set.univ : Set G)) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨C,hC⟩ := k.exists_bound_of_continuousOn cf.continuousOn
  have c : ContinuousAt (fun t => ∫ g, F t g ∂μ) 0 := by
    apply continuousAt_of_dominated (F := F) (bound := fun _ => C)
    · exact Eventually.of_forall fun t =>
        (integrable μ (f := F t)
          (cf.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    · have u : Set.Icc (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by norm_num) (by norm_num)
      filter_upwards [u] with t ht
      exact Filter.Eventually.of_forall fun g => hC (t,g) ⟨ht,Set.mem_univ _⟩
    · exact integrable_const C
    · apply Filter.Eventually.of_forall
      intro g
      have ct : Continuous (fun t => F t g) :=
        cf.comp (continuous_id.prodMk continuous_const)
      exact ct.continuousAt
  have v : Tendsto (fun n : ℕ => ∫ g, F ((n : ℝ)⁻¹) g ∂μ) atTop (𝓝 (0 : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact (zero _ (by positivity)).symm
  exact tendsto_nhds_unique (c.tendsto.comp BHP8.Peak.inv_nat) v

end Butson.EightMoment.PeakBridge.Spin
end
