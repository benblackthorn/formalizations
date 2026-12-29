module

public import BHC5PatchMass
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.Restrict

import BHC5HaarSections
import Mathlib.MeasureTheory.Measure.Module

public section

/-! Compute the local normalized Haar push, with a single normalization
for all sufficiently small radii. A left-invariant probability on the
actual group is used, not a product measure on a phantom atlas. -/

noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal
namespace Butson.SheetMeasure.LocalVolume.Chart

variable {V G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [ProperSpace V] [MeasurableSpace V] [BorelSpace V]
    [Group G] [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    [ContinuousMul G] [MeasurableMul₂ G] [MeasurableMul G] [MeasurableInv G]
    (c : Chart V G) (m : Measure V) [Measure.IsAddHaarMeasure m]
    (ν : Measure G) [IsProbabilityMeasure ν] [Measure.IsMulLeftInvariant ν]
    [Measure.IsOpenPosMeasure ν]

omit [ProperSpace V] [OpensMeasurableSpace G] [Measure.IsOpenPosMeasure ν] in
private theorem proportion {B C : Set V} (sb : B ⊆ c.U) (sub : C ⊆ B)
    (mb : MeasurableSet B) (mc : MeasurableSet C)
    (ma : MeasurableSet (c.ψ '' B)) (my : MeasurableSet (c.ψ '' C))
    (pb : c.patch m B ≠ 0) (fb : c.patch m B ≠ ∞) :
    (ν (c.ψ '' B) / c.patch m B) * c.patch m C = ν (c.ψ '' C) := by
  have fc : c.patch m C ≠ ∞ := ne_of_lt
    (lt_of_le_of_lt (measure_mono sub) (lt_top_iff_ne_top.mpr fb))
  have eq := LocalVolume.compare ν (c.patch m) c.meas fb fc ma my
    (c.overlap m sb (sub.trans sb) mb mc ma my)
  calc
    _ = (ν (c.ψ '' B) * c.patch m C) / c.patch m B := by
      rw [div_eq_mul_inv, div_eq_mul_inv, mul_right_comm]
    _ = _ := by rw [← eq, ENNReal.mul_div_cancel_right pb fb]

theorem normalized :
    ∃ δ : ℝ, 0 < δ ∧ Metric.ball (0 : V) δ ⊆ c.U ∧
    ∃ α : ℝ≥0, 0 < α ∧
      (α : ℝ≥0∞) = ν (c.ψ '' Metric.ball 0 δ) / c.patch m (Metric.ball 0 δ) ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ δ →
        Measure.map c.ψ
          ((m.restrict (Metric.ball 0 ρ)).withDensity
            (fun y => ((α * c.j y : ℝ≥0) : ℝ≥0∞))) =
          ν.restrict (c.ψ '' Metric.ball 0 ρ) := by
  obtain ⟨δ, hp, sb, pb, fb, pa⟩ := c.small_mass m ν
  let B := Metric.ball (0 : V) δ
  have op : IsOpen B := Metric.isOpen_ball
  have ma : MeasurableSet (c.ψ '' B) := (c.opens B sb op).measurableSet
  let a := ν (c.ψ '' B) / c.patch m B
  have af : a ≠ ∞ := ENNReal.div_ne_top (measure_ne_top ν _) pb
  have ap : 0 < a := ENNReal.div_pos pa fb
  let α := a.toNNReal
  have ac : (α : ℝ≥0∞) = a := ENNReal.coe_toNNReal af
  refine ⟨δ, hp, sb, α, ENNReal.toNNReal_pos (ne_of_gt ap) af, ac, ?_⟩
  intro ρ _ hr
  let R := Metric.ball (0 : V) ρ
  have sr : R ⊆ B := Metric.ball_subset_ball hr
  have opr : IsOpen R := Metric.isOpen_ball
  have mr := opr.measurableSet
  have mo := (c.opens R (sr.trans sb) opr).measurableSet
  have scale : (fun y => ((α * c.j y : ℝ≥0) : ℝ≥0∞)) =
      (α : ℝ≥0∞) • (fun y => (c.j y : ℝ≥0∞)) := by
    funext y
    exact ENNReal.coe_mul α (c.j y)
  apply Measure.ext
  intro Z mz
  let C := (c.ψ ⁻¹' Z) ∩ R
  have sc : C ⊆ B := fun _ hx => sr hx.2
  have mc : MeasurableSet C := (c.meas mz).inter mr
  have im : c.ψ '' C = Z ∩ (c.ψ '' R) := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨hx.1, x, hx.2, rfl⟩
    · rintro _ ⟨hz, x, hx, rfl⟩
      exact ⟨x, ⟨hz, hx⟩, rfl⟩
  have my : MeasurableSet (c.ψ '' C) := by rw [im]; exact mz.inter mo
  rw [Measure.map_apply c.meas mz, scale, withDensity_smul' _ _ ENNReal.coe_ne_top,
    Measure.coe_nnreal_smul, Measure.coe_nnreal_smul_apply,
    ← restrict_withDensity mr, Measure.restrict_apply (c.meas mz),
    Measure.restrict_apply mz, ← im, ac]
  exact c.proportion m ν sb sc op.measurableSet mc ma my pb fb

end Butson.SheetMeasure.LocalVolume.Chart
end
