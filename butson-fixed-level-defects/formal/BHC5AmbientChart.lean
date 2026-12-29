module

public import BHC5NormalizedChart
public import BHC5ChartPush
public import BHC5HaarPieces
public import BHC5TracePeak
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.Restrict

public section

/-! Only the compact seed subgroup carries this Haar probability.
The ambient open neighbourhood is not asserted to be its chart image.
Its pullback by the compact embedding is exactly that image. -/

noncomputable section
open MeasureTheory Set
open scoped NNReal ENNReal
namespace Butson.SheetMeasure.LocalVolume

variable {G D : Type*} [Group G] [Group D] [TopologicalSpace G] [CompactSpace G]
    [TopologicalSpace D] [T2Space D] [MeasurableSpace G] [MeasurableSpace D]
    [OpensMeasurableSpace D]

theorem ambient_patch (i : G →* D) (ci : Continuous i) (inj : Function.Injective i)
    (mi : Measurable i) (ν : Measure G) {O : Set G} (op : IsOpen O) (one : 1 ∈ O) :
    ∃ Ω : Set D, IsOpen Ω ∧ 1 ∈ Ω ∧ i ⁻¹' Ω = O ∧
      Measure.map i (ν.restrict O) = (Measure.map i ν).restrict Ω := by
  let Ω := (i '' Oᶜ)ᶜ
  have m : IsOpen Ω := (op.isClosed_compl.isCompact.image ci).isClosed.isOpen_compl
  have same : i ⁻¹' Ω = O := by
    ext x
    change (i x ∉ i '' Oᶜ) ↔ x ∈ O
    constructor
    · intro h
      by_contra hx
      exact h ⟨x, hx, rfl⟩
    · rintro hx ⟨y, hy, e⟩
      exact hy ((inj e).symm ▸ hx)
  have inside : i 1 ∈ Ω := show (1 : G) ∈ i ⁻¹' Ω by rw [same]; exact one
  rw [map_one] at inside
  refine ⟨Ω, m, inside, same, ?_⟩
  apply Measure.ext
  intro Z mz
  rw [Measure.map_apply mi mz, Measure.restrict_apply (mi mz), Measure.restrict_apply mz,
    Measure.map_apply mi (mz.inter m.measurableSet), Set.preimage_inter, same]

namespace Chart
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [ProperSpace V] [MeasurableSpace V] [BorelSpace V]
    [OpensMeasurableSpace G] [ContinuousMul G] [MeasurableMul₂ G]
    [MeasurableMul G] [MeasurableInv G] {ι : Type*} [Fintype ι]
    (c : Chart V G) (ν : Measure G) [IsProbabilityMeasure ν]
    [Measure.IsMulLeftInvariant ν] [Measure.IsOpenPosMeasure ν]

/-- This is the signed chart argument of Sheets.seed_equivalent, together
with its three density conditions. There is no chart push premise. -/
theorem signed (i : G →* D) (ci : Continuous i) (inj : Function.Injective i)
    (mi : Measurable i) {a : D → ℂ} (ma : Measurable a)
    (U : V → Matrix ι ι ℂ) (trace : ∀ y ∈ c.U, a (i (c.ψ y)) = meanTrace (U y)) :
    ∃ J : V → ℝ, Measurable J ∧ ContinuousAt J 0 ∧ 0 < J 0 ∧
    ∃ θ : ℝ, 0 < θ ∧ ∀ ρ : ℝ, 0 < ρ → ρ ≤ θ →
      ∃ Ω : Set D, IsOpen Ω ∧ 1 ∈ Ω ∧ ∀ r : ℕ,
        average (Measure.map i ν) (Ω.indicator (seedPower a r)) =
          ∫ y : V, chartDensity U J ρ r y := by
  obtain ⟨δ, hp, sub, α, ap, _, push⟩ := c.normalized (volume : Measure V) ν
  let d : V → ℝ≥0 := fun x => α * c.j x
  have md : Measurable d := measurable_const.mul c.mj
  have cd : ContinuousAt d 0 := continuousAt_const.mul c.cj
  have cast : Continuous (fun r : ℝ≥0 => (r : ℝ)) := NNReal.continuous_coe
  have pos : 0 < (d 0 : ℝ) := by
    have h : 0 < d 0 := by dsimp only [d]; rw [c.jac_zero, mul_one]; exact ap
    exact h
  refine ⟨fun x => (d x : ℝ), cast.measurable.comp md,
    cast.continuousAt.comp cd, pos, δ, hp, ?_⟩
  intro ρ hr hρ
  have sb : Metric.ball (0 : V) ρ ⊆ c.U := (Metric.ball_subset_ball hρ).trans sub
  have op := c.opens _ sb Metric.isOpen_ball
  have one : 1 ∈ c.ψ '' Metric.ball 0 ρ := ⟨0, Metric.mem_ball_self hr, c.base⟩
  obtain ⟨Ω, mo, h1, _, link⟩ := ambient_patch i ci inj mi ν op one
  refine ⟨Ω, mo, h1, ?_⟩
  refine chart_pushforward ma U md (mi.comp c.meas) (ρ := ρ) mo.measurableSet ?_ ?_
  · exact fun y hy => trace y (sb hy)
  · rw [← Measure.map_map mi c.meas]
    exact (congrArg (Measure.map i) (push ρ hr hρ)).trans link

end Chart
end Butson.SheetMeasure.LocalVolume
end
