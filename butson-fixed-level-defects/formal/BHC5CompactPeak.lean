module

public import BHC5HaarPieces
public import BHC5OrdinaryLaw
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.Topology.Algebra.Monoid
public import Mathlib.Topology.Constructions.SumProd
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Separation.Basic

public section

/-! Normalized seed trace on a compact lift. Strict inequality is needed
on the actual projection away from the identity, not on all of D. The
compact exceptional set uses the vertical kernel, not just t ≠ 1. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace Butson.SheetMeasure

variable {D P : Type*} [Group D] [Group P] [TopologicalSpace D]
  {L : Subgroup (D × P)} {a : D → ℂ}

theorem compact_gap [TopologicalSpace P] [T2Space P] [Finite P] [CompactSpace L]
    (ca : Continuous a) (strict : ∀ x : L, x.1.1 ≠ 1 → ‖a x.1.1‖ < 1) :
    ∃ η : ℝ, 0 ≤ η ∧ η < 1 ∧ ∀ x : L, (x.1.1, (1 : P)) ∉ L → ‖a x.1.1‖ ≤ η := by
  let bad : Set P := {t | t ∉ vertical L}
  let events : Set L := (fun x : L => x.1.2) ⁻¹' bad
  have inc : Continuous (fun x : L => x.1) := continuous_subtypeVal
  have closed : IsClosed bad := (Set.finite_univ.subset (Set.subset_univ bad)).isClosed
  have ready : IsCompact events := (IsClosed.preimage inc.snd closed).isCompact
  have away_iff (x : L) : x ∈ events ↔ (x.1.1, (1 : P)) ∉ L :=
    not_congr (projected_iff x).symm
  by_cases hit : events.Nonempty
  · have score : Continuous (fun x : L => ‖a x.1.1‖) := (ca.comp inc.fst).norm
    obtain ⟨y, hy, hm⟩ := ready.exists_isMaxOn hit score.continuousOn
    have ne : y.1.1 ≠ 1 := by
      intro eq
      apply (away_iff y).mp hy
      rw [eq]
      exact L.one_mem
    exact ⟨‖a y.1.1‖, norm_nonneg _, strict y ne,
      fun x hx => (isMaxOn_iff.mp hm) x ((away_iff x).mpr hx)⟩
  · exact ⟨0, le_rfl, zero_lt_one, fun x hx =>
      (hit ⟨x, (away_iff x).mpr hx⟩).elim⟩

variable [MeasurableSpace D] [OpensMeasurableSpace D] [MeasurableSpace P]
  {μ : Measure L} {ν : Measure D} [IsProbabilityMeasure μ]

/-- No bound outside the projection is required, even for integrability. -/
theorem Sheets.seed_integrable (s : Sheets L μ ν) (ca : Continuous a)
    (unit : ∀ x : L, ‖a x.1.1‖ ≤ 1) (r : ℕ) :
    Integrable (seedPower a r) ν := by
  have hs : Continuous (seedPower a r) := (continuous_pow r).comp ca
  rw [← s.image]
  apply (integrable_map_measure hs.aestronglyMeasurable s.proj.aemeasurable).mpr
  refine (integrable_const (μ := μ) (1 : ℝ)).mono'
    (hs.measurable.comp s.proj).aestronglyMeasurable (Eventually.of_forall ?_)
  intro x
  change ‖(a x.1.1) ^ r‖ ≤ (1 : ℝ)
  rw [Complex.norm_pow]
  exact (pow_le_pow_left₀ (norm_nonneg _) (unit x) r).trans (one_pow r).le

/-- Constructor for ordinary_law, once the physical moment identities and
the positive signed seed equivalent are provided. No group independence. -/
theorem Sheets.ordinary_of_peak [TopologicalSpace P] [T2Space P] [Fintype P]
    [CompactSpace L] [MeasurableMul L] [Measure.IsMulLeftInvariant μ]
    {τ : P → ℂ} {q d : ℕ} {S F : ℕ → ℝ} {A : ℝ} (s : Sheets L μ ν)
    (ca : Continuous a) (at_one : a 1 = 1)
    (strict : ∀ x : L, x.1.1 ≠ 1 → ‖a x.1.1‖ < 1)
    (lifted : ∀ r, algebraMap ℝ ℂ (F r / peak q r) = average μ (paired L a τ r))
    (seed : ∀ r, algebraMap ℝ ℂ (S r) = average ν (seedPower a r))
    (limit : Tendsto (fun r => weight d r * S r) atTop (𝓝 A)) (positive : 0 < A) :
    Ordinary L a τ (average μ) (average ν) q d S F A := by
  have unit (x : L) : ‖a x.1.1‖ ≤ 1 := by
    by_cases h : x.1.1 = 1
    · simp only [h, at_one, norm_one, le_refl]
    · exact (strict x h).le
  exact ⟨s.pieces τ (s.seed_integrable ca unit), unit,
    compact_gap ca strict, lifted, seed, limit, positive⟩

end Butson.SheetMeasure
end
