module

public import BHC5PairedEntry
public import BHC5GaugeLimit
public import BHC5TracePeak

public section

/-! The two signed moment equations for the finite-dimensional fixed
spaces. Neither absolute values nor independently chosen Galois letters
enter. Identification with the printed real/rational defects is separate. -/

noncomputable section
open BHP3Rect MeasureTheory
namespace Butson.SheetMeasure.Moments

theorem normalize {H ι : Type*} [Group H] [TopologicalSpace H] [CompactSpace H]
    [MeasurableSpace H] [OpensMeasurableSpace H] [MeasurableMul H]
    [Fintype ι] [DecidableEq ι] (ν : Measure H) [IsProbabilityMeasure ν]
    [Measure.IsMulLeftInvariant ν] (A : H →* Matrix ι ι ℂ)
    (ca : ∀ i j, Continuous fun h => A h i j) (r : ℕ) :
    algebraMap ℝ ℂ ((ordinary A r : ℝ) / (Fintype.card ι : ℝ) ^ r) =
      average ν (fun h => meanTrace (A h) ^ r) := by
  simp only [map_div₀, map_pow, map_natCast]
  rw [ordinary_trace ν A ca r]
  simp only [average_eq_integral, meanTrace, div_pow, integral_div]

theorem site_card : Fintype.card Site = 100 := by
  change Fintype.card ((Bool × ZMod 5) × (Bool × ZMod 5)) = 100
  norm_num [Fintype.card_prod, ZMod.card]

variable {D P : Type*} [Group D] [Group P]
    [TopologicalSpace D] [TopologicalSpace P] [MeasurableSpace D] [MeasurableSpace P]

/-- Use the actual included seed group's probability, not Haar on D. -/
theorem seed_moment (H : Subgroup D) [CompactSpace H] [OpensMeasurableSpace H]
    [MeasurableMul H] (ν : Measure H) [IsProbabilityMeasure ν]
    [Measure.IsMulLeftInvariant ν] (A : D →* Matrix Site Site ℂ)
    (ca : ∀ i j, Continuous fun g => A g i j)
    (ma : Measurable fun g => meanTrace (A g)) (r : ℕ) :
    algebraMap ℝ ℂ ((ordinary (A.comp H.subtype) r : ℝ) / (100 : ℝ) ^ r) =
      average (Measure.map (fun h : H => (h : D)) ν)
        (seedPower (fun g => meanTrace (A g)) r) := by
  have cm : ∀ i j, Continuous fun h : H => (A.comp H.subtype) h i j :=
    fun i j => (ca i j).comp continuous_subtypeVal
  have meas : Measurable (seedPower (fun g => meanTrace (A g)) r) := ma.pow_const r
  have cast : (Fintype.card Site : ℝ) = 100 := by rw [site_card]; norm_num
  rw [← cast, normalize ν (A.comp H.subtype) cm r]
  simp only [average_eq_integral]
  have mi : Measurable (fun h : H => (h : D)) := measurable_subtypeVal
  rw [integral_map mi.aemeasurable meas.aestronglyMeasurable]
  rfl

theorem lifted_moment (L : Subgroup (D × P)) [CompactSpace L]
    [OpensMeasurableSpace L] [MeasurableMul L] (μ : Measure L)
    [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
    {q : ℕ} [NeZero q] (A : D →* Matrix Site Site ℂ)
    (W : P →* Matrix (Partial.Sites q) (Partial.Sites q) ℂ)
    (ca : ∀ i j, Continuous fun g => A g i j)
    (cw : ∀ i j, Continuous fun t => W t i j) (r : ℕ) :
    algebraMap ℝ ℂ ((ordinary (onLift L A W) r : ℝ) / peak q r) =
      average μ (paired L (fun g => meanTrace (A g)) (fun t => meanTrace (W t)) r) := by
  have scale : peak q r = (Fintype.card (Site × Partial.Sites q) : ℝ) ^ r := by
    unfold peak
    rw [pow_mul, Fintype.card_prod, site_card]
    change ((10 * (q : ℝ)) ^ 2) ^ r = ((100 * Fintype.card (ZMod q × ZMod q) : ℕ) : ℝ) ^ r
    rw [Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_mul]
    norm_num
    ring
  rw [scale, normalize μ (onLift L A W) (lift_continuous L A W ca cw) r]
  apply congrArg (average μ)
  funext x
  change ((productAction A W x.1).trace / (Fintype.card (Site × Partial.Sites q) : ℂ)) ^ r =
    (meanTrace (A x.1.1) * meanTrace (W x.1.2)) ^ r
  rw [product_trace, Fintype.card_prod, Nat.cast_mul]
  simp only [meanTrace, div_mul_div_comm]

end Butson.SheetMeasure.Moments
end
