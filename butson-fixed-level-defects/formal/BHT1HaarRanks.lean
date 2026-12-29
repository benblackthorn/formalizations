module

public import BHT1ScaleTransfer
public import BHC5OrdinaryTrace
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.GroupWithZero

public section

/- Generic physical representation, not the order-ten seed profile.
   Its denominator is the cardinality of the actual representation index. -/
namespace Butson.TensorScale

open MeasureTheory
open Butson.SheetMeasure.Moments (ordinary ordinary_trace)

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

/-- Character of the representation divided by its degree. -/
@[expose] noncomputable def traceValue (A : G →* Matrix ι ι ℂ) (g : G) : ℂ :=
  (A g).trace / (Fintype.card ι : ℂ)

/-- Fraction of the tensor space fixed by the ordinary action. -/
@[expose] noncomputable def normalizedRank (A : G →* Matrix ι ι ℂ) (r : ℕ) : ℝ :=
  (ordinary A r : ℝ) / (Fintype.card ι : ℝ)^r

variable [TopologicalSpace G] [CompactSpace G] [T2Space G] [MeasurableSpace G]
  [OpensMeasurableSpace G] [MeasurableMul G] (μ : Measure G)
  [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
  (A : G →* Matrix ι ι ℂ) (ca : ∀ i j, Continuous fun g => A g i j)

omit [CompactSpace G] [T2Space G] [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G] in
theorem trace_continuous (h : ∀ i j, Continuous fun g => A g i j) :
    Continuous (traceValue A) := by
  have c : Continuous fun g => A g := continuous_matrix h
  exact c.matrix_trace.div_const _

include ca in
omit [T2Space G] in
theorem rank_integral (r : ℕ) :
    (∫ g, traceValue A g ^ r ∂μ) = (normalizedRank A r : ℂ) := by
  have tr := ordinary_trace μ A ca r
  rw [Butson.SheetMeasure.average_eq_integral] at tr
  unfold normalizedRank
  rw [Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast,
    Complex.ofReal_natCast,tr]
  simp only [traceValue,div_pow,integral_div]

include ca in
theorem signed_rank : signed μ (traceValue A) = normalizedRank A := by
  funext r
  have c : Continuous fun g => traceValue A g ^ r :=
    (continuous_pow r).comp (trace_continuous A ca)
  have i : Integrable (fun g => traceValue A g ^ r) μ :=
    integrableOn_univ.mp (ContinuousOn.integrableOn_compact isCompact_univ c.continuousOn)
  have read : signed μ (traceValue A) r = (∫ g, traceValue A g ^ r ∂μ).re :=
    integral_re i
  rw [rank_integral μ A ca r,Complex.ofReal_re] at read
  exact read

include ca in
theorem rank_from_paired {K a b : ℝ} (bound : ∀ g, PhaseBound K (traceValue A g))
    (p : Law a (paired μ (traceValue A)) b) :
    Law a (normalizedRank A) (2^a * b) := by
  rw [← signed_rank μ A ca]
  exact signed_of_paired μ (traceValue A) (trace_continuous A ca) bound p

end Butson.TensorScale
