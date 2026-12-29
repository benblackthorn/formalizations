module

public import BHT1HaarRanks
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Matrix.Diagonal
public import Mathlib.Data.Fintype.Prod

import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

public section

/- One and the same group element acts on the two tensor factors.
   No product of independent Haar groups, or determinant condition on
   the paired representation, is used. -/
namespace Butson.TensorScale

open MeasureTheory
open scoped ComplexConjugate

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

/-- Tensor an action with its complex conjugate at the same group element. -/
@[expose] noncomputable def pairAction (A : G →* Matrix ι ι ℂ) :
    G →* Matrix (ι × ι) (ι × ι) ℂ where
  toFun g := Matrix.kronecker (A g) ((A g).map (starRingEnd ℂ))
  map_one' := by
    rw [map_one A,Matrix.map_one _ (map_zero (starRingEnd ℂ)) (map_one (starRingEnd ℂ))]
    exact Matrix.one_kronecker_one
  map_mul' g h := by
    rw [map_mul A,Matrix.map_mul (f := starRingEnd ℂ)]
    exact Matrix.mul_kronecker_mul _ _ _ _

theorem pair_continuous [TopologicalSpace G] (A : G →* Matrix ι ι ℂ)
    (ca : ∀ i j, Continuous fun g => A g i j) :
    ∀ i j, Continuous fun g => pairAction A g i j := by
  rintro ⟨i,k⟩ ⟨j,l⟩
  change Continuous fun g => A g i j * conj (A g k l)
  exact (ca i j).mul (Complex.continuous_conj.comp (ca k l))

theorem pair_trace (A : G →* Matrix ι ι ℂ) (g : G) :
    traceValue (pairAction A) g = (mass (traceValue A g) : ℂ) := by
  have m : (mass (traceValue A g) : ℂ) = traceValue A g * conj (traceValue A g) := by
    simpa only [mass,Complex.normSq_eq_norm_sq] using (Complex.mul_conj (traceValue A g)).symm
  rw [m]
  change (Matrix.kronecker (A g) ((A g).map (starRingEnd ℂ))).trace /
      (Fintype.card (ι × ι) : ℂ) = _
  unfold Matrix.kronecker
  rw [Matrix.trace_kronecker,← AddMonoidHom.map_trace (starRingEnd ℂ) (A g),
    Fintype.card_prod,Nat.cast_mul,traceValue,map_div₀,Complex.conj_natCast,div_mul_div_comm]

variable [TopologicalSpace G] [CompactSpace G] [T2Space G] [MeasurableSpace G]
  [OpensMeasurableSpace G] [MeasurableMul G] (μ : Measure G)
  [IsProbabilityMeasure μ] [Measure.IsMulLeftInvariant μ]
  (A : G →* Matrix ι ι ℂ) (ca : ∀ i j, Continuous fun g => A g i j)

include ca in
omit [T2Space G] in
theorem paired_rank : paired μ (traceValue A) = normalizedRank (pairAction A) := by
  funext r
  apply Complex.ofReal_injective
  have read : (∫ g, ((mass (traceValue A g) ^ r : ℝ) : ℂ) ∂μ) =
      (paired μ (traceValue A) r : ℂ) := integral_ofReal
  rw [← read,← rank_integral μ (pairAction A) (pair_continuous A ca)]
  simp only [pair_trace,Complex.ofReal_pow]

include μ ca in
theorem ordinary_from_diagonal {K a b : ℝ} (bound : ∀ g, PhaseBound K (traceValue A g))
    (p : Law a (normalizedRank (pairAction A)) b) :
    Law a (normalizedRank A) (2^a * b) := by
  apply rank_from_paired μ A ca bound
  rw [paired_rank μ A ca]
  exact p

end Butson.TensorScale
