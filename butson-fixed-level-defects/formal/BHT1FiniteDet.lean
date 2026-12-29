module

public import BHT1ClaimCoefficients
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import BHT1UnitaryBound
import BHT1FinitePower

public section

/- No second chart and no caller-supplied phase inequality. The two
   positive paired laws are still inputs on the same representation. -/
namespace Butson.TensorScale

open MeasureTheory

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]

theorem finite_envelope (A : G →* Matrix ι ι ℂ)
    (unit : ∀ x, A x ∈ unitary (Matrix ι ι ℂ))
    (fixed : ∃ v : ι → ℂ, v ≠ 0 ∧ ∀ x, (A x).mulVec v = v)
    (finite : (Set.range fun x => (A x).det).Finite) :
    ∃ K : ℝ, ∀ x, PhaseBound K (traceValue A x) := by
  obtain ⟨m,hm,order⟩ := det_power A finite
  obtain ⟨v,nv,hv⟩ := fixed
  exact ⟨phaseConstant (Fintype.card ι) m,
    fun x => phase_of_unitary (A x) (unit x) ⟨v,nv,hv x⟩ hm (order x)⟩

variable [TopologicalSpace G] [CompactSpace G] [T2Space G]
  [MeasurableSpace G] [OpensMeasurableSpace G] [MeasurableMul G]
  (C : Subgroup G) [CompactSpace C] [OpensMeasurableSpace C] [MeasurableMul C]
  (μC : Measure C) [IsProbabilityMeasure μC] [Measure.IsMulLeftInvariant μC]
  (μG : Measure G) [IsProbabilityMeasure μG] [Measure.IsMulLeftInvariant μG]
  (A : G →* Matrix ι ι ℂ) (ca : ∀ i j, Continuous fun x => A x i j)

include μC μG ca in
theorem finite_coefficients {n c g : ℕ} (hn : 2 ≤ n) (card : Fintype.card ι = n^2)
    (unit : ∀ x, A x ∈ unitary (Matrix ι ι ℂ))
    (fixed : ∃ v : ι → ℂ, v ≠ 0 ∧ ∀ x, (A x).mulVec v = v)
    (finite : (Set.range fun x => (A x).det).Finite)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (p : Law (half c) (normalizedRank (pairAction (A.comp C.subtype))) a)
    (q : Law (half g) (normalizedRank (pairAction A)) b) :
    Family (n^2) c g (ranks (pairAction (A.comp C.subtype))) (ranks (pairAction A)) (b/a) ∧
    Family n c g (ranks (A.comp C.subtype)) (ranks A) ((2 : ℝ)^delta c g * (b/a)) := by
  obtain ⟨K,h⟩ := finite_envelope A unit fixed finite
  exact coefficients (C := C) (μC := μC) (μG := μG) (A := A) (ca := ca)
    hn card ha hb (K := K) h p q

end Butson.TensorScale
