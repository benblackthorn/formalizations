module

public import BHT1FramedRate
public import BHT1ClaimCoefficients
public import Mathlib.Algebra.Star.Unitary
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Topology.Algebra.Group.Subgroup
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import BHT1FiniteDet
import Mathlib.MeasureTheory.Measure.OpenPos

public section

/- Two normalized measures, one actual inclusion. The ordinary branch
   reuses the paired laws and does not require a new local chart. -/
namespace Butson.TensorScale.Local

open MeasureTheory

variable {G ι : Type*} [Group G] [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [MeasurableMul₂ G] [MeasurableMul G] [MeasurableInv G]
  (C : Subgroup G) [CompactSpace C] [BorelSpace C]
  [MeasurableMul₂ C] [MeasurableMul C] [MeasurableInv C]
  (μC : Measure C) [IsProbabilityMeasure μC] [Measure.IsMulLeftInvariant μC]
  (μG : Measure G) [IsProbabilityMeasure μG] [Measure.IsMulLeftInvariant μG]
  {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [ProperSpace V] [MeasurableSpace V] [BorelSpace V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W] [ProperSpace W] [MeasurableSpace W] [BorelSpace W]

include μC μG in
theorem both_rates (A : G →* Matrix ι ι ℂ) (ca : ∀ i j, Continuous fun x => A x i j)
    (unit : ∀ x, A x ∈ unitary (Matrix ι ι ℂ))
    (fixed : ∃ v : ι → ℂ, v ≠ 0 ∧ ∀ x, (A x).mulVec v = v)
    (faithful : Function.Injective A)
    (FC : Frame (A.comp C.subtype) V) (FG : Frame A W)
    {n : ℕ} (hn : 2 ≤ n) (card : Fintype.card ι = n^2) :
    let c := Module.finrank ℝ V
    let g := Module.finrank ℝ W
    ∃ b : ℝ, 0 < b ∧
      Family (n^2) c g (ranks (pairAction (A.comp C.subtype))) (ranks (pairAction A)) b ∧
      ((Set.range fun x => (A x).det).Finite →
        Family n c g (ranks (A.comp C.subtype)) (ranks A) ((2 : ℝ)^delta c g * b)) := by
  let : Measure.IsOpenPosMeasure μC :=
    isOpenPosMeasure_of_mulLeftInvariant_of_compact Set.univ isCompact_univ (by simp)
  let : Measure.IsOpenPosMeasure μG :=
    isOpenPosMeasure_of_mulLeftInvariant_of_compact Set.univ isCompact_univ (by simp)
  have small : ∀ i j, Continuous fun x : C => (A.comp C.subtype) x i j :=
    fun i j => (ca i j).comp continuous_subtypeVal
  have fixC : ∃ v : ι → ℂ, v ≠ 0 ∧ ∀ x : C, ((A.comp C.subtype) x).mulVec v = v := by
    obtain ⟨v,hv,keep⟩ := fixed
    exact ⟨v,hv,fun x => keep x.val⟩
  obtain ⟨a,ha,p⟩ := paired_rate μC FC small (fun x => unit x.val) fixC
    (fun _ _ h => Subtype.ext (faithful h))
  obtain ⟨z,hz,t⟩ := paired_rate μG FG ca unit fixed faithful
  have hd : Fintype.card (ι × ι) = (n^2)^2 := by rw [Fintype.card_prod,card]; ring
  have hn' : 2 ≤ n^2 := by nlinarith
  refine ⟨z/a,div_pos hz ha,?_,fun finite => ?_⟩
  · exact family (c := Module.finrank ℝ V) (g := Module.finrank ℝ W)
      (X := ranks (pairAction (A.comp C.subtype))) (Y := ranks (pairAction A))
      hn' hd ha hz p t
  · exact (finite_coefficients (C := C) (μC := μC) (μG := μG)
      (A := A) (ca := ca) (c := Module.finrank ℝ V) (g := Module.finrank ℝ W)
      hn card unit fixed finite ha hz p t).2

end Butson.TensorScale.Local
