module

public import BHT1DecodeFrame
public import BHT1HilbertSlice
public import Mathlib.Analysis.InnerProductSpace.Subspace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Instances.Matrix

import BHT1RepresentedChart
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

public section

/- The model is the flattening of the axes in the paired image.
   Its dimension is not a caller parameter. -/
namespace Butson.TensorScale.Micro

open scoped Matrix.Norms.Operator

variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] {G : Type*} [Group G]

/-- Euclidean model for the infinitesimal directions of the paired action. -/
abbrev Model (A : G →* Matrix J J ℂ) := ↥(hsAxes (pairAction A))

omit [Nonempty J] in
theorem model_finite (A : G →* Matrix J J ℂ) : FiniteDimensional ℝ (Model A) := by
  let : FiniteDimensional ℝ (EuclideanSpace ℂ ((J × J) × (J × J))) :=
    FiniteDimensional.trans ℝ ℂ _
  exact inferInstanceAs (FiniteDimensional ℝ (hsAxes (pairAction A)))

variable [TopologicalSpace G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

omit [Nonempty J] in
theorem model_frame (A : G →* Matrix J J ℂ)
    [MeasurableSpace (Model A)] [BorelSpace (Model A)]
    (ca : ∀ i j, Continuous fun x => A x i j)
    (ones : ∀ g, (A g).mulVec (fun _ => (1 : ℂ)) = fun _ => 1)
    (inj : Function.Injective A) :
    Nonempty (Local.Frame A (Model A)) := by
  let : FiniteDimensional ℝ (Model A) := model_finite A
  let : ProperSpace (Model A) := FiniteDimensional.proper ℝ _
  have cp : Continuous (pairAction A) := continuous_matrix (pair_continuous A ca)
  have ip := pair_faithful A ones inj
  obtain ⟨I,p,into,split,back,norm⟩ := hs_retract (pairAction A)
  obtain ⟨c,d⟩ := represented_chart (pairAction A) cp ip I p into split back
  exact decode_frame A ones c I d norm

end Butson.TensorScale.Micro
