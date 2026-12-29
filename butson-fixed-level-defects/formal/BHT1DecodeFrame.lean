module

public import BHT1FramedRate
public import Mathlib.Topology.Instances.Matrix

import BHT1PairedRead
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

public section

/- The paired matrices give a faithful view of the SAME physical group.
   Read the original inclusion and its entry slopes back by a row sum. -/
namespace Butson.TensorScale.Micro

open Butson.SheetMeasure
open Local (read_row paired_diff pairedJet Frame)

variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
  {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
local notation "PM" => Matrix (J × J) (J × J) ℂ

omit [Nonempty J] [TopologicalSpace G] [MeasurableSpace G] in
theorem pair_faithful (A : G →* Matrix J J ℂ)
    (ones : ∀ g, (A g).mulVec (fun _ => (1 : ℂ)) = fun _ => 1)
    (ha : Function.Injective A) : Function.Injective (pairAction A) := by
  intro g k same
  apply ha
  apply Matrix.ext
  intro i j
  rw [← read_row A ones g i j i,← read_row A ones k i j i,same]

/-- Evaluate a function at a fixed point as an additive map. -/
private def sample (x : V) : (V → ℂ) →+ ℂ where
  toFun f := f x
  map_zero' := rfl
  map_add' _ _ := rfl

omit [Nonempty J] in
theorem decode_frame (A : G →* Matrix J J ℂ)
    (ones : ∀ g, (A g).mulVec (fun _ => (1 : ℂ)) = fun _ => 1)
    (c : LocalVolume.Chart V G) (I : V →L[ℝ] PM)
    (d : HasFDerivAt (fun x => pairAction A (c.ψ x)) I 0)
    (energyI : ∀ v, energy (I v) = ‖v‖^2) : Nonempty (Frame A V) := by
  let : FiniteDimensional ℝ PM := FiniteDimensional.trans ℝ ℂ PM
  let cell (i j : J × J) : PM →ₗ[ℝ] ℂ :=
    { toFun := fun Z => Z i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Y (i j : J × J) := (LinearMap.toContinuousLinearMap (cell i j)).comp I
  have dY (i j : J × J) :
      HasFDerivAt (fun x => pairAction A (c.ψ x) i j) (Y i j) 0 :=
    (LinearMap.toContinuousLinearMap (cell i j)).hasFDerivAt.comp (0 : V) d
  let X (i j : J) := ∑ l, Y (i,i) (j,l)
  have dX (i j : J) : HasFDerivAt (fun x => A (c.ψ x) i j) (X i j) 0 := by
    let f (l : J) (x : V) := pairAction A (c.ψ x) (i,i) (j,l)
    have e : (∑ l, f l) = fun x => A (c.ψ x) i j := by
      funext x
      change sample x (∑ l, f l) = A (c.ψ x) i j
      rw [map_sum]
      exact read_row A ones (c.ψ x) i j i
    rw [← e]
    exact HasFDerivAt.sum (u := Finset.univ) (A := f)
      (A' := fun l => Y (i,i) (j,l)) (x := 0) (fun l _ => dY (i,i) (j,l))
  have jets : pairedJet X = Y := funext fun i => funext fun j =>
    (paired_diff A c.ψ c.base X dX i j).unique (dY i j)
  refine ⟨⟨c,X,dX,fun v => ?_⟩⟩
  rw [jets]
  exact energyI v

end Butson.TensorScale.Micro
