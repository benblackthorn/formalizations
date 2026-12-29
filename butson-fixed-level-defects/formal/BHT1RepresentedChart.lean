module

public import BHT1GenericAmbient
public import BHC5RectifySlope
public import BHC5LocalJacobian
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import BHC5GraphChart
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Maps.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

public section

/- Ambient.reach gives a neighborhood in the represented group whose points
   have preimages in the specified parameter neighborhood. -/
namespace Butson.TensorScale.Micro

open Filter
open scoped Topology Matrix.Norms.Operator
open Butson.SheetMeasure.LocalVolume

variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
  {G : Type*} [Group G] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "MX" => Matrix J J ℂ

omit [Nonempty J] in
theorem Ambient.reach {H : G →* MX} (P : Ambient H)
    (I : V →L[ℝ] MX) (p : MX →L[ℝ] V)
    (back : ∀ x ∈ axes H, I (p x) = x)
    (A : Set V) (hA : A ∈ 𝓝 (0 : V)) :
    ∀ᶠ z in 𝓝 (1 : MX), z ∈ carrier H → ∃ v ∈ A, P.param (I v) = z := by
  have near : Tendsto P.coord (𝓝 (1 : MX)) (𝓝 0) := by
    simpa only [P.one] using P.dcoord.continuousAt.tendsto
  have small : Tendsto p (𝓝 (0 : MX)) (𝓝 0) := by
    simpa only [map_zero] using p.continuous.tendsto 0
  have hits : ∀ᶠ z in 𝓝 (1 : MX), p (P.coord z) ∈ A :=
    (small.comp near).eventually (show ∀ᶠ v in 𝓝 (0 : V), v ∈ A from hA)
  filter_upwards [P.detect,P.right,hits] with z test right ok
  intro member
  refine ⟨p (P.coord z),ok,?_⟩
  rw [back _ (test.mpr member),right]

omit [Nonempty J] in
theorem represented_slice (H : G →* MX) (hc : IsClosed (carrier H))
    (I : V →L[ℝ] MX) (p : MX →L[ℝ] V)
    (into : ∀ x, I x ∈ axes H) (split : ∀ x, p (I x) = x)
    (back : ∀ x ∈ axes H, I (p x) = x) :
    ∃ s : Slice V MX (carrier H), s.I = I := by
  obtain ⟨P⟩ := ambient_exists H hc
  have df : HasStrictFDerivAt P.param (ContinuousLinearMap.id ℝ MX) (I 0) := by
    rw [map_zero]
    exact P.dparam
  have slope : HasStrictFDerivAt (fun x => P.param (I x)) I 0 := by
    simpa only [ContinuousLinearMap.id_comp,Function.comp_def] using
      HasStrictFDerivAt.comp (0 : V) df I.hasStrictFDerivAt
  exact ⟨⟨mul_mem H,I,p,split,fun x => P.param (I x),by rw [map_zero,P.zero],
    slope,fun x => P.lands _ (into x),P.reach I p back⟩,rfl⟩

variable [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G] [CompactSpace G]
  [FiniteDimensional ℝ V] [CompleteSpace V] [MeasurableSpace V] [BorelSpace V]

omit [Nonempty J] in
theorem represented_chart (H : G →* MX) (cont : Continuous H) (inj : Function.Injective H)
    (I : V →L[ℝ] MX) (p : MX →L[ℝ] V)
    (into : ∀ x, I x ∈ axes H) (split : ∀ x, p (I x) = x)
    (back : ∀ x ∈ axes H, I (p x) = x) :
    ∃ c : Chart V G, HasFDerivAt (fun x => H (c.ψ x)) I 0 := by
  let : FiniteDimensional ℝ MX := FiniteDimensional.trans ℝ ℂ MX
  have hc : IsClosed (carrier H) := (isCompact_range cont).isClosed
  obtain ⟨s,hs⟩ := represented_slice H hc I p into split back
  obtain ⟨c,d,_,_⟩ := s.chart H (cont.isClosedEmbedding inj).isEmbedding rfl
  rw [hs] at d
  exact ⟨c,d⟩

end Butson.TensorScale.Micro
