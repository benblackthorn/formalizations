module

public import BHC5RectifySlope
public import BHC5LocalJacobian
public import Mathlib.Topology.Maps.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import BHC5PatchExtension
import Mathlib.Analysis.Calculus.FDeriv.Congr

public section

/-! Transport the rectified ambient graph to an embedded group, keeping
the actual coordinate map and every left translation. The measurable
extension never changes a coordinate or density on the open patch. -/

noncomputable section
open Filter Set
open scoped Topology NNReal
namespace Butson.SheetMeasure.LocalVolume.Slice

variable {V R G : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] [CompleteSpace V]
  [NormedRing R] [NormedAlgebra ℝ R] [FiniteDimensional ℝ R]
  {K : Set R} (s : Slice V R K)
  [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]

theorem chart (i : G →* R) (hi : Topology.IsEmbedding i) (range : Set.range i = K) :
    ∃ c : Chart V G, HasFDerivAt (fun x => i (c.ψ x)) s.I 0 ∧
      (∀ x ∈ c.U, 0 < c.j x) ∧ ∀ g : G, c.φ g = s.coord (i g) := by
  classical
  obtain ⟨c⟩ := s.graph
  have repr (x : V) : ∃ g : G, i g = c.B x := by
    change c.B x ∈ Set.range i
    rw [range]
    exact c.lands x
  let raw : V → G := fun x => Classical.choose (repr x)
  have ir : i ∘ raw = c.B := funext fun x => Classical.choose_spec (repr x)
  have cr : ∀ x ∈ c.U, ContinuousAt raw x := by
    intro x hx
    rw [hi.isInducing.continuousAt_iff, ir]
    exact (c.derivative hx).continuousAt
  let ψ : V → G := fun x => raw (c.trim x)
  let φ : G → V := fun g => s.coord (i g)
  have eq (x : V) (hx : x ∈ c.U) : i (ψ x) = c.B x := by
    change (i ∘ raw) (c.trim x) = c.B x
    rw [ir, c.trim_eq hx]
  have left (x : V) (hx : x ∈ c.U) : φ (ψ x) = x := by
    change s.coord (i (ψ x)) = x
    rw [eq x hx, c.left x hx]
  have base : ψ 0 = 1 := by
    apply hi.injective
    rw [eq 0 c.zero, c.base, map_one]
  have opens : ∀ B ⊆ c.U, IsOpen B → IsOpen (ψ '' B) := by
    intro B sub op
    have image : ψ '' B = i ⁻¹' c.O ∩ φ ⁻¹' B := by
      ext g
      constructor
      · rintro ⟨x, hx, rfl⟩
        change i (ψ x) ∈ c.O ∧ φ (ψ x) ∈ B
        rw [eq x (sub hx), left x (sub hx)]
        exact ⟨c.inside x (sub hx), hx⟩
      · intro hg
        have hk : i g ∈ K := by rw [← range]; exact ⟨g, rfl⟩
        refine ⟨φ g, hg.2, hi.injective ?_⟩
        rw [eq _ (sub hg.2)]
        exact c.unique _ hg.1 hk
    rw [image]
    exact (c.opO.preimage hi.continuous).inter
      (op.preimage (s.continuous_coord.comp hi.continuous))
  let D := fun (g : G) (x : V) =>
    (s.L (i g * c.B x)).comp (Ring.inverse (s.L (c.B x)))
  let j := fun x => c.volumeFactor (c.trim x)
  have defined (x : V) (hx : x ∈ c.U) : (j x : ℝ) = |(D (ψ x)⁻¹ x).det| := by
    have prod : i ((ψ x)⁻¹) * c.B x = 1 := by
      rw [← eq x hx, ← map_mul, inv_mul_cancel, map_one]
    have d : D (ψ x)⁻¹ x = Ring.inverse (s.L (c.B x)) := by
      dsimp only [D]
      rw [prod, s.L_one]; rfl
    dsimp only [j]
    rw [c.trim_eq hx, d]; rfl
  have vol : ∀ x ∈ c.U, ContinuousAt c.volumeFactor x :=
    fun _ hx => c.volume_cont hx
  let chart : Chart V G :=
    { U := c.U
      op := c.op
      zero := c.zero
      ψ := ψ
      φ := φ
      base := base
      left := left
      meas := c.measurable_trim raw cr
      cont := fun x hx => (cr _ (c.trim_inside x)).comp (c.trim_cont hx)
      opens := opens
      D := D
      diff := by
        intro g x hx _
        refine (c.move (i g) hx).congr_of_eventuallyEq ?_
        filter_upwards [c.op.mem_nhds hx] with y hy
        change s.coord (i (g * ψ y)) = s.coord (i g * c.B y)
        rw [map_mul, eq y hy]
      j := j
      defined := defined
      mj := c.measurable_trim c.volumeFactor vol
      cj := (vol _ (c.trim_inside 0)).comp (c.trim_cont c.zero) }
  refine ⟨chart, ?_, ?_, fun _ => rfl⟩
  · refine c.derivative_zero.congr_of_eventuallyEq ?_
    filter_upwards [c.op.mem_nhds c.zero] with x hx
    exact eq x hx
  · intro x hx
    change 0 < c.volumeFactor (c.trim x)
    rw [c.trim_eq (show x ∈ c.U from hx)]
    exact c.volume_pos hx

end Butson.SheetMeasure.LocalVolume.Slice
end
