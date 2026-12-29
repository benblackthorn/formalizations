module

public import BHC5RectifySlope

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Topology.Neighborhoods

public section

/-! A single first inverse gives a graph over the real projected coordinates.
For each unit slope there is a different translated inverse. These are not
taken to be restrictions of one another. Their graph images will agree. -/

noncomputable section
open Filter Set
open scoped Topology
namespace Butson.SheetMeasure.LocalVolume.Slice

variable {V R : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedRing R] [NormedAlgebra ℝ R] {K : Set R} (s : Slice V R K)

/-- Project the displacement of a translated parametrized point. -/
@[expose] def test (z : R) (v : V) := s.coord (z * s.f v)

theorem strict_turn (z : R) :
    HasStrictFDerivAt (fun v => z * s.f v) (s.turn z) 0 :=
  (ContinuousLinearMap.mul ℝ R z).hasStrictFDerivAt.comp 0 s.slope

theorem strict_test (z : R) : HasStrictFDerivAt (s.test z) (s.L z) 0 := by
  have h : HasStrictFDerivAt (fun v => z * s.f v - 1) (s.turn z) 0 :=
    (hasStrictFDerivAt_sub_const_iff 1).mpr (s.strict_turn z)
  exact s.p.hasStrictFDerivAt.comp 0 h

variable [FiniteDimensional ℝ V] [CompleteSpace V]

theorem local_back {z : R} (h : IsUnit (s.L z)) :
    ∃ l : V → V, l (s.coord z) = 0 ∧
      HasStrictFDerivAt l (Ring.inverse (s.L z)) (s.coord z) ∧
      (∀ᶠ v in 𝓝 (0 : V), l (s.test z v) = v) ∧
      (∀ᶠ y in 𝓝 (s.coord z), s.test z (l y) = y) := by
  have d : HasStrictFDerivAt (s.test z) (s.equivTurn z h : V →L[ℝ] V) 0 := by
    rw [s.equivTurn_forward]
    exact s.strict_test z
  have base : s.test z 0 = s.coord z := by rw [test, s.zero, mul_one]
  rw [← base, ← s.equivTurn_back z h]
  exact ⟨d.localInverse (s.test z) (s.equivTurn z h) 0, d.localInverse_apply_image,
    d.to_localInverse, d.eventually_left_inverse, d.eventually_right_inverse⟩

/-- Local graph with invertible projected differentials of left translation. -/
structure Graph (s : Slice V R K) where
  /-- Parametrization in the straightened coordinates. -/
  B : V → R
  /-- The graph passes through the identity at zero. -/
  base : B 0 = 1
  /-- Every graph value lies in the target set. -/
  lands : ∀ x, B x ∈ K
  /-- Ambient neighborhood of the identity where translated tangent maps stay invertible. -/
  O : Set R
  /-- Openness lets the ambient element vary near the identity. -/
  opO : IsOpen O
  /-- Parameter neighborhood on which reading back the projected displacement is exact. -/
  U : Set V
  /-- Each parameter in this region lies inside an open set of valid coordinates. -/
  op : IsOpen U
  /-- The chart contains the origin, so its image contains the identity. -/
  zero : 0 ∈ U
  /-- Graph values over the parameter region stay inside the ambient region. -/
  inside : ∀ x ∈ U, B x ∈ O
  /-- Left translation followed by projection acts invertibly on the tangent coordinates. -/
  unit : ∀ z ∈ O, IsUnit (s.L z)
  /-- Every target point in the ambient region is recovered from its projected displacement. -/
  unique : ∀ z ∈ O, z ∈ K → B (s.coord z) = z
  /-- Each parameter in the region is recovered from its graph value. -/
  left : ∀ x ∈ U, s.coord (B x) = x

variable [FiniteDimensional ℝ R]

theorem graph : Nonempty (Graph s) := by
  have u : IsUnit (s.L 1) := by rw [s.L_one]; exact isUnit_one
  obtain ⟨l, l0, dl, bl, br⟩ := s.local_back u
  rw [s.coord_one] at l0 dl br
  let B : V → R := fun x => s.f (l x)
  have h0 : B 0 = 1 := by dsimp only [B]; rw [l0, s.zero]
  have ca : ContinuousAt B 0 := by
    have cf : ContinuousAt s.f (l 0) := by rw [l0]; exact s.slope.continuousAt
    exact cf.comp dl.continuousAt
  have e₁ : ∀ᶠ z in 𝓝 (1 : R), z ∈ K → B (s.coord z) = z := by
    let A := {v : V | l (s.test 1 v) = v}
    have ha : A ∈ 𝓝 (0 : V) := bl
    filter_upwards [s.reach A ha] with z hz
    intro hk
    obtain ⟨v, hv, rfl⟩ := hz hk
    change l (s.test 1 v) = v at hv
    rw [test, one_mul] at hv
    change s.f (l (s.coord (s.f v))) = s.f v
    rw [hv]
  have ng : {z : R | IsUnit (s.L z) ∧ (z ∈ K → B (s.coord z) = z)} ∈ 𝓝 1 :=
    inter_mem (s.open_unit.mem_nhds u) e₁
  obtain ⟨O, subO, opO, oneO⟩ := mem_nhds_iff.mp ng
  have near : ∀ᶠ x in 𝓝 (0 : V), B x ∈ O :=
    ca (opO.mem_nhds (by rw [h0]; exact oneO))
  have nh : {x : V | B x ∈ O ∧ s.coord (B x) = x} ∈ 𝓝 0 := by
    change ∀ᶠ x in 𝓝 (0 : V), B x ∈ O ∧ s.coord (B x) = x
    filter_upwards [near, br] with x hx h
    rw [test, one_mul] at h
    exact ⟨hx, h⟩
  obtain ⟨U, subU, op, zero⟩ := mem_nhds_iff.mp nh
  exact ⟨⟨B, h0, fun x => s.lands (l x), O, opO, U, op, zero,
    fun _ hx => (subU hx).1, fun _ hz => (subO hz).1,
    fun _ hz => (subO hz).2, fun _ hx => (subU hx).2⟩⟩

end Butson.SheetMeasure.LocalVolume.Slice
end
