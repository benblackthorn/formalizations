module

public import BHC5StrictLift

import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add

public section

/-! Each translated local inverse lands on the SAME graph. This promotes
the strict derivative at zero to differentiability of the graph on one
open patch, without assuming a smooth structure on the subgroup. -/

noncomputable section
open Filter Set
open scoped Topology
namespace Butson.SheetMeasure.LocalVolume.Slice.Graph

variable {V R : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedRing R] [NormedAlgebra ℝ R] {K : Set R} {s : Slice V R K}
  [FiniteDimensional ℝ V] [CompleteSpace V] (c : Graph s)

theorem translated {x : V} (hx : x ∈ c.U) :
    ∃ l : V → V, l x = 0 ∧
      HasStrictFDerivAt l (Ring.inverse (s.L (c.B x))) x ∧
      ∀ᶠ y in 𝓝 x, c.B y = c.B x * s.f (l y) := by
  have h := s.local_back (c.unit _ (c.inside _ hx))
  rw [c.left x hx] at h
  obtain ⟨l, base, dl, _, right⟩ := h
  refine ⟨l, base, dl, ?_⟩
  have ct : ContinuousAt (fun v => c.B x * s.f v) (l x) := by
    rw [base]
    exact (s.strict_turn (c.B x)).continuousAt
  have near : ∀ᶠ y in 𝓝 x, c.B x * s.f (l y) ∈ c.O := by
    have ca : ContinuousAt (fun y => c.B x * s.f (l y)) x := ct.comp dl.continuousAt
    exact ca (c.opO.mem_nhds (by dsimp only; rw [base, s.zero, mul_one]; exact c.inside _ hx))
  filter_upwards [near, right] with y hy ey
  have unique := c.unique _ hy (s.mul _ (c.lands x) _ (s.lands (l y)))
  change s.coord (c.B x * s.f (l y)) = y at ey
  rw [ey] at unique
  exact unique

theorem derivative {x : V} (hx : x ∈ c.U) :
    HasFDerivAt c.B ((s.turn (c.B x)).comp (Ring.inverse (s.L (c.B x)))) x := by
  obtain ⟨l, base, dl, near⟩ := c.translated hx
  have h : HasFDerivAt (fun v => c.B x * s.f v) (s.turn (c.B x)) (l x) := by
    rw [base]
    exact (s.strict_turn _).hasFDerivAt
  exact (h.comp x dl.hasFDerivAt).congr_of_eventuallyEq near

theorem derivative_zero : HasFDerivAt c.B s.I 0 := by
  have h := c.derivative c.zero
  rw [c.base, s.turn_one, s.L_one, Ring.inverse_one] at h
  exact h

theorem move (a : R) {x : V} (hx : x ∈ c.U) :
    HasFDerivAt (fun y => s.coord (a * c.B y))
      ((s.L (a * c.B x)).comp (Ring.inverse (s.L (c.B x)))) x := by
  let b := Ring.inverse (s.L (c.B x))
  let T := ContinuousLinearMap.mul ℝ R a
  let J := (s.turn (c.B x)).comp b
  have d : HasFDerivAt (fun y => a * c.B y) (T.comp J) x :=
    T.hasFDerivAt.comp x (c.derivative hx)
  have sub : HasFDerivAt (fun y => a * c.B y - 1) (T.comp J) x :=
    (hasFDerivAt_sub_const_iff 1).mpr d
  have eq : (s.L (a * c.B x)).comp b = s.p.comp (T.comp J) := by
    apply ContinuousLinearMap.ext
    intro v
    change s.p (a * c.B x * s.I (b v)) = s.p (a * (c.B x * s.I (b v)))
    rw [mul_assoc]
  change HasFDerivAt _ ((s.L (a * c.B x)).comp b) x
  rw [eq]
  exact s.p.hasFDerivAt.comp x sub

omit [FiniteDimensional ℝ V] [CompleteSpace V] in
theorem det_ne {x : V} (hx : x ∈ c.U) :
    (s.L (c.B x)).det ≠ 0 ∧ (Ring.inverse (s.L (c.B x))).det ≠ 0 :=
  s.determinants (c.unit _ (c.inside _ hx))

variable [FiniteDimensional ℝ R]

theorem inverse_cont {x : V} (hx : x ∈ c.U) :
    ContinuousAt (fun y => Ring.inverse (s.L (c.B y))) x :=
  (s.inverse_cont (c.unit _ (c.inside _ hx))).comp (c.derivative hx).continuousAt

end Butson.SheetMeasure.LocalVolume.Slice.Graph
end
