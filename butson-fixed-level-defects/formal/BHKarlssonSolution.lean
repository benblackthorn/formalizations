module

public import BHKarlssonStatement

import BHKarlssonCharts
import BHKarlssonVelocity
import BHKarlssonOrigin
import BHChartProjectionSolution
import BHStraightSolution
import Mathlib.Analysis.Analytic.Composition
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section

noncomputable section

namespace BHKarlsson

open Filter
open BHChartProjection (tangent selected)
open BHStraight (speed generator)
open scoped Topology

private theorem determinant : targets.det = 2 * Real.sqrt 2 := by
  have h : targets.IsUpperTriangular := by
    intro i j lt
    fin_cases i <;> fin_cases j <;> first | rfl | exact False.elim (by revert lt; decide)
  rw [Matrix.det_of_isUpperTriangular h, Fin.prod_univ_four]
  simp [targets]

private theorem speed_mem : speed ∈ tangent := by
  have h := (BHStraight.answer.2.1 generator).mpr ⟨1, (one_smul ℚ generator).symm⟩
  apply (BHChartProjection.answer.1 _).mpr
  refine ⟨?_, fun i => ?_, fun j => ?_⟩
  · intro i k ne
    simpa [speed] using h.1 i k ne
  · simp [speed, h.2.1]
  · simp [speed, h.2.2]

private theorem printed (k : Fin 4) (X : Matrix (Fin 6) (Fin 6) ℝ)
    (h : X ∈ tangent) (e : ∀ j, X (selected j).1 (selected j).2 = targets j k) :
    ∃ v : Point, let c := decide (k = 3)
      AnalyticAt ℝ (fun t : ℝ => family c (t • v)) 0 ∧
      (∀ᶠ t : ℝ in 𝓝 0, Marked c (family c (t • v))) ∧ Velocity (family c) v X := by
  let c := decide (k = 3)
  have plane : Plane c X := by
    have a : X 1 1 = targets 2 k := e 2
    have b : X 1 4 = targets 3 k := e 3
    unfold Plane
    rw [a, b]
    unfold c
    fin_cases k <;> rfl
  have member := (BHChartProjection.answer.1 _).mp h
  obtain ⟨v,vel⟩ := ((chart c).2.2.2.2.2 X).mpr ⟨member, plane⟩
  exact ⟨v, (family_analytic c).comp_of_eq (along v) (zero_smul ℝ v),
    along_marked (family_marked c) v, vel⟩

private theorem mod_line {X : Fin 4 → Matrix (Fin 6) (Fin 6) ℝ}
    (li : LinearIndependent ℝ X) (zero : X 0 = speed) (a : Fin 3 → ℝ)
    (h : (∑ i, a i • X i.succ) ∈ Submodule.span ℝ {speed}) : a = 0 := by
  obtain ⟨r,eq⟩ := Submodule.mem_span_singleton.mp h
  let b : Fin 4 → ℝ := Fin.cons (-r) a
  have s : (∑ j, b j • X j) = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [b, Fin.cons_zero, Fin.cons_succ, zero, ← eq, neg_smul, neg_add_cancel]
  funext i
  exact Fintype.linearIndependent_iff.mp li b s i.succ

/-- Two analytic block families through the original marked matrix have the stated
    tangent planes and provide the four printed velocities. -/
theorem answer : claim := by
  refine ⟨values_proof, determinant, family, chart, ?_⟩
  obtain ⟨e,read⟩ := BHChartProjection.answer.2.1
  let f := tangent.subtype.comp e.symm.toLinearMap
  let X := f ∘ targets.col
  have nz : targets.det ≠ 0 := by rw [determinant]; positivity
  have independent := Matrix.linearIndependent_cols_of_det_ne_zero nz
  have li : LinearIndependent ℝ X :=
    independent.map' f (LinearMap.ker_eq_bot.mpr (tangent.injective_subtype.comp e.symm.injective))
  have full : Submodule.span ℝ (Set.range X) = tangent := by
    have top := independent.span_eq_top_of_card_eq_finrank
      (by rw [Module.finrank_fintype_fun_eq_card])
    rw [show X = f ∘ targets.col from rfl, Set.range_comp, ← Submodule.map_span, top,
      Submodule.map_top, LinearMap.range_comp, LinearMap.range_eq_top.mpr e.symm.surjective,
      Submodule.map_subtype_top]
  have take (k j : Fin 4) : X k (selected j).1 (selected j).2 = targets j k := by
    exact (read (e.symm (targets.col k)) j).symm.trans (congrFun (e.apply_symm_apply _) j)
  have zero : X 0 = speed := by
    have h : e (e.symm (targets.col 0)) = e ⟨speed,speed_mem⟩ := by
      rw [e.apply_symm_apply]
      funext j
      rw [read]
      fin_cases j <;> norm_num [Matrix.col, targets, selected, speed, generator]
    exact congrArg Subtype.val (e.injective h)
  exact ⟨X, li, full, zero, take, fun k => printed k (X k) (e.symm (targets.col k)).property
    (take k), mod_line li zero⟩

end BHKarlsson
end
