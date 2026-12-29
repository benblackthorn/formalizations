module

public import BHKarlssonBlocks
public import Mathlib.Analysis.Analytic.Constructions

import BHKarlssonBranches

public section

noncomputable section

namespace BHKarlsson

open scoped Matrix ComplexConjugate

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : E}

/-- Analyticity of all four entries of a two-by-two matrix. -/
@[expose] def Regular (A : E → Small) (s : E) : Prop :=
  ∀ i j, AnalyticAt ℝ (fun t => A t i j) s

theorem Regular.mul {A B : E → Small} (ha : Regular A s) (hb : Regular B s) :
    Regular (fun t => A t * B t) s := by
  intro i j
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact ((ha i 0).mul (hb 0 j)).add ((ha i 1).mul (hb 1 j))

theorem Regular.scale {A : E → Small} (ha : Regular A s) (z : ℂ) :
    Regular (fun t => z • A t) s :=
  fun i j => analyticAt_const.mul (ha i j)

theorem Regular.adjoint {A : E → Small} (ha : Regular A s) : Regular (fun t => (A t)ᴴ) s :=
  fun i j => analytic_conj (ha j i)

variable {a b x y : E → ℂ}

private theorem reg_top (h : AnalyticAt ℝ x s) : Regular (fun t => top (x t)) s := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact analyticAt_const
  · exact analyticAt_const
  · exact h
  · exact h.neg

private theorem reg_side (h : AnalyticAt ℝ y s) : Regular (fun t => side (y t)) s := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact analyticAt_const
  · exact h
  · exact analyticAt_const
  · exact h.neg

private theorem reg_cell (ha : AnalyticAt ℝ a s) (hb : AnalyticAt ℝ b s)
    (hx : AnalyticAt ℝ x s) (hy : AnalyticAt ℝ y s) :
    Regular (fun t => cell (core (a t) (b t)) (x t) (y t)) s := by
  have reg : Regular (fun t => core (a t) (b t)) s := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact ha
    · exact hb
    · exact analytic_conj hb
    · exact (analytic_conj ha).neg
  exact (((reg_side hy).mul reg).mul (reg_top hx)).scale _

private theorem reg_block {p : E → Parameters} (ha : AnalyticAt ℝ (fun t => (p t).a) s)
    (hb : AnalyticAt ℝ (fun t => (p t).b) s) (hx : AnalyticAt ℝ (fun t => (p t).x) s)
    (hu : AnalyticAt ℝ (fun t => (p t).u) s) (hy : AnalyticAt ℝ (fun t => (p t).y) s)
    (hv : AnalyticAt ℝ (fun t => (p t).v) s) (i j : Fin 3) :
    Regular (fun t => blocks (p t) i j) s := by
  have hc : AnalyticAt ℝ (fun t => -1 - (p t).a) s := analyticAt_const.sub ha
  have hd : AnalyticAt ℝ (fun t => -1 - (p t).b) s := analyticAt_const.sub hb
  fin_cases i <;> fin_cases j
  · exact reg_top (analyticAt_const (v := (1 : ℂ)))
  · exact reg_top hx
  · exact reg_top hu
  · exact reg_side hy
  · exact reg_cell ha hb hx hy
  · exact reg_cell hc hd hu hy
  · exact reg_side hv
  · exact reg_cell hc hd hx hv
  · exact reg_cell ha hb hu hv

theorem regular_assemble (c : Bool) {p : E → Parameters}
    (ha : AnalyticAt ℝ (fun t => (p t).a) s) (hb : AnalyticAt ℝ (fun t => (p t).b) s)
    (hx : AnalyticAt ℝ (fun t => (p t).x) s) (hu : AnalyticAt ℝ (fun t => (p t).u) s)
    (hy : AnalyticAt ℝ (fun t => (p t).y) s) (hv : AnalyticAt ℝ (fun t => (p t).v) s) :
    AnalyticAt ℝ (fun t => assemble c (p t)) s := by
  apply AnalyticAt.pi
  intro i
  apply AnalyticAt.pi
  intro j
  let r := (rowIndex c).symm i
  let q := (colIndex c).symm j
  exact reg_block ha hb hx hu hy hv r.1 q.1 r.2 q.2

end BHKarlsson
end
