module

public import BHRamificationAnalytic

public section

noncomputable section

namespace BHRamification

open BHWholeGerm (Point)
open scoped ComplexConjugate

/-- Entrywise real analyticity of a moving three-by-three block. -/
@[expose] def AnalyticBlock (B : Point → Block) : Prop :=
  ∀ i j, AnalyticAt ℝ (fun v => B v i j) 0

variable {B C : Point → Block}

theorem AnalyticBlock.det (h : AnalyticBlock B) :
    AnalyticAt ℝ (fun v => (B v).det) 0 := by
  simp only [Matrix.det_fin_three]
  repeat' first
    | exact h _ _
    | apply AnalyticAt.add
    | apply AnalyticAt.sub
    | apply AnalyticAt.mul

theorem AnalyticBlock.sharp (h : AnalyticBlock B) (e : ∀ i j, B 0 i j ≠ 0) :
    AnalyticBlock (fun v => BHRamification.sharp (B v)) :=
  fun i j => (h i j).inv (e i j)

private theorem AnalyticBlock.adj (h : AnalyticBlock B) :
    AnalyticBlock (fun v => (B v).adjugate) := by
  intro i j
  simp only [Matrix.adjugate_fin_three]
  fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply]
  all_goals
    repeat' first
      | exact h _ _
      | apply AnalyticAt.neg
      | apply AnalyticAt.mul
      | apply AnalyticAt.sub
      | apply AnalyticAt.add

private theorem AnalyticBlock.inv (h : AnalyticBlock B) (e : (B 0).det ≠ 0) :
    AnalyticBlock (fun v => (B v)⁻¹) := by
  intro i j
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul]
  exact (h.det.inv e).mul (h.adj i j)

private theorem AnalyticBlock.star (h : AnalyticBlock B) :
    AnalyticBlock (fun v => (B v).conjTranspose) :=
  fun i j => BHKarlsson.analytic_conj (h j i)

private theorem AnalyticBlock.mul (h : AnalyticBlock B) (k : AnalyticBlock C) :
    AnalyticBlock (fun v => B v * C v) := by
  intro i j
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  exact (((h i 0).mul (k 0 j)).add ((h i 1).mul (k 1 j))).add ((h i 2).mul (k 2 j))

variable {Z : Point → Quad} {X P : Point → Triple}

theorem analytic_corner (h : AnalyticAt ℝ Z 0) :
    AnalyticBlock (fun v => corner (Z v)) := by
  intro i j
  have at_coord (k : Fin 4) := (coordinate k).comp h
  fin_cases i <;> fin_cases j <;> simp only [corner, Matrix.of_apply]
  all_goals first | exact analyticAt_const | exact at_coord _

theorem analytic_side (h : AnalyticAt ℝ Z 0) (a : Torus (Z 0)) (k : AnalyticAt ℝ X 0)
    (n : ∀ j, den (Z 0) (X 0 j) ≠ 0) : AnalyticBlock (fun v => side (Z v) (X v)) := by
  intro i j
  have coord : AnalyticAt ℝ (fun v => X v j) 0 := analyticAt_pi_iff.mp k j
  fin_cases i
  · exact analyticAt_const
  · exact coord
  · exact analytic_mate a h coord (n j)

/-- The fourth block depends analytically on the other three at det B ≠ 0. -/
theorem analytic_assemble (e : AnalyticBlock (fun v => corner (Z v)))
    (b : AnalyticBlock (fun v => side (Z v) (X v)))
    (c : AnalyticBlock (fun v => side (tr (Z v)) (P v)))
    (det : (side (Z 0) (X 0)).det ≠ 0) :
    AnalyticAt ℝ (fun v => assemble (Z v) (X v) (P v)) 0 := by
  have ct : AnalyticBlock (fun v => (side (tr (Z v)) (P v)).transpose) := fun i j => c j i
  have d := (ct.mul e.star).mul (b.inv det).star
  apply AnalyticAt.pi
  intro i
  apply AnalyticAt.pi
  intro j
  by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3 <;> simp only [assemble, hi, hj, ↓reduceIte]
  · exact e _ _
  · exact b _ _
  · exact ct _ _
  · exact (d _ _).neg

end BHRamification
end
