module

public import BHRamificationStatement
public import BHKarlssonBranches

public section

noncomputable section

namespace BHRamification

open BHKarlsson (analytic_conj)
open scoped ComplexConjugate

/-- A point on the four-phase torus. -/
@[expose] def Torus (z : Quad) := ∀ i, z i * conj (z i) = 1

variable {z : Quad}

theorem Torus.ne (h : Torus z) (i : Fin 4) : z i ≠ 0 :=
  left_ne_zero_of_mul (by rw [h i]; exact one_ne_zero)

theorem Torus.transpose (h : Torus z) : Torus (tr z) := by
  intro i
  fin_cases i
  · exact h 0
  · exact h 2
  · exact h 1
  · exact h 3

theorem coordinate (i : Fin 4) : AnalyticAt ℝ (fun u : Quad => u i) z :=
  (ContinuousLinearMap.proj i : Quad →L[ℝ] ℂ).analyticAt z

theorem analytic_tr : AnalyticAt ℝ tr z := by
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · exact coordinate 0
  · exact coordinate 2
  · exact coordinate 1
  · exact coordinate 3

theorem analytic_s : AnalyticAt ℝ s z :=
  ((analyticAt_const.add (coordinate 0)).add (coordinate 1)).neg

private theorem analytic_t : AnalyticAt ℝ t z :=
  ((analyticAt_const.add (coordinate 2)).add (coordinate 3)).neg

private theorem analytic_r (h : Torus z) : AnalyticAt ℝ r z :=
  ((analyticAt_const.add ((coordinate 2).div (coordinate 0) (h.ne 0))).add
    ((coordinate 3).div (coordinate 1) (h.ne 1))).neg

theorem analytic_delta (h : Torus z) : AnalyticAt ℝ delta z :=
  ((analytic_r h).mul (analytic_conj (analytic_r h))).sub
    (analytic_t.mul (analytic_conj analytic_t))

private theorem analytic_a1 (h : Torus z) : AnalyticAt ℝ a1 z :=
  (analyticAt_const.mul (analytic_delta h)).mul analytic_s

private theorem analytic_a2 (h : Torus z) : AnalyticAt ℝ a2 z :=
  (analytic_delta h).neg.mul ((analytic_s.mul (analytic_conj analytic_s)).add analyticAt_const)

private theorem analytic_a3 (h : Torus z) : AnalyticAt ℝ a3 z :=
  (analyticAt_const.mul (analytic_delta h)).mul (analytic_conj analytic_s)

private theorem analytic_coefficients (h : Torus z) :
    AnalyticAt ℝ b0 z ∧ AnalyticAt ℝ b1 z ∧ AnalyticAt ℝ b2 z ∧ AnalyticAt ℝ b3 z := by
  have hr := analytic_r h
  unfold b0 b1 b2 b3
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    repeat' first
      | exact analytic_s
      | exact analytic_t
      | exact hr
      | exact analyticAt_const
      | apply analytic_conj
      | apply AnalyticAt.neg
      | apply AnalyticAt.pow
      | apply AnalyticAt.mul
      | apply AnalyticAt.add
      | apply AnalyticAt.sub

theorem analytic_c6 (h : Torus z) : AnalyticAt ℝ c6 z :=
  (analytic_coefficients h).2.2.2.neg.mul (analytic_conj (analytic_coefficients h).1)

private theorem analytic_c3 (h : Torus z) : AnalyticAt ℝ c3 z := by
  have norm {g : Quad → ℂ} (a : AnalyticAt ℝ g z) :
      AnalyticAt ℝ (fun y => g y * conj (g y)) z := a.mul (analytic_conj a)
  exact (((norm (analytic_a1 h)).add (norm (analytic_a2 h))).add (norm (analytic_a3 h))).sub
    ((((norm (analytic_coefficients h).1).add (norm (analytic_coefficients h).2.1)).add
      (norm (analytic_coefficients h).2.2.1)).add (norm (analytic_coefficients h).2.2.2))

theorem one_plus_ne (v : ℂ) : 1 + v * conj v ≠ 0 := by
  rw [Complex.mul_conj', ← Complex.ofReal_one, ← Complex.ofReal_pow, ← Complex.ofReal_add,
    ne_eq, Complex.ofReal_eq_zero]
  positivity

theorem analytic_U (h : Torus z) (e : c6 z ≠ 0) : AnalyticAt ℝ U z :=
  (analytic_c3 h).neg.div
    ((analyticAt_const.add (analytic_s.mul (analytic_conj analytic_s))).mul (analytic_c6 h))
    (mul_ne_zero (one_plus_ne _) e)

theorem analytic_V (h : Torus z) (e : c6 z ≠ 0) : AnalyticAt ℝ V z :=
  (analytic_conj (analytic_c6 h)).div (analytic_c6 h) e

theorem V_ne (e : c6 z ≠ 0) : V z ≠ 0 :=
  div_ne_zero (by simpa using e) e

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E}
  {Z : E → Quad} {X : E → ℂ}

theorem analytic_den (h : Torus (Z u)) (a : AnalyticAt ℝ Z u) (b : AnalyticAt ℝ X u) :
    AnalyticAt ℝ (fun q => den (Z q) (X q)) u :=
  ((((analytic_coefficients h).1.comp a).add (((analytic_coefficients h).2.1.comp a).mul b)).add
    (((analytic_coefficients h).2.2.1.comp a).mul (b.pow 2))).add
    (((analytic_coefficients h).2.2.2.comp a).mul (b.pow 3))

theorem analytic_mate (h : Torus (Z u)) (a : AnalyticAt ℝ Z u) (b : AnalyticAt ℝ X u)
    (d : den (Z u) (X u) ≠ 0) : AnalyticAt ℝ (fun q => mate (Z q) (X q)) u :=
  ((((analytic_a1 h).comp a).mul b).add (((analytic_a2 h).comp a).mul (b.pow 2)) |>.add
    (((analytic_a3 h).comp a).mul (b.pow 3))).neg.div (analytic_den h a b) d

end BHRamification
end
