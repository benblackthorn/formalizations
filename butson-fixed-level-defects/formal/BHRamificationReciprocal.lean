module

public import BHRamificationLiftStatement

public section

noncomputable section

namespace BHRamification

open BHPrintedPair.P8 (positive)
open BHKarlsson (branch_origin branch_sq analytic_branch)
open scoped ComplexConjugate

theorem seed_torus : Torus z0 := by
  have e : ‖positive 8‖ = 1 := by simp [positive, Complex.norm_exp]
  intro i
  rw [Complex.mul_conj']
  fin_cases i <;> simp [z0, norm_pow, e]

theorem w0_ne : w0 ≠ 0 := neg_ne_zero.mpr (Complex.exp_ne_zero _)

theorem horizontal (h : seedTests) : SideTests z0 w0 x0 := h.2.2.2.2.1

theorem transposed (h : seedTests) : SideTests (tr z0) (-w0) p0 := h.2.2.2.2.2

theorem w_at_seed (h : seedTests) : w z0 = w0 := by
  rw [w, (horizontal h).2.1, branch_origin w0_ne]

theorem analytic_w (h : seedTests) : AnalyticAt ℝ w z0 :=
  analytic_branch (analytic_V seed_torus (horizontal h).2.2.2.1) w0_ne (horizontal h).2.1

theorem lam_at_seed (h : seedTests) : lam z0 = 2 := by
  simp [lam, w_at_seed h, (horizontal h).1, w0_ne]

theorem analytic_lam (h : seedTests) : AnalyticAt ℝ lam z0 :=
  (Complex.reCLM.analyticAt _).comp
    ((analytic_U seed_torus (horizontal h).2.2.2.1).div (analytic_w h)
      (by rw [w_at_seed h]; exact w0_ne))

variable {z : Quad} (e : c6 z ≠ 0)

include e

theorem w_sq : w z ^ 2 = V z := branch_sq w0_ne (V_ne e)

theorem w_ne : w z ≠ 0 :=
  fun eq => V_ne e (by rw [← w_sq e, eq]; norm_num)

private theorem w_unit : w z * conj (w z) = 1 := by
  have hn : ‖w z‖ ^ 2 = 1 := by
    rw [← norm_pow, w_sq e, V, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr e)]
  rw [Complex.mul_conj', ← Complex.ofReal_pow, hn, Complex.ofReal_one]

private theorem reciprocal : U z = V z * conj (U z) := by
  have h : conj (c3 z) = c3 z := by simp [c3, mul_comm]
  have h' : conj (1 + s z * conj (s z)) = 1 + s z * conj (s z) := by
    simp [mul_comm]
  have e' : conj (c6 z) ≠ 0 := by simpa using e
  unfold U V
  rw [map_div₀, map_neg, h, map_mul, h']
  field_simp [one_plus_ne]

theorem lam_real : (lam z : ℂ) = U z / w z := by
  apply Complex.conj_eq_iff_re.mp
  rw [map_div₀, div_eq_div_iff (by simpa using w_ne e) (w_ne e)]
  calc
    _ = conj (U z) * w z * (w z * conj (w z)) := by rw [w_unit e, mul_one]
    _ = (w z ^ 2 * conj (U z)) * conj (w z) := by ring
    _ = _ := by rw [w_sq e, ← reciprocal e]

theorem omega_lam : omega z = ((lam z ^ 2 - 4 : ℝ) : ℂ) := by
  push_cast
  rw [lam_real e, div_pow, w_sq e, omega]

end BHRamification
end
