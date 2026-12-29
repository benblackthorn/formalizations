module

public import BHRamificationLiftStatement

import BHRamificationReciprocal
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

public section

noncomputable section

namespace BHRamification

open BHWholeGerm (Point)
open scoped ComplexConjugate

theorem turn_zero : turn 0 = 1 := by simp [turn]

theorem turn_unit (a : ℝ) : turn a * conj (turn a) = 1 := by
  rw [Complex.mul_conj']
  simp [turn, Complex.norm_exp]

private theorem turn_eq (a : ℝ) : turn a + conj (turn a) = ((2 * Real.cos a : ℝ) : ℂ) := by
  rw [Complex.add_conj]
  simp [turn, mul_comm Complex.I]

theorem torus_phases (v : Point) (a : ℝ) : Torus (phases v a) := by
  have entry (i : Fin 4) : z0 i * turn (v i) * conj (z0 i * turn (v i)) = 1 := by
    rw [map_mul, mul_mul_mul_comm, seed_torus i, turn_unit, mul_one]
  intro i
  fin_cases i
  · exact entry 0
  · exact entry 1
  · exact entry 2
  · change -turn a * conj (-turn a) = _
    rw [map_neg, neg_mul_neg, turn_unit]

theorem phases_axis (a : ℝ) : phases 0 a = ![z0 0,z0 1,z0 2,-turn a] := by
  simp [phases, turn_zero]

theorem phases_zero : phases 0 0 = z0 := by
  rw [phases_axis, turn_zero]
  rfl

theorem product_at_seed (h : seedTests) : productRoot z0 0 = w0 := by
  rw [productRoot, turn_zero, mul_one, w_at_seed h]

theorem product_equation {z : Quad} {a : ℝ} (e : c6 z ≠ 0) (eq : lam z = 2 * Real.cos a) :
    productRoot z a ^ 2 - U z * productRoot z a + V z = 0 := by
  have E : U z = (turn a + conj (turn a)) * w z := by
    rw [turn_eq, ← eq, lam_real e, div_mul_cancel₀ _ (w_ne e)]
  rw [E, ← w_sq e, productRoot]
  calc
    _ = (w z)^2 * (1 - turn a * conj (turn a)) := by ring
    _ = 0 := by rw [turn_unit, sub_self, mul_zero]

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {u : E}

theorem analytic_turn {a : E → ℝ} (ha : AnalyticAt ℝ a u) :
    AnalyticAt ℝ (fun q => turn (a q)) u := by
  have h : AnalyticAt ℝ (fun q => Complex.I * (a q : ℂ)) u :=
    analyticAt_const.mul (BHKarlsson.analytic_real ha)
  have e := (analyticAt_id (𝕜 := ℂ) (z := Complex.I * (a u : ℂ))).cexp'
  exact e.restrictScalars.comp_of_eq h rfl

theorem axis (i : Fin 4) {u : Point} : AnalyticAt ℝ (fun q : Point => q i) u :=
  (ContinuousLinearMap.proj i : Point →L[ℝ] ℝ).analyticAt u

theorem analytic_phases {v : E → Point} {a : E → ℝ} (hv : AnalyticAt ℝ v u)
    (ha : AnalyticAt ℝ a u) : AnalyticAt ℝ (fun q => phases (v q) (a q)) u := by
  have coord (i : Fin 4) : AnalyticAt ℝ (fun q => z0 i * turn (v q i)) u :=
    analyticAt_const.mul (analytic_turn ((axis i).comp hv))
  apply AnalyticAt.pi
  intro i
  fin_cases i
  · exact coord 0
  · exact coord 1
  · exact coord 2
  · exact (analytic_turn ha).neg

end BHRamification
end
