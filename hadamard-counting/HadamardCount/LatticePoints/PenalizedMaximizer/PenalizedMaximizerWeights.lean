/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.LatticePoints.Gaussian.GaussianConvergence
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.InnerProductSpace.Continuous

/-!
# The penalized Gaussian weights

For a finite family `B` of vectors, `familyTrace B = ∑‖B_i‖²` and
`familyQuadratic B y = ∑⟨B_i, y⟩²`. The penalized weight `penalizedWeight s B x` is the infimum over
`y` of `exp(-2πs² familyTrace B - 2π⟨x, y⟩ + π familyQuadratic B y)`. The weights
are upper semicontinuous in `B`. For `s > 0`, a choice of `y` along `x` gives the
bound `e^{-πs² familyTrace B} e^{-2πs‖x‖}`, which is summable over a lattice.
-/

public section

noncomputable section
open Set Filter
open scoped InnerProductSpace Topology BigOperators Real
namespace HadamardCount.LatticePoints
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n d : ℕ}

/-- `∑_i ‖B_i‖²`, the trace of the operator `y ↦ ∑_i ⟨B_i, y⟩ B_i`. -/
@[expose]
def familyTrace (B : Fin d → E) : ℝ := ∑ i, ‖B i‖^2

/-- `∑_i ⟨B_i, y⟩²`. -/
@[expose]
def familyQuadratic (B : Fin d → E) (y : E) : ℝ := ∑ i, ⟪B i,y⟫_ℝ^2

/-- The infimum over `y` of `exp(-2πs² ∑‖B_i‖² - 2π⟨x, y⟩ + π∑⟨B_i, y⟩²)`. On the span of
`B` it is `e^{-2πs² ∑‖B_i‖²}` times a Gaussian (`penalizedWeight_eq_whitened`). -/
@[expose]
def penalizedWeight (s : ℝ) (B : Fin d → E) (x : E) : ℝ :=
  ⨅ y : E,
    Real.exp (-2*Real.pi*s^2*familyTrace B - 2*Real.pi*⟪x,y⟫_ℝ + Real.pi*familyQuadratic B y)

omit [InnerProductSpace ℝ E] in
theorem familyTrace_nonneg (B : Fin d → E) : 0 ≤ familyTrace B :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem familyQuadratic_le_trace (B : Fin d → E) (y : E) :
    familyQuadratic B y ≤ familyTrace B*‖y‖^2 := by
  rw [familyTrace, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (B i) y) 2
  simpa only [sq_abs, mul_pow] using h

theorem penalizedWeight_nonneg (s : ℝ) (B : Fin d → E) (x : E) : 0 ≤ penalizedWeight s B x :=
  le_ciInf fun _ => (Real.exp_pos _).le

theorem penalizedWeight_le_witness (s : ℝ) (B : Fin d → E) (x y : E) :
    penalizedWeight s B x ≤
    Real.exp (-2*Real.pi*s^2*familyTrace B - 2*Real.pi*⟪x,y⟫_ℝ + Real.pi*familyQuadratic B y) := by
  apply ciInf_le _ y
  exact ⟨0, fun _ ⟨_,h⟩ => h ▸ (Real.exp_pos _).le⟩

theorem upperSemicontinuous_penalizedWeight (s : ℝ) (x : E) :
    UpperSemicontinuous (fun B : Fin d → E => penalizedWeight s B x) := by
  unfold penalizedWeight
  apply upperSemicontinuous_ciInf
  · exact fun _ => ⟨0, fun _ ⟨_,h⟩ => h ▸ (Real.exp_pos _).le⟩
  · intro y
    apply Continuous.upperSemicontinuous
    unfold familyTrace familyQuadratic
    fun_prop

/-- `penalizedWeight s B x ≤ e^{-πs² ∑‖B_i‖²} e^{-2πs‖x‖}` for `s > 0`. -/
theorem penalizedWeight_envelope {s : ℝ} (hs : 0 < s) (B : Fin d → E) (x : E) :
    penalizedWeight s B x ≤ Real.exp (-Real.pi*s^2*familyTrace B) *
      Real.exp (-(2*Real.pi*s)*‖x‖) := by
  let y := (s/‖x‖) • x
  have hn : ‖y‖ ≤ s := by
    by_cases h : x = 0
    · simp [y,h,hs.le]
    · rw [show y=(s/‖x‖) • x from rfl, norm_smul,
        Real.norm_of_nonneg (div_nonneg hs.le (norm_nonneg _)),
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr h)]
  have hi : ⟪x,y⟫_ℝ = s*‖x‖ := by
    by_cases h : x = 0
    · simp [h]
    · rw [show y=(s/‖x‖) • x from rfl, real_inner_smul_self_right]
      field_simp [norm_ne_zero_iff.mpr h]
  have hq := (familyQuadratic_le_trace B y).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hn 2) (familyTrace_nonneg B))
  refine (penalizedWeight_le_witness s B x y).trans ?_
  rw [← Real.exp_add, Real.exp_le_exp, hi]
  nlinarith [mul_le_mul_of_nonneg_left hq Real.pi_pos.le]

private lemma summable_scaled_index {c : ℝ} (hc : 0 < c) (n : ℕ) :
    Summable (fun z : Fin n → ℤ => Real.exp (-c*indexSize z)) := by
  have hz : Summable (fun z:ℤ => Real.exp (-c*|(z:ℝ)|)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa [mul_comm] using (Real.summable_exp_nat_mul_iff.mpr (neg_neg_of_pos hc))
  induction n with
  | zero => exact Summable.of_finite
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => ℤ)
    apply e.summable_iff.mp
    have h := hz.mul_of_nonneg ih (fun _ => (Real.exp_pos _).le) (fun _ => (Real.exp_pos _).le)
    refine h.congr ?_
    intro p
    simp only [Function.comp_apply, indexSize, Fin.sum_univ_succ, e, Fin.consEquiv_apply,
      Fin.cons_zero, Fin.cons_succ, mul_add, Real.exp_add]

/-- For `c > 0`, `e^{-c‖Tz‖}` is summable over the integer coordinates `z`. -/
theorem summable_basis_exponential (T : (Fin n → ℝ) ≃L[ℝ] E) {c : ℝ} (hc : 0 < c) :
    Summable (fun z => Real.exp (-c*‖basisIntegerMap T z‖)) := by
  let C := (n:ℝ)*‖(T.symm : E →L[ℝ] (Fin n → ℝ))‖
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hsize (z : Fin n → ℤ) : indexSize z ≤ C*‖basisIntegerMap T z‖ := by
    let zr : Fin n → ℝ := fun i => (z i : ℝ)
    have hnorm : ‖zr‖ ≤
        ‖(T.symm : E →L[ℝ] (Fin n → ℝ))‖ * ‖basisIntegerMap T z‖ := by
      simpa only [basisIntegerMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        ContinuousLinearEquiv.coe_coe,
        T.symm_apply_apply, zr] using (T.symm : E →L[ℝ] (Fin n → ℝ)).le_opNorm (T zr)
    have hs' : indexSize z ≤ n*‖zr‖ := by
      simpa only [indexSize,zr,Real.norm_eq_abs,Fintype.card_fin,
        nsmul_eq_mul] using Pi.sum_norm_apply_le_norm zr
    exact hs'.trans (by dsimp [C]; rw [mul_assoc]; gcongr)
  let b := c/(C+1)
  have hb : 0 < b := div_pos hc (by linarith)
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) ?_ (summable_scaled_index hb n)
  intro z
  apply Real.exp_le_exp.mpr
  have h1 : b*(C+1) = c := div_mul_cancel₀ _ (by linarith : C+1≠0)
  have h2 := mul_le_mul_of_nonneg_left (hsize z) hb.le
  have h3 := mul_nonneg hb.le (norm_nonneg (basisIntegerMap T z))
  nlinarith [congrArg (fun v:ℝ => v*‖basisIntegerMap T z‖) h1]

theorem summable_penalizedWeight
    (T : (Fin n → ℝ) ≃L[ℝ] E) {s : ℝ} (hs : 0 < s) (B : Fin d → E) :
    Summable (fun z => penalizedWeight s B (basisIntegerMap T z)) :=
  Summable.of_nonneg_of_le (fun _ => penalizedWeight_nonneg _ _ _) (fun _ =>
    penalizedWeight_envelope hs B _)
    ((summable_basis_exponential T (by positivity : 0 < 2*Real.pi*s)).mul_left _)

end HadamardCount.LatticePoints
