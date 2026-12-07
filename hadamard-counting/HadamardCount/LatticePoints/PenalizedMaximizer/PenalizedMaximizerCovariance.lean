/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.LatticePoints.Gaussian.FamilyOperator
public import HadamardCount.LatticePoints.PenalizedMaximizer.PenalizedMaximizerExistence
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# A covariance bound at a maximizer

For `s > 0`, let `B` maximize the trace-penalized Gaussian mass. The second moment
`∑_z w_B(z)⟨z, y⟩²` of its penalized weights is at least `2s²‖familyOperator B y‖²`
times the mass. The proof compares `B` with `retainedFamily B y r` as `r` tends to
one from below.
-/

public section

noncomputable section
open Filter Set
open scoped InnerProductSpace BigOperators Topology
namespace HadamardCount.LatticePoints
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n d : ℕ}
variable (T : (Fin n → ℝ) ≃L[ℝ] E) {s : ℝ}

theorem summable_penalized_second (hs : 0 < s) (B : Fin d → E) (y : E) :
    Summable (fun z =>
      penalizedWeight s B (basisIntegerMap T z)*⟪basisIntegerMap T z,y⟫_ℝ^2) := by
  let c := Real.pi*s
  have hc : 0 < c := mul_pos Real.pi_pos hs
  let D := Real.exp (-Real.pi*s^2*familyTrace B)
  let C := D*(2/c^2)*‖y‖^2
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (penalizedWeight_nonneg _ _ _) (sq_nonneg _))
    (f := fun z => C*Real.exp (-c*‖basisIntegerMap T z‖)) ?_
      ((summable_basis_exponential T hc).mul_left C)
  intro z
  let x := basisIntegerMap T z
  have hi := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x y) 2
  rw [sq_abs, mul_pow] at hi
  have hp : (c*‖x‖)^2 / 2 ≤ Real.exp (c*‖x‖) := by
    simpa using Real.pow_div_factorial_le_exp (c*‖x‖) (by positivity) 2
  have hnorm : ‖x‖^2 ≤ (2/c^2)*Real.exp (c*‖x‖) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos hc)]
    nlinarith [hp]
  have hab := (penalizedWeight_envelope hs B x)
  have hmajor := mul_le_mul hab (hi.trans (mul_le_mul_of_nonneg_right hnorm (sq_nonneg _)))
    (sq_nonneg _)
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
  change _ ≤ C*Real.exp (-c*‖x‖)
  refine hmajor.trans_eq ?_
  change (D*Real.exp (-(2*Real.pi*s)*‖x‖))*((2/c^2*Real.exp (c*‖x‖))*‖y‖^2) = _
  calc
    _ = C*(Real.exp (-(2*Real.pi*s)*‖x‖)*Real.exp (c*‖x‖)) := by dsimp [C]; ring
    _ = _ := by rw [←Real.exp_add]; dsimp only [c]; congr 2; ring

theorem familyQuadratic_eq_zero_iff (B : Fin d → E) (y : E) :
    familyQuadratic B y = 0 ↔ ∀ i, ⟪B i,y⟫_ℝ=0 := by
  constructor
  · intro h i
    have hl : ⟪B i,y⟫_ℝ^2 ≤ familyQuadratic B y :=
      Finset.single_le_sum (fun j _ => sq_nonneg ⟪B j,y⟫_ℝ)
      (Finset.mem_univ i)
    rw [h] at hl
    nlinarith [sq_nonneg ⟪B i,y⟫_ℝ]
  · intro h
    simp [familyQuadratic,h]

theorem familyOperator_zero_of_familyQuadratic_zero (B : Fin d →
    E) (y : E) (h : familyQuadratic B y = 0) :
    familyOperator B y = 0 := by simp [familyOperator,(familyQuadratic_eq_zero_iff B y).mp h]

/-- The family `B_i - ((1 - r)⟨B_i, y⟩ / familyQuadratic B y) • familyOperator B y`, which is
`B` at `r = 1`. -/
private def retainedFamily (B : Fin d → E) (y : E) (r : ℝ) (i : Fin d) : E :=
  B i - ((1-r)*⟪B i,y⟫_ℝ/familyQuadratic B y) • familyOperator B y

private theorem familyQuadratic_retainedFamily (B : Fin d → E) (y v : E) (r : ℝ) :
    familyQuadratic (retainedFamily B y r) v =
      familyQuadratic B (v-((1-r)*⟪familyOperator B y,v⟫_ℝ/familyQuadratic B y) • y) := by
  unfold familyQuadratic
  apply Finset.sum_congr rfl
  intro i _
  simp only [retainedFamily, inner_sub_left, real_inner_smul_left,
    inner_sub_right, real_inner_smul_right]
  congr 1
  dsimp only [familyQuadratic]
  ring

private theorem familyTrace_retainedFamily (B : Fin d → E) (y : E) {r : ℝ}
    (hq : 0 < familyQuadratic B y) :
    familyTrace (retainedFamily B y r) =
      familyTrace B - (1-r^2)*‖familyOperator B y‖^2/familyQuadratic B y := by
  let q := familyQuadratic B y
  let w := familyOperator B y
  let D := (1-r)/q
  have hs : familyTrace (retainedFamily B y r) =
      familyTrace B - 2*D*⟪w,w⟫_ℝ + (D^2*‖w‖^2)*q := by
    change _ = _ - 2*D*⟪familyOperator B y,w⟫_ℝ + (D^2*‖w‖^2)*familyQuadratic B y
    rw [familyOperator_inner]
    simp only [familyTrace, familyQuadratic, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [retainedFamily, norm_sub_sq_real, real_inner_smul_right, norm_smul,
      mul_pow, Real.norm_eq_abs, sq_abs]
    change ‖B i‖^2 - 2*(((1-r)*⟪B i,y⟫_ℝ/q)*⟪B i,w⟫_ℝ) +
        ((1-r)*⟪B i,y⟫_ℝ/q)^2*‖w‖^2 = _
    dsimp only [D]
    ring
  rw [hs, real_inner_self_eq_norm_sq]
  change _ - _ + _ = _ - (1-r^2)*‖w‖^2/q
  dsimp only [D]
  field_simp [show q ≠ 0 from hq.ne']
  ring

private theorem penalizedWeight_retainedFamily (s : ℝ) (B : Fin d → E) (y x : E)
    (hq : 0 < familyQuadratic B y) {r : ℝ} (hr : 0 < r) :
    Real.exp ((1-r^2)*(2*Real.pi*s^2*‖familyOperator B y‖^2/familyQuadratic B y -
      Real.pi*⟪x,y⟫_ℝ^2/(r^2*familyQuadratic B y))) * penalizedWeight s B x ≤
      penalizedWeight s (retainedFamily B y r) x := by
  let q := familyQuadratic B y
  let w := familyOperator B y
  let k := ⟪x,y⟫_ℝ
  let C := (1-r^2)*(2*Real.pi*s^2*‖w‖^2/q - Real.pi*k^2/(r^2*q))
  change Real.exp C * penalizedWeight s B x ≤ _
  apply le_ciInf
  intro v
  let b := ⟪w,v⟫_ℝ
  let h := (1-r)*(b+k/r)/q
  have hp := penalizedWeight_le_witness s B x (v-h • y)
  apply (mul_le_mul_of_nonneg_left hp (Real.exp_pos C).le).trans_eq
  rw [← Real.exp_add, familyTrace_retainedFamily B y hq, familyQuadratic_retainedFamily,
    familyQuadratic_along, familyQuadratic_along, inner_sub_right, real_inner_smul_right]
  congr 1
  change C + (-2*Real.pi*s^2*familyTrace B - 2*Real.pi*(⟪x,v⟫_ℝ-h*k) +
      Real.pi*(familyQuadratic B v-2*h*b+h^2*q)) =
    -2*Real.pi*s^2*(familyTrace B-(1-r^2)*‖w‖^2/q) - 2*Real.pi*⟪x,v⟫_ℝ +
      Real.pi*(familyQuadratic B v-2*((1-r)*b/q)*b+((1-r)*b/q)^2*q)
  dsimp only [C,h]
  field_simp [show q ≠ 0 from hq.ne', hr.ne']
  ring

/-- For `s > 0`, let `B` maximize the trace-penalized Gaussian mass. The second moment
`∑_z w_B(z)⟨z, y⟩²` of its penalized weights is at least `2s²‖familyOperator B y‖²`
times the mass. -/
theorem maximizer_centered_second_ge (hs : 0 < s) (B : Fin d → E)
    (hbest : ∀ C : Fin d → E, penalizedGaussianMass T s C ≤ penalizedGaussianMass T s B) (y : E) :
    (2*s^2*‖familyOperator B y‖^2) * penalizedGaussianMass T s B ≤
      ∑' z, penalizedWeight s B (basisIntegerMap T z)*⟪basisIntegerMap T z,y⟫_ℝ^2 := by
  let q := familyQuadratic B y
  by_cases hq : 0 < q
  · let w z := penalizedWeight s B (basisIntegerMap T z)
    let k z := ⟪basisIntegerMap T z,y⟫_ℝ
    let cst := (2*s^2*‖familyOperator B y‖^2) * penalizedGaussianMass T s B
    have hb (r : ℝ) (hr : r ∈ Ioo (0:ℝ) 1) : cst*r^2 ≤ ∑' z, w z*(k z)^2 := by
      have hR : 0 < 1-r^2 := by
        nlinarith [mul_pos (sub_pos.mpr hr.2) (show 0 < 1+r by linarith [hr.1])]
      let L := (1-r^2)*2*Real.pi*s^2*‖familyOperator B y‖^2/q
      let c := (1-r^2)*Real.pi/(r^2*q)
      have hc : 0 < c := div_pos (mul_pos hR Real.pi_pos) (mul_pos (sq_pos_of_pos hr.1) hq)
      let w' z := penalizedWeight s (retainedFamily B y r) (basisIntegerMap T z)
      have hp (z : Fin n → ℤ) : (1+L)*w z - c*(w z*(k z)^2) ≤ w' z := by
        have he := Real.add_one_le_exp (L-c*(k z)^2)
        have hmul := mul_le_mul_of_nonneg_right he
          (penalizedWeight_nonneg s B (basisIntegerMap T z))
        have hcon := penalizedWeight_retainedFamily s B y (basisIntegerMap T z) hq hr.1
        have hEq : L-c*(k z)^2 =
            (1-r^2)*(2*Real.pi*s^2*‖familyOperator B y‖^2/q - Real.pi*(k z)^2/(r^2*q)) := by
          dsimp only [L,c]
          ring
        calc
          _ = (L-c*(k z)^2+1)*w z := by ring
          _ ≤ Real.exp (L-c*(k z)^2)*w z := hmul
          _ ≤ _ := by rw [hEq]; exact hcon
      have hw : Summable w := summable_penalizedWeight T hs B
      have h2 : Summable (fun z => w z*(k z)^2) := summable_penalized_second T hs B y
      have hsum := ((hw.mul_left (1+L)).sub (h2.mul_left c)).tsum_le_tsum hp
        (summable_penalizedWeight T hs (retainedFamily B y r))
      rw [(hw.mul_left _).tsum_sub (h2.mul_left _), tsum_mul_left, tsum_mul_left] at hsum
      have hred : (1+L)*penalizedGaussianMass T s B-c*(∑' z, w z*(k z)^2) ≤
          penalizedGaussianMass T s B := hsum.trans (hbest _)
      have hEq : c * (2*s^2*‖familyOperator B y‖^2*r^2) = L := by
        dsimp only [c,L]
        field_simp [hr.1.ne', hq.ne']
      apply le_of_mul_le_mul_left _ hc
      have hleft : c*(cst*r^2) = L*penalizedGaussianMass T s B := by
        dsimp only [cst]
        calc
          _ = (c * (2*s^2*‖familyOperator B y‖^2*r^2)) * penalizedGaussianMass T s B := by ring
          _ = _ := by rw [hEq]
      rw [hleft]
      linarith
    have hn : NeBot (𝓝[Ioo (0:ℝ) 1] (1:ℝ)) := right_nhdsWithin_Ioo_neBot zero_lt_one
    have ht : Tendsto (fun r : ℝ => cst*r^2) (𝓝[Ioo (0:ℝ) 1] (1:ℝ)) (𝓝 cst) := by
      have hc : Continuous (fun r : ℝ => cst*r^2) := by fun_prop
      have ht' := (hc.continuousAt (x:=(1:ℝ))).continuousWithinAt (s:=Ioo (0:ℝ) 1)
      change Tendsto (fun r : ℝ => cst*r^2) (𝓝[Ioo (0:ℝ) 1] (1:ℝ))
        (𝓝 (cst*(1:ℝ)^2)) at ht'
      simpa only [one_pow,mul_one] using ht'
    exact le_of_tendsto (hx:=hn) ht
      (Filter.mem_of_superset self_mem_nhdsWithin (fun r hr => hb r hr))
  · have h0 : familyQuadratic B y = 0 := le_antisymm (not_lt.mp hq)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    rw [familyOperator_zero_of_familyQuadratic_zero B y h0, norm_zero]
    simpa using (tsum_nonneg (fun z => mul_nonneg
      (penalizedWeight_nonneg s B (basisIntegerMap T z))
      (sq_nonneg ⟪basisIntegerMap T z,y⟫_ℝ)))

end HadamardCount.LatticePoints
