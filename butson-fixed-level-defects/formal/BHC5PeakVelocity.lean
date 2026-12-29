module

public import BHC5DetQuadratic
public import BHC5TraceQuadratic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Topology.NhdsWithin

import BHC5DetTangent
import BHC5SkewTangent
import BHC5SignedPower
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Constructions.SumProd

public section

/-! Pointwise signed Gaussian limit from a first-order chart. This uses
no exponential parametrization and no second derivative of the curve.
The determinant-one germ is explicit; a finite determinant image can
supply it by continuity at I. No integration or uniformity is asserted. -/

noncomputable section
open Filter
open scoped Topology
namespace Butson.SheetMeasure

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem meanTrace_deficit (B : Matrix ι ι ℂ) (s : ℂ)
    (unit : Matrix.det (1 + s • B) = 1) :
    meanTrace (1 + s • B) - 1 = -(s ^ 2) * (detTail B s / (Fintype.card ι : ℂ)) := by
  have dz : detSlope B s * s = 0 :=
    add_left_cancel (((det_expansion B s).symm.trans unit).trans (add_zero _).symm)
  have tr : Matrix.trace (1 + s • B) = (Fintype.card ι : ℂ) - s ^ 2 * detTail B s := by
    rw [Matrix.trace_add, Matrix.trace_one, Matrix.trace_smul, smul_eq_mul]
    calc
      _ = (Fintype.card ι : ℂ) - s ^ 2 * detTail B s + detSlope B s * s := by
        unfold detSlope
        ring
      _ = _ := by rw [dz, add_zero]
  have nz : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt Fintype.card_pos)
  rw [meanTrace, tr]
  field_simp
  ring

theorem normalized_tail {X : Matrix ι ι ℂ}
    (skew : X.conjTranspose = -X) (traceless : X.trace = 0) :
    detTail X 0 / (Fintype.card ι : ℂ) = (curvature X : ℂ) := by
  have h := detTail_zero X
  rw [traceless, skew_trace skew, pow_two, mul_zero, zero_sub, neg_neg] at h
  rw [curvature, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_natCast, ← h]
  have nz : (Fintype.card ι : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt Fintype.card_pos)
  field_simp

theorem peak_velocity (γ : ℝ → Matrix ι ι ℂ) (X : Matrix ι ι ℂ)
    (base : γ 0 = 1)
    (velocity : Tendsto (fun s : ℝ => (s : ℂ)⁻¹ • (γ s - γ 0))
      (𝓝[≠] (0 : ℝ)) (𝓝 X))
    (unitary : ∀ᶠ s in 𝓝[≠] (0 : ℝ), γ s * (γ s).conjTranspose = 1)
    (detone : ∀ᶠ s in 𝓝[≠] (0 : ℝ), (γ s).det = 1)
    (t : ℕ → ℝ) (shrink : Tendsto t atTop (𝓝[≠] (0 : ℝ)))
    (scale : ∀ᶠ (r : ℕ) in atTop, (r : ℝ) * (t r) ^ 2 = 1) :
    Tendsto (fun r : ℕ => (r : ℂ) * (meanTrace (γ (t r)) - 1)) atTop
      (𝓝 ((-curvature X : ℝ) : ℂ)) ∧
    Tendsto (fun r : ℕ => meanTrace (γ (t r)) ^ r) atTop (𝓝 (Real.exp (-curvature X) : ℂ)) ∧
      0 < Real.exp (-curvature X) := by
  have skew := unitary_tangent_skew γ X base velocity unitary
  have tr : X.trace = 0 := finite_det_trace γ X base velocity {1} (Set.finite_singleton _)
    (detone.mono (fun _ h => h))
  let B := fun s : ℝ => (s : ℂ)⁻¹ • (γ s - γ 0)
  have hz : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa only [Complex.ofReal_zero] using (Complex.continuous_ofReal.tendsto 0)
  have tail : Tendsto (fun s : ℝ => detTail (B s) (s : ℂ))
      (𝓝[≠] (0 : ℝ)) (𝓝 (detTail X 0)) :=
    (continuous_detTail.tendsto (X, (0 : ℂ))).comp (velocity.prodMk_nhds hz)
  have lim := ((tail.comp shrink).div_const (Fintype.card ι : ℂ)).neg
  rw [normalized_tail skew tr, ← Complex.ofReal_neg] at lim
  have nz : ∀ᶠ s in 𝓝[≠] (0 : ℝ), s ≠ 0 :=
    eventually_mem_nhdsWithin (s := ({(0 : ℝ)} : Set ℝ)ᶜ)
  have data : Tendsto (fun r : ℕ => (r : ℂ) * (meanTrace (γ (t r)) - 1)) atTop
      (𝓝 ((-curvature X : ℝ) : ℂ)) := by
    refine lim.congr' ((scale.and (shrink.eventually (nz.and detone))).mono ?_)
    rintro r ⟨hr, ht, unit⟩
    have hr' : (r : ℂ) * (t r : ℂ) ^ 2 = 1 := by
      have hc := congrArg Complex.ofRealHom hr
      rw [map_mul, map_natCast, map_pow, map_one] at hc
      exact hc
    have he : 1 + (t r : ℂ) • B (t r) = γ (t r) := by
      unfold B
      rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr ht), one_smul,
        base, add_comm, sub_add_cancel]
    change -(detTail (B (t r)) (t r : ℂ) / (Fintype.card ι : ℂ)) =
      (r : ℂ) * (meanTrace (γ (t r)) - 1)
    rw [← he] at unit ⊢
    rw [meanTrace_deficit _ _ unit, ← mul_assoc, mul_neg, hr', neg_one_mul]
  exact ⟨data, signed_gaussian data⟩

end Butson.SheetMeasure
end
