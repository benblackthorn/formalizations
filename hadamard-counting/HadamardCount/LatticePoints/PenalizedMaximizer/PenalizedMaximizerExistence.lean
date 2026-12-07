/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.LatticePoints.PenalizedMaximizer.PenalizedMaximizerWeights
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Attainment of penalized Gaussian mass above one

`penalizedGaussianMass T s B = ∑_z w_B(Tz)` is the trace-penalized Gaussian mass of the
lattice of `T` for the family `B`. For `s > 0`, a summable bound on the weights makes the
mass upper semicontinuous in `B`. The trace penalty bounds the set of families with mass
above one. If that set is nonempty, the mass attains its maximum.
-/

public section

noncomputable section
open Set Filter
open scoped InnerProductSpace Topology Real
namespace HadamardCount.LatticePoints

private theorem compact_upper_max {P : Type*} [TopologicalSpace P] {S : Set P} (hS : IsCompact S)
    (hne : S.Nonempty) (f : P → ℝ) (hf : UpperSemicontinuous f) :
    ∃ p ∈ S, ∀ x ∈ S, f x ≤ f p := by
  classical
  by_contra! h
  let U := fun p : S => f ⁻¹' Iio (f p)
  have hcov : S ⊆ ⋃ p:S, U p := by
    intro x hx
    obtain ⟨y,hy,hl⟩ := h x hx
    exact mem_iUnion.mpr ⟨⟨y,hy⟩, hl⟩
  obtain ⟨k, hcover⟩ := hS.elim_finite_subcover U (fun p => hf.isOpen_preimage (f p)) hcov
  have hpoint (x:S) : ∃j∈k, f x < f (j:S) := by
    simpa only [U, mem_iUnion, mem_preimage, mem_Iio, exists_prop] using hcover x.2
  obtain ⟨j,hj,_⟩ := hpoint ⟨hne.choose,hne.choose_spec⟩
  obtain ⟨p,hp,hm⟩ := k.exists_max_image (fun x:S => f x) ⟨j,hj⟩
  obtain ⟨q,hq,hl⟩ := hpoint p
  exact (not_lt_of_ge (hm q hq)) hl

private theorem upperSemicontinuous_tsum_dominated {P I : Type*} [TopologicalSpace P]
    (f : I → P → ℝ) (U : I → ℝ) (hU : Summable U)
    (hf : ∀ i, UpperSemicontinuous (f i)) (hbound : ∀ i x, ‖f i x‖ ≤ U i) :
    UpperSemicontinuous (fun x => ∑' i, f i x) := by
  classical
  intro x b hb
  let ε := (b - ∑' i, f i x)/3
  have hε : 0 < ε := by dsimp [ε]; linarith
  have he := (Metric.tendstoUniformly_iff.mp (tendstoUniformly_tsum hU hbound)) ε hε
  obtain ⟨k,hk⟩ := he.exists
  let p := fun x:P => ∑ i ∈ k, f i x
  have hp : UpperSemicontinuous p := upperSemicontinuous_sum (fun i _ => hf i)
  have hv := hp x (p x+ε) (by linarith : p x < p x+ε)
  filter_upwards [hv] with y hy
  have hdx := hk x
  have hdy := hk y
  rw [Real.dist_eq] at hdx hdy
  change |(∑' i, f i x)-p x| < ε at hdx
  change |(∑' i, f i y)-p y| < ε at hdy
  have hxa := (abs_lt.mp hdx).1
  have hya := (abs_lt.mp hdy).2
  change p y < _ at hy
  dsimp only [ε] at *
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n d : ℕ}
variable (T : (Fin n → ℝ) ≃L[ℝ] E) (s : ℝ)

/-- The trace-penalized Gaussian mass `∑_z w_B(Tz)` of the lattice of `T`, with
`w_B = penalizedWeight s B`. -/
@[expose]
def penalizedGaussianMass (B : Fin d → E) : ℝ :=
  ∑' z, penalizedWeight s B (basisIntegerMap T z)

private def basisLaplaceSum : ℝ := ∑' z, Real.exp (-(2*Real.pi*s)*‖basisIntegerMap T z‖)

theorem upperSemicontinuous_penalizedGaussianMass (hs : 0 < s) :
    UpperSemicontinuous (penalizedGaussianMass T s (d:=d)) := by
  refine upperSemicontinuous_tsum_dominated _ _
    (summable_basis_exponential T (by positivity : 0 < 2*Real.pi*s))
    (fun z => upperSemicontinuous_penalizedWeight s _) ?_
  intro z B
  rw [Real.norm_of_nonneg (penalizedWeight_nonneg _ _ _)]
  refine (penalizedWeight_envelope hs B _).trans ?_
  apply mul_le_of_le_one_left (Real.exp_pos _).le
  rw [Real.exp_le_one_iff]
  have h := mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg s)) (familyTrace_nonneg B)
  linarith

private theorem penalizedGaussianMass_trace_bound (hs : 0 < s) (B : Fin d → E) :
    penalizedGaussianMass T s B ≤ Real.exp (-Real.pi*s^2*familyTrace B) * basisLaplaceSum T s := by
  unfold penalizedGaussianMass basisLaplaceSum
  rw [← tsum_mul_left]
  exact (summable_penalizedWeight T hs B).tsum_le_tsum (fun _ => penalizedWeight_envelope hs B _)
    ((summable_basis_exponential T (by positivity : 0<2*Real.pi*s)).mul_left _)

/-- For `s > 0`, if a family `A` has penalized Gaussian mass above one, the mass attains
its maximum at a family `B` with mass above one. -/
theorem penalizedGaussianMass_attains_of_isotropic [FiniteDimensional ℝ E] (hs : 0 < s)
    (A : Fin d → E) (hA : 1 < penalizedGaussianMass T s A) :
    ∃ B : Fin d → E, 1 < penalizedGaussianMass T s B ∧ ∀ V : Fin d → E,
      penalizedGaussianMass T s V ≤ penalizedGaussianMass T s B := by
  let C := basisLaplaceSum T s
  let k := Real.pi*s^2
  have hk : 0 < k := by dsimp only [k]; positivity
  let R := max (familyTrace A) (C/k)
  let S := {B : Fin d → E | familyTrace B ≤ R}
  have hmA : A ∈ S := by change familyTrace A ≤ max (familyTrace A) (C/k); exact le_max_left _ _
  have hc : IsCompact S := by
    have hcont : Continuous (familyTrace (E:=E) (d:=d)) := by unfold familyTrace; fun_prop
    refine (isCompact_closedBall (0 : Fin d → E) (Real.sqrt R)).of_isClosed_subset
      (isClosed_le hcont continuous_const) ?_
    intro B hB
    rw [Metric.mem_closedBall, dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg R)).mpr
    intro i
    apply Real.le_sqrt_of_sq_le
    have h := Finset.single_le_sum (f:=fun j => ‖B j‖^2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i)
    exact h.trans hB
  obtain ⟨B,hB,hmax⟩ :=
    compact_upper_max hc ⟨A,hmA⟩ _ (upperSemicontinuous_penalizedGaussianMass T s hs)
  have hB1 := hA.trans_le (hmax A hmA)
  refine ⟨B,hB1,fun V => ?_⟩
  by_cases h : V ∈ S
  · exact hmax V h
  · have ht : R < familyTrace V := lt_of_not_ge h
    have hc' := (le_max_right (familyTrace A) (C/k)).trans_lt ht
    have hCV : C < familyTrace V*k := (div_lt_iff₀ hk).mp hc'
    have hexp := Real.add_one_le_exp (k*familyTrace V)
    have hCexp : C ≤ Real.exp (k*familyTrace V) := by nlinarith
    apply (penalizedGaussianMass_trace_bound T s hs V).trans
    change Real.exp (-Real.pi*s^2*familyTrace V) * C ≤ _
    calc
      _ ≤ Real.exp (-(k*familyTrace V)) * Real.exp (k*familyTrace V) := by
        rw [show -Real.pi*s^2*familyTrace V = -(k*familyTrace V) by dsimp [k]; ring]
        exact mul_le_mul_of_nonneg_left hCexp (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      _ ≤ _ := hB1.le

end HadamardCount.LatticePoints
