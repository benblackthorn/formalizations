module

import BHT1Escape

public import BHT4UnitaryCarrier
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Order.Filter.AtTopBot.Tendsto
public import Mathlib.Algebra.Module.NatInt

public section

/- The sequence of unit directions is selected once, before quantifying
   the real parameter. Only the integer powers depend on that parameter. -/
namespace BHT4Block.Physical

open Filter
open NormedSpace (exp exp_continuous)
open scoped Topology Matrix.Norms.Operator

open Butson.TensorScale.Micro (rounded)

private theorem signed_in {H : Subgroup Full} {Y : Space}
    (h : exp Y ∈ carrier H) (m : ℤ) : exp ((m : ℝ) • Y) ∈ carrier H := by
  have nonneg (k : ℕ) : exp ((k : ℝ) • Y) ∈ carrier H := by
    rw [Nat.cast_smul_eq_nsmul (R := ℝ), Matrix.exp_nsmul]
    induction k with
    | zero => rw [pow_zero]; exact ⟨1,H.one_mem,rfl⟩
    | succ n ih => rw [pow_succ]; exact mul_mem H _ ih _ h
  cases m with
  | ofNat n =>
    change exp (((n : ℤ) : ℝ) • Y) ∈ carrier H
    rw [Int.cast_natCast]
    exact nonneg n
  | negSucc n =>
    change exp (((-((n+1 : ℕ) : ℤ) : ℤ) : ℝ) • Y) ∈ carrier H
    rw [Int.cast_neg, Int.cast_natCast, neg_smul, Matrix.exp_neg]
    exact inv_mem H _ (nonneg (n+1))

/-- The matrix generates a one-parameter subgroup contained in the given image. -/
@[expose] def direction (H : Subgroup Full) (V : Space) : Prop :=
  ∀ t : ℝ, exp (t • V) ∈ carrier H

private theorem limiting_direction {H : Subgroup Full} (hc : IsClosed (carrier H))
    {x : ℕ → Space} (hit : ∀ k, exp (x k) ∈ carrier H)
    (nz : ∀ k, x k ≠ 0) (small : Tendsto x atTop (𝓝 0))
    {V : Space} (unit : Tendsto (fun k => ‖x k‖⁻¹ • x k) atTop (𝓝 V)) :
    direction H V := by
  intro t
  have pos (k : ℕ) : 0 < ‖x k‖ := norm_pos_iff.mpr (nz k)
  have sz : Tendsto (fun k => ‖x k‖) atTop (𝓝 0) := by
    simpa only [norm_zero] using small.norm
  have limit := (rounded (fun k => ‖x k‖) pos sz t).smul unit
  have eq : (fun k => ((⌊t / ‖x k‖⌋ : ℝ) * ‖x k‖) • (‖x k‖⁻¹ • x k)) =
      (fun k => (⌊t / ‖x k‖⌋ : ℝ) • x k) := by
    funext k
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ (pos k).ne', mul_one]
  rw [eq] at limit
  apply hc.mem_of_tendsto ((exp_continuous.tendsto (t • V)).comp limit)
  exact Eventually.of_forall (fun k => signed_in (hit k) ⌊t / ‖x k‖⌋)

theorem noSmallComplement (H : Subgroup Full) (hc : IsClosed (carrier H))
    (M : Submodule ℝ Space) (apart : ∀ V ∈ M, direction H V → V = 0) :
    ∀ᶠ Y in 𝓝 (0 : Space), Y ∈ M → exp Y ∈ carrier H → Y = 0 := by
  let : FiniteDimensional ℝ Space := FiniteDimensional.trans ℝ ℂ Space
  let : ProperSpace Space := FiniteDimensional.proper ℝ Space
  let bad : Set Space := {Y | Y ∈ M ∧ exp Y ∈ carrier H ∧ Y ≠ 0}
  by_contra no
  have adherent : (0 : Space) ∈ closure bad := by
    apply mem_closure_iff_frequently.mpr
    intro outside
    apply no
    refine outside.mono ?_
    intro Y avoid hm he
    by_contra nz
    exact avoid ⟨hm,he,nz⟩
  have : FirstCountableTopology Space := UniformSpace.firstCountableTopology Space
  obtain ⟨x,hx,small⟩ := mem_closure_iff_seq_limit.mp adherent
  have nz (k : ℕ) : x k ≠ 0 := (hx k).2.2
  let u (k : ℕ) := ‖x k‖⁻¹ • x k
  have unit (k : ℕ) : u k ∈ Metric.sphere (0 : Space) 1 := by
    apply mem_sphere_zero_iff_norm.mpr
    change ‖(‖x k‖⁻¹) • x k‖ = 1
    rw [norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_pos_iff.mpr (nz k)).ne']
  obtain ⟨V,hV,φ,mono,lim⟩ := (isCompact_sphere (0 : Space) 1).tendsto_subseq unit
  have mem : V ∈ M := M.isClosed_of_finiteDimensional.mem_of_tendsto lim
    (Eventually.of_forall fun k => M.smul_mem ‖x (φ k)‖⁻¹ (hx (φ k)).1)
  have dir : direction H V := limiting_direction hc (x := x ∘ φ)
    (fun k => (hx (φ k)).2.1) (fun k => nz (φ k)) (small.comp mono.tendsto_atTop) lim
  have size := mem_sphere_zero_iff_norm.mp hV
  rw [apart V mem dir, norm_zero] at size
  exact zero_ne_one size

end BHT4Block.Physical
