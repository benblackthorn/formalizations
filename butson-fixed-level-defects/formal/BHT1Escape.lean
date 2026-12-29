module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Sequences
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Algebra.Module.NatInt
import Mathlib.Algebra.Order.Floor.Ring

public section

/- The sequence of unit directions is selected once, before quantifying
   the real parameter. Only the integer powers depend on that parameter. -/
namespace Butson.TensorScale.Micro

open Filter
open NormedSpace (exp exp_continuous)
open scoped Topology Matrix.Norms.Operator

variable {J : Type} [Fintype J] [DecidableEq J] [Nonempty J]
  {G : Type*} [Group G]
local notation "MX" => Matrix J J ℂ

/- Work with the actual hom image, not a subgroup of some other
   dimension. Closedness enters only at the limiting direction. -/
/-- Set of matrices attained by the representation, with group elements forgotten. -/
@[expose] def carrier (H : G →* MX) : Set MX := Set.range H

omit [Nonempty J] in
theorem one_mem (H : G →* MX) : 1 ∈ carrier H := ⟨1,map_one H⟩

omit [Nonempty J] in
theorem mul_mem (H : G →* MX) :
    ∀ X ∈ carrier H, ∀ Y ∈ carrier H, X * Y ∈ carrier H := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
  exact ⟨x*y,map_mul H x y⟩

omit [Nonempty J] in
theorem inv_mem (H : G →* MX) : ∀ X ∈ carrier H, X⁻¹ ∈ carrier H := by
  rintro _ ⟨x,rfl⟩
  refine ⟨x⁻¹,?_⟩
  symm
  apply Matrix.inv_eq_right_inv
  rw [← map_mul,mul_inv_cancel,map_one]

theorem rounded (r : ℕ → ℝ) (hr : ∀ k, 0 < r k)
    (small : Tendsto r atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun k => (⌊t / r k⌋ : ℝ) * r k) atTop (𝓝 t) := by
  have c : Tendsto (fun _ : ℕ => t) atTop (𝓝 t) := tendsto_const_nhds
  have lo : Tendsto (fun k => t - r k) atTop (𝓝 t) := by
    simpa only [sub_zero] using c.sub small
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le lo c
  · intro k
    calc
      t - r k = (t / r k - 1) * r k := by
        rw [sub_mul, div_mul_cancel₀ _ (hr k).ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (Int.sub_one_lt_floor _).le (hr k).le
  · intro k
    exact (le_div_iff₀ (hr k)).mp (Int.floor_le _)

omit [Nonempty J] in
private theorem signed_in {H : G →* MX} {Y : MX}
    (h : exp Y ∈ carrier H) (m : ℤ) : exp ((m : ℝ) • Y) ∈ carrier H := by
  have nonneg (k : ℕ) : exp ((k : ℝ) • Y) ∈ carrier H := by
    rw [Nat.cast_smul_eq_nsmul (R := ℝ), Matrix.exp_nsmul]
    induction k with
    | zero => rw [pow_zero]; exact one_mem H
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

/-- The full exponential line in direction `V` lies in the representation image. -/
@[expose] def direction (H : G →* MX) (V : MX) : Prop :=
  ∀ t : ℝ, exp (t • V) ∈ carrier H

omit [Nonempty J] in
private theorem limiting_direction {H : G →* MX} (hc : IsClosed (carrier H))
    {x : ℕ → MX} (hit : ∀ k, exp (x k) ∈ carrier H)
    (nz : ∀ k, x k ≠ 0) (small : Tendsto x atTop (𝓝 0))
    {V : MX} (unit : Tendsto (fun k => ‖x k‖⁻¹ • x k) atTop (𝓝 V)) :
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

omit [Nonempty J] in
theorem noSmallComplement (H : G →* MX) (hc : IsClosed (carrier H))
    (M : Submodule ℝ MX) (apart : ∀ V ∈ M, direction H V → V = 0) :
    ∀ᶠ Y in 𝓝 (0 : MX), Y ∈ M → exp Y ∈ carrier H → Y = 0 := by
  let : FiniteDimensional ℝ MX := FiniteDimensional.trans ℝ ℂ MX
  let : ProperSpace MX := FiniteDimensional.proper ℝ MX
  let bad : Set MX := {Y | Y ∈ M ∧ exp Y ∈ carrier H ∧ Y ≠ 0}
  by_contra no
  have adherent : (0 : MX) ∈ closure bad := by
    apply mem_closure_iff_frequently.mpr
    intro outside
    apply no
    refine outside.mono ?_
    intro Y avoid hm he
    by_contra nz
    exact avoid ⟨hm,he,nz⟩
  have : FirstCountableTopology MX := UniformSpace.firstCountableTopology MX
  obtain ⟨x,hx,small⟩ := mem_closure_iff_seq_limit.mp adherent
  have nz (k : ℕ) : x k ≠ 0 := (hx k).2.2
  let u (k : ℕ) := ‖x k‖⁻¹ • x k
  have unit (k : ℕ) : u k ∈ Metric.sphere (0 : MX) 1 := by
    apply mem_sphere_zero_iff_norm.mpr
    change ‖(‖x k‖⁻¹) • x k‖ = 1
    rw [norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_pos_iff.mpr (nz k)).ne']
  obtain ⟨V,hV,φ,mono,lim⟩ := (isCompact_sphere (0 : MX) 1).tendsto_subseq unit
  have mem : V ∈ M := M.isClosed_of_finiteDimensional.mem_of_tendsto lim
    (Eventually.of_forall fun k => M.smul_mem ‖x (φ k)‖⁻¹ (hx (φ k)).1)
  have dir : direction H V := limiting_direction hc (x := x ∘ φ)
    (fun k => (hx (φ k)).2.1) (fun k => nz (φ k)) (small.comp mono.tendsto_atTop) lim
  have size := mem_sphere_zero_iff_norm.mp hV
  rw [apart V mem dir, norm_zero] at size
  exact zero_ne_one size

end Butson.TensorScale.Micro
