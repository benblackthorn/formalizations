-- Modified for the Hadamard counting supplement to state total mass and monotonicity without extra premises.
-- Modified for the Hadamard counting supplement to resolve Lean build warnings.
-- Redundant public imports removed for the Hadamard counting supplement.
-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Mathlib
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Submission.Commons.Measure.Integral.integrable_rexp_neg_mul_sq_norm

@[expose] public section

open Module MeasureTheory
open scoped Real BigOperators Pointwise
set_option autoImplicit false

/-!
# Gaussian mass on a finite-dimensional Euclidean space

For a real scalar `s`, `γ_s(S)` integrates the Gaussian density `x ↦ exp (-π ‖x‖²)` over
`{x | s • x ∈ S}`, with `γ = γ₁`. The module gives its total mass, monotonicity,
and transformation under dilations and linear isometric equivalences.
-/

namespace Submission.GaussianMeasure

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Integrate `x ↦ exp (-π ‖x‖²)` over the preimage of a set under scaling by `s`. -/
noncomputable def gammaMass (s : ℝ) (S : Set E) : ℝ :=
  ∫ x in {y : E | s • y ∈ S}, rexp (-Real.pi * ‖x‖ ^ 2)

/-- Total Gaussian mass of the space is `1`. -/
lemma gammaMass_univ (s : ℝ) : gammaMass s (Set.univ : Set E) = 1 := by
  dsimp [gammaMass]
  have hset : {y : E | s • y ∈ Set.univ} = Set.univ := by ext; simp
  rw [hset]
  rw [MeasureTheory.setIntegral_univ]
  have h := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := E) (b := Real.pi) Real.pi_pos
  rw [h]
  have hfin : Module.finrank ℝ E = n := by simp
  rw [hfin]
  rw [div_self Real.pi_ne_zero]
  rw [Real.one_rpow]

/-- `γ₁(S) = ∫_S e^{-π‖x‖²} dx` when `1 • y ∈ S ↔ y ∈ S`. -/
lemma gammaMass_one (S : Set E) : gammaMass 1 S = ∫ x in S, rexp (-Real.pi * ‖x‖ ^ 2) := by
  dsimp [gammaMass]
  congr 1
  ext x
  simp

/-- `γ_s` is monotone in the set (the density is nonnegative). -/
lemma gammaMass_mono_set (s : ℝ) {A B : Set E} (hAB : A ⊆ B) :
    gammaMass s A ≤ gammaMass s B := by
  dsimp [gammaMass]
  refine MeasureTheory.setIntegral_mono_set ?_ ?_ ?_
  · exact (Commons.Measure.Integral.integrable_rexp_neg_mul_sq_norm (V := E) Real.pi Real.pi_pos).integrableOn
  · refine Filter.Eventually.of_forall ?_
    intro x
    exact (Real.exp_pos _).le
  · refine Filter.Eventually.of_forall ?_
    intro x hx
    exact hAB hx


/-- Scale identity: `γ_{1/t}(K) = ∫_{t•K} e^{-π‖x‖²}` for `t ≠ 0`. -/
lemma gammaMass_inv_smul_set (t : ℝ) (ht : t ≠ 0) (K : Set E) :
    gammaMass (1 / t) K = ∫ x in t • K, rexp (-Real.pi * ‖x‖ ^ 2) := by
  have hset : {y : E | (1 / t) • y ∈ K} = t • K := by
    ext y
    constructor
    · intro hy
      rw [Set.mem_smul_set]
      refine ⟨(1 / t) • y, hy, ?_⟩
      rw [smul_smul]
      field_simp [ht]
      simp
    · intro hy
      rw [Set.mem_smul_set] at hy
      rcases hy with ⟨k, hk, hyk⟩
      rw [← hyk]
      rw [Set.mem_ofPred_eq]
      rw [smul_smul]
      field_simp [ht]
      simpa using hk
  dsimp [gammaMass]
  rw [hset]

end Submission.GaussianMeasure


/-!
## Gaussian mass under a linear isometric equivalence

For a linear isometric equivalence `e : X ≃ₗᵢ[ℝ] Y` of finite-dimensional
real inner-product spaces, Gaussian mass of a set in `Y` equals the mass of its
preimage in `X`. The equivalence preserves volume and the norm.
-/

section Generic

variable {X Y : Type*} [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [MeasurableSpace Y] [BorelSpace Y]
    [FiniteDimensional ℝ Y]

/-- Gaussian mass on an arbitrary finite-dimensional real inner product space. -/
noncomputable def gammaMassGen (s : ℝ) (K : Set X) : ℝ :=
  ∫ x in {y : X | s • y ∈ K}, rexp (-Real.pi * ‖x‖ ^ 2)

/-- The Gaussian mass is invariant under (linear) isometries:
`γ(s, A)` in `Y` equals `γ(s, e⁻¹A)` in `X` for `e : X ≃ₗᵢ Y`. -/
lemma gammaMassGen_transport (e : X ≃ₗᵢ[ℝ] Y) (s : ℝ) (A : Set Y) :
    gammaMassGen s A = gammaMassGen (X := X) s (e ⁻¹' A) := by
  have hmp : MeasurePreserving (e : X → Y) volume volume := e.measurePreserving
  have hemb : MeasurableEmbedding (e : X → Y) :=
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  let h : Y → ℝ := fun y => rexp (-Real.pi * ‖y‖ ^ 2)
  have hpre : (e : X → Y) ⁻¹' {y : Y | s • y ∈ A} = {x : X | s • x ∈ e ⁻¹' A} := by
    ext x
    constructor
    · intro hx
      change s • (e x) ∈ A at hx
      change e (s • x) ∈ A
      have hlin : e (s • x) = s • e x := (e : X →ₗ[ℝ] Y).map_smul s x
      rw [← hlin] at hx
      exact hx
    · intro hx
      change e (s • x) ∈ A at hx
      change s • (e x) ∈ A
      have hlin : e (s • x) = s • e x := (e : X →ₗ[ℝ] Y).map_smul s x
      rw [hlin] at hx
      exact hx
  have hfun : (fun x : X => h (e x)) = fun x : X => rexp (-Real.pi * ‖x‖ ^ 2) := by
    funext x
    dsimp [h]
    congr 1
    rw [e.norm_map]
  have h1 := hmp.setIntegral_preimage_emb hemb h {y : Y | s • y ∈ A}
  calc
    gammaMassGen s A = ∫ y in {y : Y | s • y ∈ A}, h y := rfl
    _ = ∫ x in (e : X → Y) ⁻¹' {y : Y | s • y ∈ A}, h (e x) := h1.symm
    _ = ∫ x in {x : X | s • x ∈ e ⁻¹' A}, rexp (-Real.pi * ‖x‖ ^ 2) := by
        rw [hpre]
        rw [hfun]
    _ = gammaMassGen (X := X) s (e ⁻¹' A) := rfl

end Generic
