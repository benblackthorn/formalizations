module

public import RFSVSpecialLevelValue
public import Mathlib.Analysis.Complex.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FiniteFibre

open Polynomial Special

variable {B : Type*} [CommRing B] [Algebra ℂ B] [Algebra ℂ[X] B]
  [IsScalarTower ℂ ℂ[X] B]

/-- Character of the total ring obtained by first reducing to the fibre. -/
noncomputable abbrev observe {ε : ℂ} (χ : AtLevel ε B →ₐ[ℂ] ℂ) : B →+* ℂ :=
  χ.toRingHom.comp (reduceAt ε B)

omit [IsScalarTower ℂ ℂ[X] B] in
theorem observe_scalar {ε : ℂ} (χ : AtLevel ε B →ₐ[ℂ] ℂ) (z : ℂ) :
    observe χ (algebraMap ℂ B z) = z :=
  χ.commutes z

theorem observe_parameter {ε : ℂ} (χ : AtLevel ε B →ₐ[ℂ] ℂ) (f : ℂ[X]) :
    observe χ (algebraMap ℂ[X] B f) = f.eval ε :=
  level_value ε χ f

variable (B) in
theorem reduce_scalar (ε : ℂ) (f : ℂ[X]) :
    reduceAt ε B (algebraMap ℂ[X] B f) = algebraMap ℂ (AtLevel ε B) (f.eval ε) := by
  have h := fix_coeff ((reduceAt ε B).comp (algebraMap ℂ[X] B)) ε (reduce_parameter ε B) f
  rw [RingHom.comp_apply, RingHom.comp_apply, scalar_C] at h
  exact h.symm

theorem reduce_smul (ε : ℂ) (f : ℂ[X]) (x : B) :
    reduceAt ε B (f • x) = f.eval ε • reduceAt ε B x := by
  rw [Algebra.smul_def, _root_.map_mul, reduce_scalar, ← Algebra.smul_def]

variable (B) in
theorem level_finite [Module.Finite ℂ[X] B] (ε : ℂ) :
    Module.Finite ℂ (AtLevel ε B) := by
  classical
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := ℂ[X]) (M := B)
  constructor
  refine ⟨s.image (reduceAt ε B), top_unique ?_⟩
  intro y hy
  clear hy
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
  change reduceAt ε B x ∈ Submodule.span ℂ (↑(s.image (reduceAt ε B)) : Set (AtLevel ε B))
  induction hs.ge (Set.mem_univ x) using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (Finset.mem_image_of_mem _ hx)
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [_root_.map_add]; exact Submodule.add_mem _ hx hy
  | smul f x _ hx => rw [reduce_smul]; exact Submodule.smul_mem _ _ hx

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FiniteFibre
