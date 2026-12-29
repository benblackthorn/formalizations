module

public import Cyc22ErasePoints
public import Mathlib.Algebra.Algebra.Operations

public section

/- Local cotangent vanishing in cleared-denominator form.
   The ambient compact fibre need not itself be reduced. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure
open scoped BigOperators Classical
open scoped Classical Pointwise

variable {S : Type} [CommRing S] [Algebra ℂ S]

/-- Ideal of functions vanishing at the specified complex point. -/
abbrev vanishing (p : S →ₐ[ℂ] ℂ) : Ideal S := RingHom.ker p.toRingHom

/-- Vanishing of the cotangent space after localization at the point. -/
@[expose] def LocalCotangent (p : S →ₐ[ℂ] ℂ) : Prop :=
  ∀ x ∈ vanishing p, ∃ s : S, s ∉ vanishing p ∧ s*x ∈ vanishing p • vanishing p

theorem clear_square {p : S →ₐ[ℂ] ℂ} (h : LocalCotangent p) :
    vanishing p ≤ vanishing p • vanishing p := by
  intro x hx
  obtain ⟨s,out,sx⟩ := h x hx
  have hs : p s ≠ 0 := fun z => out z
  have diff : s - algebraMap ℂ S (p s) ∈ vanishing p := by
    change p (s - algebraMap ℂ S (p s)) = 0
    rw [map_sub,p.commutes]
    exact sub_self _
  have dx : (s - algebraMap ℂ S (p s))*x ∈ vanishing p • vanishing p :=
    Submodule.smul_mem_smul diff hx
  have cx := (vanishing p • vanishing p : Ideal S).sub_mem sx dx
  rw [sub_mul,sub_sub_cancel] at cx
  have inv := (vanishing p • vanishing p : Ideal S).smul_mem
    (algebraMap ℂ S ((p s)⁻¹)) cx
  change algebraMap ℂ S ((p s)⁻¹) * (algebraMap ℂ S (p s) * x) ∈
    vanishing p • vanishing p at inv
  rw [← mul_assoc,← map_mul,inv_mul_cancel₀ hs,map_one,one_mul] at inv
  exact inv

theorem square_eq {p : S →ₐ[ℂ] ℂ} (h : LocalCotangent p) :
    vanishing p = vanishing p • vanishing p := by
  refine le_antisymm (clear_square h) (Submodule.smul_le.mpr ?_)
  intro s _ x hx
  exact (vanishing p).smul_mem s hx

variable [Module.Finite ℂ S]

end Cyc22.LengthInterface.Erasure
end
