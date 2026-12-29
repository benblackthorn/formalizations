module

public import BHP3GridCoefficients

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section

/- No coefficient is redundant. Compare with the independently
transported dimension, so that even the a priori possible cross-type
directions (not in stitch) are accounted for. -/
namespace BHP3Rect.Paired
open Spectrum.Listed

theorem coded_injective {χ : Phase ℂ} (hn : χ.val 1 ≠ 1) :
    Function.Injective (coded χ) := by
  intro x y h
  rw [coded_val, coded_val, stitch_eq] at h
  funext m
  rcases m with (p|⟨p,i⟩)
  · exact (getS x p).symm.trans ((h.1 p.val.1 p.val.2).trans (getS y p))
  · have e := (getT χ x p).symm.trans ((h.2 p.val.1 p.val.2).trans (getT χ y p))
    rw [boxAt,boxAt] at e
    have f := form_coeff (seed_guard hn p.val.1) e
    fin_cases i
    · exact f.1
    · exact f.2.1
    · exact f.2.2

theorem assemble_injective {χ : Phase ℂ} (hn : χ.val 1 ≠ 1) (b : ℂ) :
    Function.Injective (assemble χ b) := by
  intro x y h
  exact coded_injective hn (congrArg Subtype.val h)

theorem onto_by_count {V U : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup U] [Module ℂ U] (f : V →ₗ[ℂ] U) {n : ℕ}
    (hi : Function.Injective f) (hv : Module.finrank ℂ V = n+1)
    (hu : Module.finrank ℂ U = n+1) : Function.Surjective f := by
  have : FiniteDimensional ℂ V := .of_finrank_pos (hv.symm ▸ Nat.succ_pos _)
  have : FiniteDimensional ℂ U := .of_finrank_pos (hu.symm ▸ Nat.succ_pos _)
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (hv.trans hu.symm)).mp hi

variable (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5)

/-- Unique polynomial block coordinates on the untwisted centered commutant. -/
@[expose] noncomputable def primaryChart :
    Budget ≃ₗ[ℂ] endSpace (letter (phase ζ hζ) (10 : ℂ)⁻¹ 1) := by
  let U := ↥(endSpace (letter (phase ζ hζ) (10 : ℂ)⁻¹ 1))
  let f : Budget →ₗ[ℂ] U := assemble (phase ζ hζ) (10 : ℂ)⁻¹
  have hi : Function.Injective f := assemble_injective (guards hζ).1 _
  have hm : Module.finrank ℂ Budget = 257 := by
    rw [Module.finrank_fintype_fun_eq_card, marks_card]
  have hs : Function.Surjective f :=
    onto_by_count (V := Budget) (U := U) (n := 256) f hi hm (primary_dimension ζ hζ)
  exact reciprocal (V := Budget) (U := U) f hi hs

theorem primary_range (T : Vec →ₗ[ℂ] Vec) :
    T ∈ endSpace (letter (phase ζ hζ) (10 : ℂ)⁻¹ 1) ↔
      ∃ x : Budget, T = coded (phase ζ hζ) x := by
  constructor
  · intro h
    obtain ⟨x,e⟩ := (primaryChart ζ hζ).surjective ⟨T,h⟩
    exact ⟨x,(congrArg Subtype.val e).symm⟩
  · rintro ⟨x,rfl⟩
    exact (primaryChart ζ hζ x).property

end BHP3Rect.Paired
