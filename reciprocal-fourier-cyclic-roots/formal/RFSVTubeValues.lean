module

public import RFSVTubeReverse
public import RFSVTubeLarge
public import Mathlib.Algebra.Algebra.Hom
import Mathlib.Algebra.Polynomial.Roots

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Tube

open Polynomial Filter Topology

variable {A σ : Type*} [CommRing A] [Algebra ℂ A]

/-- Every scalar observable has a monic equation whose specialized roots
are *exactly* the observed values on the specified fibre. -/
structure Realizes (π : (A →ₐ[ℂ] ℂ) → σ → ℂ) : Prop where
  values : ∀ x : A, ∃ P : Polynomial (MvPolynomial σ ℂ), P.Monic ∧
    ∀ z y, P.eval₂ (MvPolynomial.eval z) y = 0 ↔
      ∃ χ : A →ₐ[ℂ] ℂ, π χ = z ∧ χ x = y

namespace Realizes

variable {π : (A →ₐ[ℂ] ℂ) → σ → ℂ}

theorem finite_values (h : Realizes π) (x : A) (a : σ → ℂ) :
    ∃ s : Finset ℂ, ∀ χ : A →ₐ[ℂ] ℂ, π χ = a → χ x ∈ s := by
  classical
  obtain ⟨P, hP, hv⟩ := h.values x
  let p := P.map (MvPolynomial.eval a)
  refine ⟨p.roots.toFinset, ?_⟩
  intro χ hχ
  rw [Multiset.mem_toFinset, mem_roots (hP.map (MvPolynomial.eval a)).ne_zero]
  change (P.map (MvPolynomial.eval a)).eval (χ x) = 0
  rw [← eval₂_eq_eval_map]
  exact (hv _ _).mpr ⟨χ, hχ, rfl⟩

theorem small (h : Realizes π) (x : A) (a : σ → ℂ)
    (hz : ∀ χ : A →ₐ[ℂ] ℂ, π χ = a → χ x = 0) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ z in 𝓝 a, ∀ χ : A →ₐ[ℂ] ℂ, π χ = z → ‖χ x‖ < δ := by
  obtain ⟨P, hP, hv⟩ := h.values x
  have h0 (y : ℂ) (hy : P.eval₂ (MvPolynomial.eval a) y = 0) : y = 0 := by
    obtain ⟨χ, hχ, rfl⟩ := (hv _ _).mp hy
    exact hz χ hχ
  filter_upwards [all_roots_small P hP a h0 δ hδ] with z hsmall
  exact fun χ hχ => hsmall _ ((hv _ _).mpr ⟨χ, hχ, rfl⟩)

theorem large (h : Realizes π) (x : A) (χ₀ : A →ₐ[ℂ] ℂ) (hx : χ₀ x ≠ 0) :
    ∀ᶠ z in 𝓝 (π χ₀), ∃ χ : A →ₐ[ℂ] ℂ, π χ = z ∧ ‖χ₀ x‖ / 2 ≤ ‖χ x‖ := by
  obtain ⟨P, hP, hv⟩ := h.values x
  have hx' := (hv (π χ₀) (χ₀ x)).mpr ⟨χ₀, rfl, rfl⟩
  filter_upwards [some_root_large P hP _ _ hx hx'] with z hlarge
  obtain ⟨y, hy, hge⟩ := hlarge
  obtain ⟨χ, hχ, rfl⟩ := (hv _ _).mp hy
  exact ⟨χ, hχ, hge⟩

end Realizes

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Tube
