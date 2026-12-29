module

public import RFSVFiniteUniform
public import RFSVFiniteMark

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FiniteFibre

open Polynomial Special

variable {B : Type*} [CommRing B] [Algebra ℂ B] [Algebra ℂ[X] B]
  [IsScalarTower ℂ ℂ[X] B]

open Filter Topology

/-- The idempotent is imposed only at parameter zero. -/
structure Marked (χ₀ : AtLevel (0 : ℂ) B →ₐ[ℂ] ℂ) (b : B) : Prop where
  idem : reduceAt (0 : ℂ) B b * reduceAt (0 : ℂ) B b = reduceAt (0 : ℂ) B b
  one : observe χ₀ b = 1
  other : ∀ ψ : AtLevel (0 : ℂ) B →ₐ[ℂ] ℂ, ψ ≠ χ₀ → observe ψ b = 0

/-- The character reads the selected element with norm at least one half. -/
abbrev Chosen {ε : ℂ} (b : B) (χ : AtLevel ε B →ₐ[ℂ] ℂ) : Prop :=
  (1 : ℝ) / 2 ≤ ‖observe χ b‖

variable [Module.Finite ℂ[X] B]

theorem mark_exists (χ₀ : AtLevel (0 : ℂ) B →ₐ[ℂ] ℂ) : ∃ b : B, Marked χ₀ b := by
  let := level_finite B 0
  obtain ⟨x, hx, hm, ho, _⟩ := artin_mark χ₀
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact ⟨b, ⟨hx, hm, ho⟩⟩

variable {χ₀ : AtLevel (0 : ℂ) B →ₐ[ℂ] ℂ} {b : B}

/-- Every fixed observable on the chosen part approaches its original marked
value. The mark itself need not stay idempotent away from zero. -/
theorem Marked.close (h : Marked χ₀ b) (x : B) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ ε : ℂ in 𝓝 0, ∀ χ : AtLevel ε B →ₐ[ℂ] ℂ, Chosen b χ →
      ‖observe χ x - observe χ₀ x‖ < δ := by
  let d := b * (x - algebraMap ℂ B (observe χ₀ x))
  have hz (ψ : AtLevel (0 : ℂ) B →ₐ[ℂ] ℂ) : observe ψ d = 0 := by
    dsimp only [d]
    rw [_root_.map_mul, map_sub, observe_scalar]
    by_cases he : ψ = χ₀
    · rw [he, sub_self, mul_zero]
    · rw [h.other ψ he, zero_mul]
  filter_upwards [uniformly_small d hz _ (half_pos hδ)] with ε hs
  intro χ hχ
  have hd := hs χ
  dsimp only [d] at hd
  rw [_root_.map_mul, map_sub, observe_scalar, norm_mul] at hd
  by_contra hn
  have hh := mul_le_mul hχ (le_of_not_gt hn) hδ.le (norm_nonneg _)
  linarith

theorem Marked.lower (h : Marked χ₀ b) (v : B) (hv : observe χ₀ v ≠ 0) :
    ∀ᶠ ε : ℂ in 𝓝 0, ∀ χ : AtLevel ε B →ₐ[ℂ] ℂ, Chosen b χ →
      ‖observe χ₀ v‖ / 2 ≤ ‖observe χ v‖ := by
  filter_upwards [h.close v _ (half_pos (norm_pos_iff.mpr hv))] with ε hs
  intro χ hχ
  have hn := hs χ hχ
  rw [norm_sub_rev] at hn
  linarith [norm_sub_norm_le (observe χ₀ v) (observe χ v)]

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FiniteFibre
