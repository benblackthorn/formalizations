module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]

/-- The vertical derivative at a special idempotent is multiplication by 2b − 1.
Only the product at zero must be commutative and associative for this step. -/
theorem invertible_vertical_derivative
    (μ : ℂ → E →L[ℂ] E →L[ℂ] E) (dμ : ℂ →L[ℂ] E →L[ℂ] E →L[ℂ] E)
    (hd : HasStrictFDerivAt μ dμ 0) (b : E) (hb : μ 0 b b = b)
    (hc : ∀ x y, μ 0 x y = μ 0 y x)
    (ha : ∀ x y z, μ 0 (μ 0 x y) z = μ 0 x (μ 0 y z)) :
    ∃ L : (ℂ × E) ≃L[ℂ] (ℂ × E),
      HasStrictFDerivAt (fun z : ℂ × E => (z.1, μ z.1 z.2 z.2 - z.2))
        (L : (ℂ × E) →L[ℂ] (ℂ × E)) (0, b) := by
  have h₁ := hasStrictFDerivAt_fst (𝕜 := ℂ) (p := ((0 : ℂ), b))
  have h₂ := hasStrictFDerivAt_snd (𝕜 := ℂ) (p := ((0 : ℂ), b))
  have hμ := hd.comp ((0 : ℂ), b) h₁
  have hF := h₁.prodMk (((hμ.clm_apply h₂).clm_apply h₂).sub h₂)
  obtain ⟨D, hD, hdval⟩ : ∃ D : (ℂ × E) →L[ℂ] (ℂ × E),
      HasStrictFDerivAt (fun z : ℂ × E => (z.1, μ z.1 z.2 z.2 - z.2)) D (0, b) ∧
      ∀ t x, D (t, x) = (t, μ 0 b x + (μ 0 x b + dμ t b b) - x) :=
    ⟨_, hF, fun _ _ => rfl⟩
  have hinj : Function.Injective D.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    rintro ⟨t, x⟩ hx
    change D (t, x) = 0 at hx
    rw [hdval] at hx
    have ht : t = 0 := congrArg Prod.fst hx
    subst t
    have hx' : μ 0 b x + (μ 0 x b + dμ 0 b b) - x = 0 := congrArg Prod.snd hx
    have hs : μ 0 b x + μ 0 b x = x := by
      rw [hc x b] at hx'
      have hz : dμ 0 b b = 0 := by rw [map_zero]; rfl
      simpa only [hz, add_zero] using sub_eq_zero.mp hx'
    have hp : μ 0 b x + μ 0 b x = μ 0 b x := by
      have hp' := congrArg (μ 0 b) hs
      rw [map_add, ← ha b b x, hb] at hp'
      exact hp'
    have hz : μ 0 b x = 0 := add_left_cancel (hp.trans (add_zero _).symm)
    rw [hz, add_zero] at hs
    exact Prod.ext rfl hs.symm
  let L := (LinearEquiv.ofInjectiveEndo D.toLinearMap hinj).toContinuousLinearEquiv
  have eL : (L : (ℂ × E) →L[ℂ] (ℂ × E)) = D := by
    apply ContinuousLinearMap.ext
    intro x
    rfl
  exact ⟨L, by rw [eL]; exact hD⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
