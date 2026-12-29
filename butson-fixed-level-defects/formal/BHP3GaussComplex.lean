module

public import BHP3GaussProviderR2
public import BHT4QuinticBase
public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots

public section

/- Select the complex embedding by the ACTUAL fifth root. The finite
place stays on the integral graph, not on the field or on ℂ. -/
namespace BHP3Rect.Integral
open BHP3CRT.Cubic.Quintic BHP3Rect.Gauss

theorem chosen_embedding (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) :
    ∃ η : Q5 →+* ℂ, Function.Injective η ∧ η z = ζ := by
  have : IsCyclotomicExtension {5} ℚ Q5 := BHP3CRT.Cubic.Quintic.cyclotomic
  let w : ↥(primitiveRoots 5 ℂ) :=
    ⟨ζ,(mem_primitiveRoots (by decide : 0 < 5)).mpr hζ⟩
  let e : (Q5 →ₐ[ℚ] ℂ) ≃ ↥(primitiveRoots 5 ℂ) :=
    primitive.embeddingsEquivPrimitiveRoots ℂ cyclotomic_irred
  let η : Q5 →+* ℂ := (e.symm w).toRingHom
  refine ⟨η,?_,?_⟩
  · intro a b hab
    by_contra hn
    have hc := map_mul η (a-b) (a-b)⁻¹
    rw [mul_inv_cancel₀ (sub_ne_zero.mpr hn), map_one,
      map_sub, hab, sub_self, zero_mul] at hc
    exact one_ne_zero hc
  · have he := primitive.embeddingsEquivPrimitiveRoots_apply_coe
      ℂ cyclotomic_irred (e.symm w)
    change (e (e.symm w)).val = η z at he
    rw [Equiv.apply_symm_apply] at he
    exact he.symm

end BHP3Rect.Integral
