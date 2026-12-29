module

public import RFT31TurnStatement
public import RFT31GraphFourier
public import Mathlib.NumberTheory.Cyclotomic.Gal
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.Ternary

open CongruenceTorus CongruenceTorus.Indexed

open IsCyclotomicExtension Polynomial

theorem restrict_ring (E : IntermediateField ℚ ℂ) (f : E ≃ₐ[ℚ] E) (a N : ℕ)
    (hf : ∀ y : E, y^N = 1 → f y = y^a) :
    ∃ g : ↥(integers E.toSubfield) →+* ↥(integers E.toSubfield),
      ∀ y, y^N = 1 → g y = y^a := by
  let O := integers E.toSubfield
  let i : ↥O →+* ↥E := O.subtype.codRestrict E.toSubfield (fun z => z.property.1)
  let h : ↥O →+* ℂ := E.toSubfield.subtype.comp (f.toRingEquiv.toRingHom.comp i)
  have he (z : O) : h z ∈ O := by
    refine ⟨(f (i z)).property, ?_⟩
    have hi : IsIntegral ℤ z :=
      (isIntegral_algHom_iff O.subtype.toIntAlgHom
        (show Function.Injective O.subtype.toIntAlgHom from fun _ _ e => Subtype.ext e)).mp
        z.property.2
    exact hi.map h.toIntAlgHom
  refine ⟨h.codRestrict O he, ?_⟩
  intro y hy
  have hh : i y ^ N = 1 := by rw [← map_pow, hy, map_one]
  apply Subtype.ext
  change E.toSubfield.subtype (f (i y)) = E.toSubfield.subtype (i (y^a))
  rw [hf _ hh, map_pow i]

theorem build_field (N : ℕ) [NeZero N] : ∃ K, motions K N := by
  obtain ⟨ξ,hξ⟩ : ∃ ξ : ℂ, IsPrimitiveRoot ξ N :=
    ⟨_, Complex.isPrimitiveRoot_exp N (NeZero.ne N)⟩
  let E := IntermediateField.adjoin ℚ ({ξ} : Set ℂ)
  let : IsCyclotomicExtension {N} ℚ E :=
    hξ.intermediateField_adjoin_isCyclotomicExtension ℚ
  refine ⟨E.toSubfield, ?_, ?_⟩
  · intro z hz
    obtain ⟨j,_,rfl⟩ := hξ.eq_pow_of_pow_eq_one hz
    have h : ξ ∈ E := IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton ξ)
    exact ⟨E.toSubfield.pow_mem h _, (hξ.isIntegral (NeZero.pos N)).pow _⟩
  intro a ha
  let h := cyclotomic.irreducible_rat (NeZero.pos N)
  let u := ZMod.unitOfCoprime a ha
  let f := (autEquivPow E h).symm u
  apply restrict_ring E f a N
  intro y hy
  rw [autEquivPow_apply_of_pow_eq_one E h f hy]
  have he : autEquivPow E h f = u := MulEquiv.apply_symm_apply _ _
  rw [he, show (u : ZMod N) = a from ZMod.coe_unitOfCoprime _ _, ZMod.val_natCast,
    periodic hy]

end Legendre.Kary.Signed.Laurent.FourierNewton.Ternary
