module

public import RFSVSpecialLocal
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.Algebra.Algebra.Tower

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

variable {A B : Type*} [CommRing A] [CommRing B]

/-- Canonical map to the localization at powers of the given element. -/
noncomputable abbrev openMap (u : A) := algebraMap A (Localization.Away u)

/-- Localizing on an open containing a prime does not change its stalk.
The equality on all input representatives is retained. -/
theorem stalk_open (R : Type*) [CommRing R] [Algebra R A] (u : A)
    (P : Ideal A) [P.IsPrime] (P' : Ideal (Localization.Away u)) [P'.IsPrime]
    (h : P = P'.comap (openMap u)) :
    ∃ e : Localization.AtPrime P ≃ₐ[R] Localization.AtPrime P',
      ∀ x, e (algebraMap A (Localization.AtPrime P) x) =
        algebraMap (Localization.Away u) (Localization.AtPrime P') (openMap u x) := by
  subst P
  let e := IsLocalization.localizationLocalizationAtPrimeIsoLocalization
    (Submonoid.powers u) P'
  have h₀ (x : A) : e (algebraMap A _ x) =
      algebraMap (Localization.Away u) (Localization.AtPrime P') (openMap u x) :=
    (e.commutes x).trans
      (IsScalarTower.algebraMap_apply A (Localization.Away u) (Localization.AtPrime P') x)
  have hc (c : R) : e (algebraMap R _ c) = algebraMap R (Localization.AtPrime P') c := by
    rw [IsScalarTower.algebraMap_apply R A (Localization.AtPrime (P'.comap (openMap u))),
      IsScalarTower.algebraMap_apply R (Localization.Away u) (Localization.AtPrime P'),
      IsScalarTower.algebraMap_apply R A (Localization.Away u)]
    exact h₀ (algebraMap R A c)
  exact ⟨AlgEquiv.ofCommutes (e := e.toRingEquiv) hc, h₀⟩

variable {R : Type*} [CommRing R] [Algebra R A] [Algebra R B]

/-- An actual isomorphism between principal opens, evaluated at a common
character, identifies the original local rings and their shared elements. -/
theorem across_open (u : A) (v : B)
    (e : Localization.Away u ≃ₐ[R] Localization.Away v)
    (P : Ideal A) [P.IsPrime] (Q : Ideal B) [Q.IsPrime]
    {D : Type*} [CommRing D] [IsDomain D] (χ : Localization.Away u →+* D)
    (ha : ∀ x, x ∈ P ↔ χ (openMap u x) = 0)
    (hb : ∀ y, y ∈ Q ↔ χ (e.symm (openMap v y)) = 0) :
    ∃ E : Localization.AtPrime P ≃ₐ[R] Localization.AtPrime Q,
      ∀ x y, e (openMap u x) = openMap v y →
        E (algebraMap A (Localization.AtPrime P) x) =
          algebraMap B (Localization.AtPrime Q) y := by
  let P' := RingHom.ker χ
  let Q' := RingHom.ker (χ.comp e.symm.toRingEquiv.toRingHom)
  let : P'.IsPrime := RingHom.ker_isPrime χ
  let : Q'.IsPrime := RingHom.ker_isPrime (χ.comp e.symm.toRingEquiv.toRingHom)
  have he : P' = Q'.comap e := by
    ext x
    change χ x = 0 ↔ χ (e.symm (e x)) = 0
    rw [AlgEquiv.symm_apply_apply]
  obtain ⟨a, h₁⟩ := stalk_open R u P P' (Ideal.ext ha)
  obtain ⟨b, h₂⟩ := stalk_open R v Q Q' (Ideal.ext hb)
  let d := Localization.localAlgEquiv P' Q' e he
  refine ⟨(a.trans d).trans b.symm, fun x y hxy => ?_⟩
  apply b.injective
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply, h₁, h₂]
  exact (local_equiv_apply P' Q' e he (openMap u x)).trans
    (congrArg (algebraMap (Localization.Away v) (Localization.AtPrime Q')) hxy)

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special
