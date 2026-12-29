module

public import RFSVRungsStalk
public import Mathlib.RingTheory.Ideal.Quotient.Operations

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

open Koszul

variable {k R S : Type*} [CommRing k] [CommRing R] [CommRing S] [Algebra k R]
  [Algebra k S]

theorem local_equiv_apply (I : Ideal R) (J : Ideal S) [I.IsPrime] [J.IsPrime]
    (e : R ≃ₐ[k] S) (h : I = J.comap e) (r : R) :
    Localization.localAlgEquiv I J e h (algebraMap R (Localization.AtPrime I) r) =
      algebraMap S (Localization.AtPrime J) (e r) :=
  Localization.localRingHom_to_map I J e.toAlgHom.toRingHom h r

variable [Algebra R S] [IsScalarTower k R S]

/-- Commute localization and the very same quotient ideal. Keeping S as a
variable permits the ambient localization to be presented independently. -/
theorem local_quotient (I : Ideal R) (Q : Ideal (R ⧸ I)) [Q.IsPrime]
    [IsLocalization (prepoint I Q).primeCompl S]
    (K : Ideal S) (he : K = I.map (algebraMap R S)) :
    ∃ e : (S ⧸ K) ≃ₐ[k] Localization.AtPrime Q,
      ∀ r : R, e (Ideal.Quotient.mk K (algebraMap R S r)) =
        algebraMap (R ⧸ I) (Localization.AtPrime Q) (Ideal.Quotient.mk I r) := by
  subst K
  let D := S ⧸ I.map (algebraMap R S)
  let : IsLocalization Q.primeCompl D := by
    rw [← denominators I Q]
    infer_instance
  let e := IsLocalization.algEquiv Q.primeCompl D (Localization.AtPrime Q)
  have hc (c : k) : e (algebraMap k D c) = algebraMap k (Localization.AtPrime Q) c := by
    change e (Ideal.Quotient.mk _ (algebraMap k S c)) = _
    rw [IsScalarTower.algebraMap_apply k R S,
      IsScalarTower.algebraMap_apply k (R ⧸ I) (Localization.AtPrime Q)]
    exact e.commutes (Ideal.Quotient.mk I (algebraMap k R c))
  refine ⟨AlgEquiv.ofCommutes (e := e.toRingEquiv) hc, ?_⟩
  exact fun r => e.commutes (Ideal.Quotient.mk I r)

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special
