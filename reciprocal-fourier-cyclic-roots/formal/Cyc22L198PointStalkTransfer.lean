module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.RingTheory.Localization.LocalizationLocalization

import Mathlib.RingTheory.SimpleRing.Basic
import Mathlib.RingTheory.SurjectiveOnStalks

public section

namespace RF.CyclicRootRoles.At22.Nearby

/-- The stalk over a point of a principal open is the original stalk at
its contracted point. The point is not selected by a length comparison. -/
noncomputable def principalPointStalkEquiv {R : Type*} [CommRing R] [Algebra ℂ R]
    (u : R) (v : Localization (Submonoid.powers u) →ₐ[ℂ] ℂ) :
    let q := RingHom.ker v.toRingHom
    letI : q.IsPrime := RingHom.ker_isPrime v.toRingHom
    Localization.AtPrime (q.comap (algebraMap R (Localization (Submonoid.powers u)))) ≃ₐ[ℂ]
      Localization.AtPrime q := by
  let q := RingHom.ker v.toRingHom
  letI : q.IsPrime := RingHom.ker_isPrime v.toRingHom
  exact (IsLocalization.localizationLocalizationAtPrimeIsoLocalization
    (Submonoid.powers u) q).restrictScalars ℂ

/-- A surjective presentation map killing the checked rows induces a
surjection on the two matched stalks. If the localized row quotient is
the field, the nonzero receiving stalk is the field as well. -/
noncomputable def receivingStalkScalar {R S : Type*}
    [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
    (f : R →ₐ[ℂ] S) (surj : Function.Surjective f)
    (v : S →ₐ[ℂ] ℂ) (u : R →ₐ[ℂ] ℂ) (eval_comp : v.comp f = u)
    {p : Ideal R} [p.IsPrime] (p_eval : p = RingHom.ker u.toRingHom)
    (J : Ideal R) (row : J ≤ RingHom.ker f.toRingHom)
    (one : (Localization.AtPrime p ⧸ J.map (algebraMap R (Localization.AtPrime p))) ≃ₐ[ℂ] ℂ) :
    let q := RingHom.ker v.toRingHom
    letI : q.IsPrime := RingHom.ker_isPrime v.toRingHom
    Localization.AtPrime q ≃ₐ[ℂ] ℂ := by
  let q := RingHom.ker v.toRingHom
  letI : q.IsPrime := RingHom.ker_isPrime v.toRingHom
  have pull : p = q.comap f.toRingHom := by
    rw [p_eval]
    ext r
    change u r = 0 ↔ v (f r) = 0
    rw [show v (f r) = u r from DFunLike.congr_fun eval_comp r]
  let A := Localization.AtPrime p
  let B := Localization.AtPrime q
  let I := J.map (algebraMap R A)
  let g : A →ₐ[ℂ] B := Localization.localAlgHom p q f pull
  have sg : Function.Surjective g := by
    change Function.Surjective (Localization.localRingHom p q f.toRingHom pull)
    exact (RingHom.surjectiveOnStalks_of_surjective surj).localRingHom_surjective p q pull
  have kI : I ≤ RingHom.ker g.toRingHom := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro r hr
    change Localization.localAlgHom p q f pull (algebraMap R A r) = 0
    erw [Localization.localAlgHom_apply, Localization.localRingHom_to_map,
      show f r = 0 from row hr, map_zero]
  let d : A ⧸ I →ₐ[ℂ] B := Ideal.Quotient.liftₐ I g fun a ha => kI ha
  have sd : Function.Surjective d := by
    intro b
    obtain ⟨a, ha⟩ := sg b
    refine ⟨Ideal.Quotient.mk I a, ?_⟩
    exact (DFunLike.congr_fun (Ideal.Quotient.liftₐ_comp I g (fun a ha => kI ha)) a).trans ha
  let c : ℂ →ₐ[ℂ] B := d.comp one.symm.toAlgHom
  letI : Nontrivial B := IsLocalization.AtPrime.nontrivial B q
  exact (AlgEquiv.ofBijective c ⟨c.toRingHom.injective, sd.comp one.symm.surjective⟩).symm

end RF.CyclicRootRoles.At22.Nearby
