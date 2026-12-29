module

public import RFSVZmtFreeSubalgebra
import RFSVZmtCommonDenominator
import RFSVZmtPrincipalEquiv
import Mathlib.RingTheory.PrincipalIdealDomain

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel

variable (R : Type*) [CommRing R] {A : Type*} [CommRing A] [Algebra R A]

/-- A finite free model with a literal same-mark principal readback.
The source A itself is neither required nor asserted to be finite over R. -/
structure FreePrincipalModel (p : Ideal A) [p.IsPrime] where
  /-- Subalgebra of the image of the original ring in the marked localization. -/
  B : Subalgebra R (markMap R p).range
  finite : Module.Finite R B
  tf : Module.IsTorsionFree R B
  /-- Number of basis elements of the free model. -/
  n : ℕ
  /-- Finite basis of the model over the parameter ring. -/
  basis : Module.Basis (Fin n) R B
  /-- Element defining the principal open in the original ring. -/
  u : A
  /-- Element defining the corresponding principal open in the free model. -/
  v : B
  marked : u ∉ p
  markedB : v.val ∉ imageMark R p
  same : (markMap R p).rangeRestrict u = v.val
  fromA : Function.Bijective (Localization.awayMap (markMap R p).rangeRestrict.toRingHom u)
  fromB : Function.Bijective (Localization.awayMap B.val.toRingHom v)
  /-- Equivalence between the principal localizations of the original ring and the free model. -/
  e : Localization.Away u ≃ₐ[R] Localization.Away v
  readback : ∀ x y, (markMap R p).rangeRestrict x = B.val y →
    e (algebraMap A (Localization.Away u) x) = algebraMap B (Localization.Away v) y

private theorem with_common_open {S : Type*} [CommRing S] [Algebra R S]
    (q : Ideal S) [q.IsPrime] (f : A →ₐ[R] S) (hs : Function.Surjective f)
    (B : Subalgebra R S) {P : Prop}
    (h : ∀ (u : A) (v : B), f u = B.val v → f u ∉ q → B.val v ∉ q →
      Function.Bijective (Localization.awayMap f.toRingHom u) →
      Function.Bijective (Localization.awayMap B.val.toRingHom v) →
      ∀ e : Localization.Away u ≃ₐ[R] Localization.Away v,
        (∀ x y, f x = B.val y →
          e (algebraMap A (Localization.Away u) x) = algebraMap B (Localization.Away v) y) → P)
    (a : A) (ha : f a ∉ q)
    (hfa : Function.Bijective (Localization.awayMap f.toRingHom a))
    (r : B) (hr : r.val ∉ q)
    (hjr : Function.Bijective (Localization.awayMap B.val.toRingHom r)) : P := by
  obtain ⟨u, v, he, hu, hv, hf, hj⟩ :=
    synchronize_principal_opens q f.toRingHom B.val.toRingHom hs a r ha hr hfa hjr
  obtain ⟨e, hread⟩ := principal_equiv_of_common_image f B.val u v he hf hj
  exact h u v he hu hv hf hj e hread

private theorem principal_model_of_basis (p : Ideal A) [p.IsPrime]
    (B : Subalgebra R (markMap R p).range)
    (hfin : Module.Finite R B) (htf : Module.IsTorsionFree R B)
    (n : ℕ) (basis : Module.Basis (Fin n) R B)
    (a : A) (ha : a ∉ p)
    (hfa : Function.Bijective (Localization.awayMap (markMap R p).rangeRestrict.toRingHom a))
    (r : B) (hr : r.val ∉ imageMark R p)
    (hjr : Function.Bijective (Localization.awayMap B.val.toRingHom r)) :
    Nonempty (FreePrincipalModel R p) := by
  have ha' := mt (imageMark_membership R p a).mp ha
  refine with_common_open R (imageMark R p) (markMap R p).rangeRestrict
    (markMap R p).rangeRestrict_surjective B ?_ a ha' hfa r hr hjr
  intro u v he hu hv hf hj e hread
  exact ⟨{ B := B, finite := hfin, tf := htf, n := n, basis := basis, u := u, v := v,
           marked := mt (imageMark_membership R p u).mpr hu, markedB := hv,
           same := he, fromA := hf, fromB := hj, e := e, readback := hread }⟩

theorem free_principal_model [IsDomain R] [IsPrincipalIdealRing R] [Algebra.FiniteType R A]
    (p : Ideal A) [p.IsPrime] [Algebra.QuasiFiniteAt R p]
    [Module.IsTorsionFree R (Localization.AtPrime p)] :
    Nonempty (FreePrincipalModel R p) := by
  let : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing R A
  obtain ⟨a, ha, hfa⟩ := image_principal_open R p
  obtain ⟨B, hfin, htf, _, ⟨n, ⟨basis⟩⟩, r, hr, hjr⟩ := free_subalgebra_at_mark R p
  exact principal_model_of_basis R p B hfin htf n basis a ha hfa r hr hjr

/-- In the reverse direction every integral model observable has an original
representative, with the correct marked membership and exact image. -/
theorem observed_by_original (p : Ideal A) [p.IsPrime] (M : FreePrincipalModel R p)
    (y : M.B) :
    ∃ x : A, (markMap R p).rangeRestrict x = y.val ∧
      (x ∈ p ↔ y.val ∈ imageMark R p) ∧
      M.e (algebraMap A (Localization.Away M.u) x) = algebraMap M.B (Localization.Away M.v) y := by
  obtain ⟨x, hx⟩ := (markMap R p).rangeRestrict_surjective y.val
  refine ⟨x, hx, ?_, M.readback x y hx⟩
  rw [← hx, imageMark_membership]

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
