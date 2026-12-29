module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.Algebra.Algebra.Equiv

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel

variable {R A B S : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing S]
variable [Algebra R A] [Algebra R B] [Algebra R S]

theorem awayMap_readback (f : A →ₐ[R] S) (u x : A) :
    Localization.awayMapₐ f u (algebraMap A (Localization.Away u) x) =
      algebraMap S (Localization.Away (f u)) (f x) := by
  simp only [Localization.awayMapₐ, IsLocalization.Away.mapₐ_apply,
    IsLocalization.Away.map, IsLocalization.map_eq, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]

theorem transport_denominator {T : Type*} [CommRing T]
    [Algebra R T] {u v : T} (h : u = v) :
    ∃ e : Localization.Away u ≃ₐ[R] Localization.Away v,
      ∀ x : T, e (algebraMap T (Localization.Away u) x) =
        algebraMap T (Localization.Away v) x := by
  subst v
  exact ⟨AlgEquiv.refl, fun _ => rfl⟩

/-- The common-open equivalence respects every element having the same
readback in S, not just the two common denominators or the parameter. -/
theorem principal_equiv_of_common_image (f : A →ₐ[R] S) (j : B →ₐ[R] S)
    (u : A) (v : B) (he : f u = j v)
    (hf : Function.Bijective (Localization.awayMap f.toRingHom u))
    (hj : Function.Bijective (Localization.awayMap j.toRingHom v)) :
    ∃ e : Localization.Away u ≃ₐ[R] Localization.Away v,
      ∀ x y, f x = j y →
        e (algebraMap A (Localization.Away u) x) = algebraMap B (Localization.Away v) y := by
  obtain ⟨t, ht⟩ := transport_denominator (R := R) he
  let e₁ := AlgEquiv.ofBijective (Localization.awayMapₐ f u) hf
  let e₂ := AlgEquiv.ofBijective (Localization.awayMapₐ j v) hj
  refine ⟨(e₁.trans t).trans e₂.symm, ?_⟩
  intro x y hxy
  apply e₂.injective
  rw [AlgEquiv.trans_apply, e₂.apply_symm_apply, AlgEquiv.trans_apply]
  change t (Localization.awayMapₐ f u (algebraMap A (Localization.Away u) x)) =
    Localization.awayMapₐ j v (algebraMap B (Localization.Away v) y)
  rw [awayMap_readback, awayMap_readback, ht, hxy]

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel
