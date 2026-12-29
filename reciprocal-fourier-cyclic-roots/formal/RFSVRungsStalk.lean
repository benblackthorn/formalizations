module

public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Ideal

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Koszul

variable {R : Type*} [CommRing R] (J : Ideal R) (Q : Ideal (R ⧸ J)) [Q.IsPrime]

/-- Prime of the ambient ring lying over a prime of the quotient. -/
noncomputable abbrev prepoint := Q.comap (Ideal.Quotient.mk J)

/-- Localization of the ambient ring at the lifted prime. -/
noncomputable abbrev ambient := Localization.AtPrime (prepoint J Q)

/-- Defining ideal extended to the ambient localization. -/
noncomputable abbrev localEquations := J.map (algebraMap R (ambient J Q))

/-- Every denominator upstairs is lifted from outside the same marked prime. -/
theorem denominators :
    Algebra.algebraMapSubmonoid (R ⧸ J) (prepoint J Q).primeCompl = Q.primeCompl := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact hx
  · intro hy
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨x, hy, rfl⟩

/-- This is over R/J, not merely an equality of lengths over a field. -/
noncomputable def compareStalk :
    (ambient J Q ⧸ localEquations J Q) ≃ₐ[R ⧸ J] Localization.AtPrime Q := by
  letI : IsLocalization Q.primeCompl (ambient J Q ⧸ localEquations J Q) := by
    rw [← denominators J Q]
    infer_instance
  exact IsLocalization.algEquiv Q.primeCompl _ _

theorem compareStalk_mk (r : R) :
    compareStalk J Q (Ideal.Quotient.mk (localEquations J Q) (algebraMap R (ambient J Q) r)) =
      algebraMap (R ⧸ J) (Localization.AtPrime Q) (Ideal.Quotient.mk J r) :=
  (compareStalk J Q).commutes (Ideal.Quotient.mk J r)

/-- Transfer multiplication injectivity along the exact same representative. -/
theorem parameter_transfer (t : R)
    (ht : ∀ y : ambient J Q ⧸ localEquations J Q,
      Ideal.Quotient.mk _ (algebraMap R (ambient J Q) t) * y = 0 → y = 0) :
    ∀ y : Localization.AtPrime Q,
      algebraMap (R ⧸ J) (Localization.AtPrime Q) (Ideal.Quotient.mk J t) * y = 0 →
        y = 0 := by
  intro y
  obtain ⟨z, rfl⟩ := (compareStalk J Q).surjective y
  intro h
  have hz := ht z (by
    apply (compareStalk J Q).injective
    rw [map_mul, compareStalk_mk, map_zero]
    exact h)
  rw [hz, map_zero]

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Koszul
