module

public import RFSVSpecialPairGerm

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

open Polynomial Koszul

variable {k A B : Type*} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [Algebra k[X] A] [Algebra k[X] B] [IsScalarTower k k[X] A] [IsScalarTower k k[X] B]
  {u : A} {v : B}

variable {ε : k} {e : Localization.Away u ≃ₐ[k[X]] Localization.Away v}
  {α : AtLevel ε A →ₐ[k] k} {β : AtLevel ε B →ₐ[k] k}

/-- A common denominator gives a numerator test for every element,
including those having no integral representative in B. -/
theorem Paired.fraction (h : Paired ε e α β) (huv : e (openMap u u) = openMap v v) :
    ∃ E : AtCharacter α ≃ₐ[k] AtCharacter β,
      ∀ (x : A) (m : ℕ) (y : B), e (openMap u x) * openMap v v ^ m = openMap v y →
        E (germ α (reduceAt ε A x)) * germ β (reduceAt ε B v) ^ m =
          germ β (reduceAt ε B y) := by
  obtain ⟨E, hE⟩ := h.stalk
  refine ⟨E, fun x m y hxy => ?_⟩
  have hmul : e (openMap u (x * u ^ m)) = openMap v y := by
    rw [_root_.map_mul, _root_.map_pow, _root_.map_mul, _root_.map_pow, huv]
    exact hxy
  have he := hE _ _ hmul
  simp only [_root_.map_mul, _root_.map_pow, hE u v huv] at he
  exact he

omit [IsScalarTower k k[X] A] [IsScalarTower k k[X] B] in
theorem Paired.unit (h : Paired ε e α β) : IsUnit (germ β (reduceAt ε B v)) := by
  let : (charPoint β).asIdeal.IsPrime := (charPoint β).isPrime
  exact IsLocalization.map_units (AtCharacter β)
    (⟨reduceAt ε B v, h.symm.nonzero⟩ : (charPoint β).asIdeal.primeCompl)

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special
