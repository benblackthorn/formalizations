module

public import RFSVSpecialPair

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

open Polynomial Koszul

variable {k A B : Type*} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [Algebra k[X] A] [Algebra k[X] B] [IsScalarTower k k[X] A] [IsScalarTower k k[X] B]
  {u : A} {v : B}

omit [IsScalarTower k k[X] A] [IsScalarTower k k[X] B] in
/-- The numerator and the nonnegative exponent work for every parameter.
No inverse denominator is introduced on the deleted part of the fibre. -/
theorem shared_numerator (e : Localization.Away u ≃ₐ[k[X]] Localization.Away v) (x : A) :
    ∃ (m : ℕ) (y : B), e (openMap u x) * openMap v v ^ m = openMap v y ∧
      ∀ (ε : k) (α : AtLevel ε A →ₐ[k] k) (β : AtLevel ε B →ₐ[k] k),
        Paired ε e α β →
          α (reduceAt ε A x) * β (reduceAt ε B v) ^ m = β (reduceAt ε B y) := by
  obtain ⟨m, y, hy⟩ := IsLocalization.Away.surj v (e (openMap u x))
  refine ⟨m, y, hy, fun ε α β h => ?_⟩
  obtain ⟨ψ, ha, hb⟩ := h.witness
  rw [← ha, ← hb, ← hb, ← hy]
  rw [_root_.map_mul, _root_.map_pow, AlgEquiv.symm_apply_apply, _root_.map_mul, _root_.map_pow]

variable {ε : k} {e : Localization.Away u ≃ₐ[k[X]] Localization.Away v}
  {α α' : AtLevel ε A →ₐ[k] k} {β β' : AtLevel ε B →ₐ[k] k}

omit [IsScalarTower k k[X] A] [IsScalarTower k k[X] B] in
theorem Paired.unique_left (h : Paired ε e α β) (h' : Paired ε e α' β) :
    α = α' := by
  apply AlgHom.ext
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨m, y, _, hy⟩ := shared_numerator e x
  exact mul_right_cancel₀ (pow_ne_zero m h.symm.nonzero)
    ((hy ε α β h).trans (hy ε α' β h').symm)

omit [IsScalarTower k k[X] A] [IsScalarTower k k[X] B] in
theorem Paired.unique_right (h : Paired ε e α β) (h' : Paired ε e α β') :
    β = β' :=
  h.symm.unique_left h'.symm

theorem pair_exists_left (e : Localization.Away u ≃ₐ[k[X]] Localization.Away v)
    (β : AtLevel ε B →ₐ[k] k) (hv : β (reduceAt ε B v) ≠ 0) :
    ∃ α, Paired ε e α β := by
  obtain ⟨α, h⟩ := pair_exists e.symm β hv
  exact ⟨α, h.symm⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special
