module

public import RFSVSpecialCharacter

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

open Polynomial Koszul

variable {k A B : Type*} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [Algebra k[X] A] [Algebra k[X] B] [IsScalarTower k k[X] A] [IsScalarTower k k[X] B]

omit [Algebra k A] [IsScalarTower k k[X] A] in
theorem equations_at_level (ε : k) (P : Ideal (AtLevel ε A)) [P.IsPrime] :
    localEquations (baseIdeal ε A) P = baseIdeal ε (ambient (baseIdeal ε A) P) := by
  dsimp only [localEquations, baseIdeal, parameterIdeal]
  rw [Ideal.map_span, Set.image_singleton]
  exact congrArg (fun t => Ideal.span {t})
    (IsScalarTower.algebraMap_apply k[X] A (ambient (baseIdeal ε A) P) (X - C ε)).symm

/-- The local equivalence is over k[t]. Descend it modulo t−ε, on the
same representatives, without reducing either fibre. -/
theorem descend_local (ε : k) (P : Ideal (AtLevel ε A)) [P.IsPrime]
    (Q : Ideal (AtLevel ε B)) [Q.IsPrime]
    (d : ambient (baseIdeal ε A) P ≃ₐ[k[X]] ambient (baseIdeal ε B) Q) :
    ∃ E : Localization.AtPrime P ≃ₐ[k] Localization.AtPrime Q,
      ∀ x y, d (algebraMap A _ x) = algebraMap B _ y →
        E (algebraMap (AtLevel ε A) (Localization.AtPrime P) (reduceAt ε A x)) =
          algebraMap (AtLevel ε B) (Localization.AtPrime Q) (reduceAt ε B y) := by
  let L := ambient (baseIdeal ε A) P
  let M := ambient (baseIdeal ε B) Q
  let I := localEquations (baseIdeal ε A) P
  let J := localEquations (baseIdeal ε B) Q
  obtain ⟨a, ha⟩ := local_quotient (k := k) (S := L) (baseIdeal ε A) P I rfl
  obtain ⟨b, hb⟩ := local_quotient (k := k) (S := M) (baseIdeal ε B) Q J rfl
  have he : J = I.map ((d.restrictScalars k) : L →+* M) := by
    dsimp only [I, J]
    rw [equations_at_level, equations_at_level]
    simp only [baseIdeal, parameterIdeal, Ideal.map_span, Set.image_singleton]
    change Ideal.span {algebraMap k[X] M (X - C ε)} =
      Ideal.span {d (algebraMap k[X] L (X - C ε))}
    rw [d.commutes]
  let f := Ideal.quotientEquivAlg I J (d.restrictScalars k) he
  refine ⟨(a.symm.trans f).trans b, fun x y hxy => ?_⟩
  rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply]
  have hx : a.symm (algebraMap (AtLevel ε A) (Localization.AtPrime P) (reduceAt ε A x)) =
      Ideal.Quotient.mk I (algebraMap A L x) := a.symm_apply_eq.mpr (ha x).symm
  rw [hx]
  change b (Ideal.Quotient.mk J (d (algebraMap A L x))) = _
  rw [hxy]
  exact hb y

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special
