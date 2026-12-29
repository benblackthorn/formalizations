module

public import RFSVSpecialLevelValue
public import RFSVSpecialOpen

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special

open Polynomial Koszul

variable {k A B : Type*} [Field k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  [Algebra k[X] A] [Algebra k[X] B] [IsScalarTower k k[X] A] [IsScalarTower k k[X] B]
  {u : A} {v : B}

/-- Two characters correspond because they restrict from one character on
the actual common open. No geometric proximity is built into this relation. -/
structure Paired (ε : k) (e : Localization.Away u ≃ₐ[k[X]] Localization.Away v)
    (α : AtLevel ε A →ₐ[k] k) (β : AtLevel ε B →ₐ[k] k) : Prop where
  witness : ∃ ψ : Localization.Away u →+* k,
    (∀ x, ψ (openMap u x) = α (reduceAt ε A x)) ∧
    (∀ y, ψ (e.symm (openMap v y)) = β (reduceAt ε B y))

variable {ε : k} {e : Localization.Away u ≃ₐ[k[X]] Localization.Away v}
  {α : AtLevel ε A →ₐ[k] k} {β : AtLevel ε B →ₐ[k] k}

omit [IsScalarTower k k[X] A] [IsScalarTower k k[X] B] in
theorem Paired.symm (h : Paired ε e α β) : Paired ε e.symm β α := by
  obtain ⟨ψ, ha, hb⟩ := h.witness
  refine ⟨⟨ψ.comp e.symm.toRingEquiv.toRingHom, hb, fun x => ?_⟩⟩
  change ψ (e.symm (e (openMap u x))) = _
  rw [AlgEquiv.symm_apply_apply, ha]

omit [IsScalarTower k k[X] A] [IsScalarTower k k[X] B] in
theorem Paired.nonzero (h : Paired ε e α β) : α (reduceAt ε A u) ≠ 0 := by
  obtain ⟨ψ, ha, _⟩ := h.witness
  rw [← ha]
  have hu : IsUnit (openMap u u) := IsLocalization.Away.algebraMap_isUnit u
  exact (hu.map ψ).ne_zero

omit [IsScalarTower k k[X] A] [IsScalarTower k k[X] B] in
theorem Paired.value (h : Paired ε e α β) (x : A) (y : B)
    (hxy : e (openMap u x) = openMap v y) :
    α (reduceAt ε A x) = β (reduceAt ε B y) := by
  obtain ⟨ψ, ha, hb⟩ := h.witness
  rw [← ha, ← hb, ← hxy, AlgEquiv.symm_apply_apply]

theorem pair_exists (e : Localization.Away u ≃ₐ[k[X]] Localization.Away v)
    (α : AtLevel ε A →ₐ[k] k) (hu : α (reduceAt ε A u) ≠ 0) :
    ∃ β, Paired ε e α β := by
  let g := α.toRingHom.comp (reduceAt ε A)
  have hg : IsUnit (g u) := isUnit_iff_ne_zero.mpr hu
  let ψ : Localization.Away u →+* k := IsLocalization.Away.lift u hg
  have ha (x : A) : ψ (openMap u x) = α (reduceAt ε A x) :=
    IsLocalization.Away.lift_eq (S := Localization.Away u) u hg x
  let f := (ψ.comp e.symm.toRingEquiv.toRingHom).comp (openMap v)
  have hf (s : k[X]) : f (algebraMap k[X] B s) = s.eval ε := by
    change ψ (e.symm (algebraMap B (Localization.Away v) (algebraMap k[X] B s))) = _
    rw [← IsScalarTower.algebraMap_apply k[X] B (Localization.Away v), e.symm.commutes,
      IsScalarTower.algebraMap_apply k[X] A (Localization.Away u)]
    exact (ha _).trans (level_value ε α s)
  obtain ⟨β, hb⟩ := level_character ε f hf
  exact ⟨β, ⟨⟨ψ, ha, fun y => (hb y).symm⟩⟩⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.Special
