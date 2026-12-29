module

public import BHP3MarginEnd

public section

/- Changing coordinates before and after the commuting operator. -/
namespace BHP3Rect.Spectrum.Listed

variable {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]

/-- Conjugate an endomorphism by the specified change of coordinates. -/
private noncomputable def shiftEnd (e : U ≃ₗ[ℂ] V) (T : U →ₗ[ℂ] U) : V →ₗ[ℂ] V :=
  e.toLinearMap.comp (T.comp e.symm.toLinearMap)

variable {A : U →ₗ[ℂ] U} {B : V →ₗ[ℂ] V}

private theorem commute_under (e : U ≃ₗ[ℂ] V) (he : ∀ x, B (e x) = e (A x))
    (T : U →ₗ[ℂ] U) (h : T ∈ endSpace A) : shiftEnd e T ∈ endSpace B := by
  rw [end_iff] at h ⊢
  intro y
  obtain ⟨x,rfl⟩ := e.surjective y
  change B (e (T (e.symm (e x)))) = e (T (e.symm (B (e x))))
  rw [e.symm_apply_apply, he (T x), he x, e.symm_apply_apply, h x]

private theorem opposite_under (e : U ≃ₗ[ℂ] V) (he : ∀ x, B (e x) = e (A x))
    (y : V) : A (e.symm y) = e.symm (B y) := by
  apply e.injective
  rw [← he, e.apply_symm_apply, e.apply_symm_apply]

private theorem back_under (e : U ≃ₗ[ℂ] V) (T : U →ₗ[ℂ] U) :
    shiftEnd e.symm (shiftEnd e T) = T := by
  apply LinearMap.ext
  intro x
  change e.symm (e (T (e.symm (e x)))) = T x
  rw [e.symm_apply_apply, e.symm_apply_apply]

/-- Transport commuting endomorphisms through a linear equivalence intertwining the actions. -/
noncomputable def carryEnd (e : U ≃ₗ[ℂ] V) (he : ∀ x, B (e x) = e (A x)) :
    endSpace A ≃ₗ[ℂ] endSpace B where
  toFun T := ⟨shiftEnd e T.val,commute_under e he _ T.property⟩
  invFun T := ⟨shiftEnd e.symm T.val,commute_under e.symm (opposite_under e he) _ T.property⟩
  left_inv T := Subtype.ext (back_under e T.val)
  right_inv T := Subtype.ext (back_under e.symm T.val)
  map_add' T S := by
    apply Subtype.ext
    apply LinearMap.ext
    intro y
    change e (T.val (e.symm y) + S.val (e.symm y)) =
      e (T.val (e.symm y)) + e (S.val (e.symm y))
    rw [map_add]
  map_smul' c T := by
    apply Subtype.ext
    apply LinearMap.ext
    intro y
    change e (c • T.val (e.symm y)) = c • e (T.val (e.symm y))
    rw [map_smul]

theorem carryEnd_val (e : U ≃ₗ[ℂ] V) (he : ∀ x, B (e x) = e (A x)) (T : endSpace A) :
    (carryEnd e he T).val = e.toLinearMap.comp (T.val.comp e.symm.toLinearMap) := by rfl

theorem carryEnd_symm_val (e : U ≃ₗ[ℂ] V) (he : ∀ x, B (e x) = e (A x)) (T : endSpace B) :
    ((carryEnd e he).symm T).val =
      e.symm.toLinearMap.comp (T.val.comp e.symm.symm.toLinearMap) := by rfl

end BHP3Rect.Spectrum.Listed
