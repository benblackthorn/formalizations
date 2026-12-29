module

public import BHP3GridJoint

import BHP3MarginTransport

public section

/- The same conjugating map must work for both letters. -/
namespace BHP3Rect.Paired
open Spectrum.Listed

variable {U V : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
variable {A B : U →ₗ[ℂ] U} {C D : V →ₗ[ℂ] V}

/-- Regard an element of the common commutant as commuting with the first operator. -/
private def fstEnd (T : jointSpace A B) : endSpace A := ⟨T.val,T.property.1⟩
/-- Regard an element of the common commutant as commuting with the second operator. -/
private def sndEnd (T : jointSpace A B) : endSpace B := ⟨T.val,T.property.2⟩

/-- Transport simultaneous commutation through a common change of coordinates. -/
noncomputable def carryJoint (e : U ≃ₗ[ℂ] V)
    (ha : ∀ x, C (e x) = e (A x)) (hb : ∀ x, D (e x) = e (B x)) :
    jointSpace A B ≃ₗ[ℂ] jointSpace C D where
  toFun T :=
    ⟨(carryEnd e ha (fstEnd T)).val,(carryEnd e ha (fstEnd T)).property,
      by
        have h := (carryEnd e hb (sndEnd T)).property
        rw [carryEnd_val] at h ⊢
        exact h⟩
  invFun S :=
    ⟨((carryEnd e ha).symm (fstEnd S)).val,((carryEnd e ha).symm (fstEnd S)).property,
      by
        have h := ((carryEnd e hb).symm (sndEnd S)).property
        rw [carryEnd_symm_val] at h ⊢
        exact h⟩
  left_inv T := Subtype.ext
    (congrArg (fun t : endSpace A => t.val) ((carryEnd e ha).symm_apply_apply (fstEnd T)))
  right_inv S := Subtype.ext
    (congrArg (fun t : endSpace C => t.val) ((carryEnd e ha).apply_symm_apply (fstEnd S)))
  map_add' T S := Subtype.ext
    (congrArg (fun t : endSpace C => t.val) (map_add (carryEnd e ha) (fstEnd T) (fstEnd S)))
  map_smul' c T := Subtype.ext
    (congrArg (fun t : endSpace C => t.val) (map_smul (carryEnd e ha) c (fstEnd T)))

end BHP3Rect.Paired
