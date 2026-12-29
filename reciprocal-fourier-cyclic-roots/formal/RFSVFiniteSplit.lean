module

public import RFSVFiniteProduct
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Group.Pi.Units

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FiniteFibre

open Special

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- Family of localizations indexed by the selected complex characters. -/
abbrev Piece (J : (A →ₐ[ℂ] ℂ) → Prop) :=
  (χ : {χ : A →ₐ[ℂ] ℂ // J χ}) → AtCharacter χ.val

/-- Split by any predicate on characters. The empty side is allowed.
Character inequalities certify units in the entire corresponding factors. -/
theorem artin_split [Module.Finite ℂ A] (J : (A →ₐ[ℂ] ℂ) → Prop) :
    ∃ E : A ≃ₐ[ℂ] Piece J × Piece (fun χ => ¬ J χ),
      ∀ x, (∀ χ : A →ₐ[ℂ] ℂ, J χ → χ x ≠ 0) →
        (∀ χ : A →ₐ[ℂ] ℂ, ¬ J χ → χ x ≠ 1) →
        IsUnit (E x).1 ∧ IsUnit (1 - (E x).2) := by
  classical
  obtain ⟨e, he⟩ := artin_product (A := A)
  let f : ((χ : A →ₐ[ℂ] ℂ) → AtCharacter χ) ≃ₐ[ℂ] Piece J × Piece (fun χ => ¬ J χ) :=
    AlgEquiv.ofCommutes (e := RingEquiv.piEquivPiSubtypeProd J (fun χ => AtCharacter χ))
      (fun _ => rfl)
  refine ⟨e.trans f, fun x ha hb => ?_⟩
  constructor
  · apply Pi.isUnit_iff.mpr
    intro χ
    change IsUnit (e x χ.val)
    rw [he, germ_unit]
    exact ha _ χ.property
  · apply Pi.isUnit_iff.mpr
    intro χ
    change IsUnit (1 - e x χ.val)
    rw [he, ← map_one (germ χ.val), ← map_sub, germ_unit, map_sub, map_one]
    exact sub_ne_zero.mpr (hb _ χ.property).symm

end Legendre.Kary.Signed.Laurent.FourierNewton.MarkedFiniteModel.FiniteFibre
