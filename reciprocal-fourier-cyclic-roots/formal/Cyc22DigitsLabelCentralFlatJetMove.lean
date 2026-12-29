module

public import Cyc22TwelveSite
public import Cyc22DigitsLabelCentralFlatJetSeeds

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace TripleJets

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Image of a key set under a common affine transformation. -/
abbrev changeKeys (h a : F) (N : Keys) := N.image (changeKey h a)
/-- Coordinatewise affine change of the three labels. -/
abbrev changeThree (h a : F) (x : Labels) : Labels := fun i => changeKey h a (x i)

variable {a : F} (h : F) (ha : a ≠ 0)

/-- Affine permutation with inverse obtained by subtracting and dividing. -/
@[expose] def changeEquiv (h : F) {a : F} (ha : a ≠ 0) : F ≃ F where
  toFun := changeKey h a
  invFun x := (x-h)/a
  left_inv x := by
    dsimp only [changeKey]
    rw [add_sub_cancel_left,mul_comm,mul_div_cancel_right₀ _ ha]
  right_inv x := by
    unfold changeKey
    rw [mul_comm,div_mul_cancel₀ _ ha]
    ring

include ha in
theorem change_inj : Function.Injective (changeKey h a) :=
  (changeEquiv h ha).injective

include ha in
theorem change_mem {x : F} {N : Keys} :
    changeKey h a x ∈ changeKeys h a N ↔ x ∈ N := by
  constructor
  · intro he
    obtain ⟨z,hz,hxz⟩ := Finset.mem_image.mp he
    exact (change_inj h ha hxz) ▸ hz
  · exact fun hx => Finset.mem_image_of_mem _ hx

include ha in
theorem change_sign (N : Keys) (x : F) :
    fieldInk (changeKeys h a N) (changeKey h a x) = fieldInk N x := by
  simp only [fieldInk,ink,change_mem h ha]

theorem change_vdm (a : F) (x : Labels) :
    vdm (changeThree h a x) = a^3 * vdm x := by
  unfold vdm changeThree changeKey
  ring

theorem change_total (a : F) (x : Labels) :
    total (changeThree h a x) = 3*h + a*total x := by
  unfold total changeThree changeKey
  ring

theorem change_mean (a : F) (x : Labels) :
    mean (changeThree h a x) = h + a*mean x := by
  apply mul_left_cancel₀ (by decide : (3 : F) ≠ 0)
  rw [mean_read,change_total,← mean_read x]
  ring

theorem change_dev (a : F) (x : Labels) (i : Fin 3) :
    centred (changeThree h a x) i = a * centred x i := by
  rw [centred,change_mean]
  unfold centred changeThree changeKey
  ring

theorem change_square (a : F) (x : Labels) :
    sqr (changeThree h a x) = a^2 * sqr x := by
  simp only [sqr,pw,change_dev,mul_pow]
  ring

theorem change_cube (a : F) (x : Labels) :
    cub (changeThree h a x) = a^3 * cub x := by
  simp only [cub,pw,change_dev,mul_pow]
  ring

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
