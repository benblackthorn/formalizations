module

public import Cyc22DigitsLabelCentralFlatLeadingAdverse
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.ZMod.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open C22Digits.Center (sign sign_zero sign_ne sign_iff)
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Quadratic residue color class in the field of eleven elements. -/
abbrev squares11 : Keys := colour true
/-- Square residues with the unit residue deleted. -/
abbrev punctured : Keys := squares11.erase 1
/-- Image under the reflection sending a residue to one minus itself. -/
abbrev reflected (C : Keys) : Keys := C.image (fun i => 1-i)
/-- Reflected square class after deleting one. -/
abbrev reflectedPuncture : Keys := reflected punctured

theorem one_square : (1 : F) ∈ squares11 := colour_mem.mpr (by rw [one_pow]; rfl)

theorem reflected_inj : Function.Injective (fun i : F => 1-i) :=
  fun _ _ h => by simpa using congrArg (fun x => (1 : F)-x) h

theorem reflected_twice (C : Keys) : reflected (reflected C) = C := by
  rw [reflected,reflected,Finset.image_image]
  simp

theorem punctured_band : InBand 1 0 punctured := by
  have h : punctured.card = 4 := by
    rw [punctured,Finset.card_erase_of_mem one_square,colour_size]
  refine ⟨⟨one_ne_zero,Finset.notMem_erase _ _,?_⟩,by omega,by omega⟩
  intro hx
  exact colour_ne (Finset.mem_erase.mp hx).2 rfl

theorem reflect_band {C : Keys} (h : InBand 1 0 C) : InBand 1 0 (reflected C) := by
  have he : (reflected C).card = C.card := Finset.card_image_of_injective _ reflected_inj
  refine ⟨⟨one_ne_zero,?_,?_⟩,by rw [he]; exact h.lower,by rw [he]; exact h.upper⟩
  · intro hp
    obtain ⟨i,hi,he'⟩ := Finset.mem_image.mp hp
    have h₀ : i = 0 := by simpa using he'
    exact h.vn (h₀ ▸ hi)
  · intro hp
    obtain ⟨i,hi,he'⟩ := Finset.mem_image.mp hp
    exact h.un ((sub_eq_zero.mp he').symm ▸ hi)

theorem reflected_band : InBand 1 0 reflectedPuncture := reflect_band punctured_band

/-- Integer indicator that two residues carry the same sign. -/
@[expose] def notch (i x : F) : ℤ := by
  classical
  exact if sign i = sign x then 1 else 0

theorem notch_zero {x : F} (hx : x ≠ 0) : notch 0 x = 0 := by
  classical
  rw [notch,sign_zero,ite_eq_right (Ne.symm (sign_ne hx))]

theorem notch_by_div {x : F} (hx : x ≠ 0) (j : F) :
    sign j = sign x ↔ j/x ∈ squares11 := by
  rw [colour_mem,div_pow,div_eq_iff (pow_ne_zero 5 hx)]
  change _ ↔ j^5 = (1 : F)*x^5
  rw [one_mul]
  by_cases hj : j = 0
  · rw [hj,zero_pow (by decide : 5 ≠ 0),sign_zero]
    exact iff_of_false (Ne.symm (sign_ne hx)) (Ne.symm (pow_ne_zero 5 hx))
  exact sign_iff hj hx

theorem notch_sum {x : F} (hx : x ≠ 0) (i : F) :
    (∑ a ∈ squares11, spot (a*x) i) = notch i x := by
  classical
  have he (a : F) : a*x = i ↔ a = i/x := (eq_div_iff hx).symm
  simp only [notch,spot,he,notch_by_div hx]
  simp

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
