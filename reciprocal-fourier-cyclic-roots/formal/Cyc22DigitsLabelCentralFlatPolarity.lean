module

public import Cyc22DigitsLabelCentralFlatPaley
public import Cyc22DigitsLabelCentralSymbol
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

open C22Digits.Center (marks)
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

/-- Fifth-power sign chosen by the palette bit. -/
@[expose] def tone : Bool → F
  | true => 1
  | false => -1

theorem tone_ne (d : Bool) : tone d ≠ 0 := by cases d <;> decide

theorem tone_fifth (d : Bool) : (tone d)^5 = tone d := by cases d <;> decide

theorem tone_inj : Function.Injective tone := by
  intro d e h
  cases d <;> cases e
  · rfl
  · exact False.elim ((by decide : tone false ≠ tone true) h)
  · exact False.elim ((by decide : tone true ≠ tone false) h)
  · rfl

/-- Level set of the fifth-power map at the selected sign. -/
@[expose] def colour (d : Bool) : Keys :=
  Finset.univ.filter fun x => x^5 = tone d

theorem colour_mem {x : F} {d : Bool} : x ∈ colour d ↔ x^5 = tone d := by
  simp only [colour,Finset.mem_filter,Finset.mem_univ,true_and]

theorem colour_ne {x : F} {d : Bool} (h : x ∈ colour d) : x ≠ 0 := by
  intro e
  have he := colour_mem.mp h
  rw [e,zero_pow (by decide : 5 ≠ 0)] at he
  exact tone_ne d he.symm

theorem colour_complement : colour true ∪ colour false = Finset.univ.erase 0 := by
  ext x
  rw [Finset.mem_union,Finset.mem_erase]
  constructor
  · intro h
    exact ⟨h.elim colour_ne colour_ne,Finset.mem_univ _⟩
  · rintro ⟨h,_⟩
    rw [colour_mem,colour_mem]
    exact (marks h).imp And.left And.left

theorem colour_negative : (colour true).image (fun x => -x) = colour false := by
  ext x
  rw [Finset.mem_image]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [colour_mem,show (-y)^5 = -(y^5) by ring,colour_mem.mp hy]; rfl
  · intro hx
    refine ⟨-x,?_,neg_neg _⟩
    rw [colour_mem,show (-x)^5 = -(x^5) by ring,colour_mem.mp hx]
    exact neg_neg _

theorem colour_size (d : Bool) : (colour d).card = 5 := by
  have h₀ : Disjoint (colour true) (colour false) := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    exact (by decide : true ≠ false) (tone_inj ((colour_mem.mp hx).symm.trans (colour_mem.mp hy)))
  have ht := Finset.card_union_of_disjoint h₀
  rw [colour_complement,Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ,ZMod.card] at ht
  have hi : Function.Injective (fun x : F => -x) := fun _ _ h => neg_inj.mp h
  have he : (colour true).card = (colour false).card :=
    (Finset.card_image_of_injective (colour true) hi).symm.trans
      (congrArg Finset.card colour_negative)
  cases d <;> omega

/-- Multiplication by 3 preserves both colours; this proves
their zero means without a scalar list of sign sites. -/
theorem colour_sum (d : Bool) : (∑ x ∈ colour d, x) = 0 := by
  let f : F → F := fun x => 3*x
  have hi : Function.Injective f := fun _ _ => mul_left_cancel₀ (by decide : (3 : F) ≠ 0)
  have he : (colour d).image f = colour d := by
    refine Finset.eq_of_subset_of_card_le ?_ (Finset.card_image_of_injective _ hi).symm.le
    intro x hx
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
    rw [colour_mem,show f y = 3*y from rfl,mul_pow,show (3 : F)^5 = 1 by decide,one_mul]
    exact colour_mem.mp hy
  have hz : 3*(∑ x ∈ colour d, x) = (∑ x ∈ colour d, x) := by
    conv_rhs => rw [← he,Finset.sum_image hi.injOn]
    rw [Finset.mul_sum]
  apply mul_left_cancel₀ (by decide : (3 : F)-1 ≠ 0)
  rw [sub_mul,one_mul,hz,sub_self,mul_zero]

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
