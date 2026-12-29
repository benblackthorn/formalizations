module

public import Cyc22PaleyBandSevenSingleBoardChoices
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

namespace Count

/-- Negation of the five residues with fifth power one. -/
@[expose] def opposite := unity.image Neg.neg
/-- Two complementary fifth-power levels of the nonzero residues. -/
@[expose] def halves : Finset Keys := {unity,opposite}

theorem opposite_iff (x : F) : x ∈ opposite ↔ x^5 = -1 := by
  have h : x ∈ opposite ↔ -x ∈ unity := by
    rw [opposite,Finset.mem_image]
    constructor
    · rintro ⟨t,ht,rfl⟩
      rwa [neg_neg]
    · exact fun h => ⟨_,h,neg_neg x⟩
  rw [h,unity_iff,show (-x)^5 = -(x^5) by ring,neg_eq_iff_eq_neg]

theorem half_iff_mem {K : Keys} : K ∈ halves ↔ Half K := by
  rw [halves,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro (rfl|rfl)
    · exact ⟨1,one_pow _,unity_iff⟩
    · exact ⟨-1,by ring,opposite_iff⟩
  · rintro ⟨e,he,h⟩
    have hz : (e-1)*(e+1) = 0 := by linear_combination he
    rcases mul_eq_zero.mp hz with hp|hn
    · left
      ext x
      rw [h,sub_eq_zero.mp hp,unity_iff]
    · right
      ext x
      rw [h,eq_neg_of_add_eq_zero_left hn,opposite_iff]

theorem half_size {K : Keys} (hk : K ∈ halves) : K.card = 5 := by
  rw [halves,Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl|rfl
  · exact unity_size
  · have hi : Function.Injective (fun x : F => -x) := by
      intro x y h
      simpa only [neg_neg] using congrArg (fun z : F => -z) h
    rw [opposite,Finset.card_image_of_injective _ hi,unity_size]

theorem halves_card : halves.card = 2 := by
  have hd : unity ≠ opposite := by
    intro he
    have h : (1 : F) ∈ unity := (unity_iff 1).mpr (one_pow _)
    rw [he,opposite_iff,one_pow] at h
    exact (by decide : (1 : F) ≠ -1) h
  have hn : unity ∉ ({opposite} : Finset Keys) :=
    fun h => hd (Finset.mem_singleton.mp h)
  rw [halves,Finset.card_insert_of_notMem hn,Finset.card_singleton]

end Count

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
