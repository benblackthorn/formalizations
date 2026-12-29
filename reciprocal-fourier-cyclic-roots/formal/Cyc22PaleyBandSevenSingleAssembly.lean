module

public import Cyc22PaleyBandSevenSingleParcel
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Union
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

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

variable {D : Pool} {T : Masks}

theorem assembly_iff :
    T ∈ assembly D ↔
      ∃ i y b c K N, (K,N) ∈ D i ∧ ordered i y b c K N = T := by
  rw [assembly,Finset.mem_biUnion]
  constructor
  · rintro ⟨i,_,h⟩
    obtain ⟨⟨⟨y,b,c⟩,K,N⟩,hu,he⟩ := Finset.mem_image.mp h
    exact ⟨i,y,b,c,K,N,(Finset.mem_product.mp hu).2,he⟩
  · rintro ⟨i,y,b,c,K,N,h,rfl⟩
    exact ⟨i,Finset.mem_univ _,Finset.mem_image.mpr
      ⟨((y,b,c),K,N),Finset.mem_product.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩⟩

theorem by_index (h : Sound D) :
    ((Finset.univ : Finset Index) : Set Index).PairwiseDisjoint (issue D) := by
  intro i _ j _ hij
  refine Finset.disjoint_left.mpr fun X hx hx' => ?_
  obtain ⟨u,hu,he⟩ := Finset.mem_image.mp hx
  obtain ⟨v,hv,hf⟩ := Finset.mem_image.mp hx'
  exact hij (parcel_injective h hu hv (he.trans hf.symm)).1

theorem assembly_card (h : Sound D) {a b : ℕ}
    (hd : ∀ i, (D i).card = if frameType i = .gap then a else b) :
    (assembly D).card = 44 * (55*a + 275*b) := by
  rw [assembly,Finset.card_biUnion (by_index h),
    ← count_across (f := fun i => (D i).card) hd,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [issue,Finset.card_image_iff.mpr,parcel_count]
  exact fun _ hu _ hv he => (parcel_injective h hu hv he).2

theorem original (q : C22ProjectiveRoot) : populated q = assembly sheets := by
  ext T
  rcases T with ⟨U,V⟩
  rw [assembly_iff]
  constructor
  · intro hp
    obtain ⟨h,hm⟩ := Finset.mem_filter.mp hp
    obtain ⟨i,y,b,c,K,N,he,g,v⟩ := physical_carrier h hm
    exact ⟨i,y,b,c,K,N,(sheets_iff q).mpr ⟨g,v⟩,he.symm⟩
  · rintro ⟨i,y,b,c,K,N,h,he⟩
    obtain ⟨g,v⟩ := (sheets_iff q).mp h
    rw [← he]
    exact ordered_positive g v y b c

end Count

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
