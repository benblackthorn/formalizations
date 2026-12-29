module

public import Cyc22PaleyBandSevenSingleAssembly
import Mathlib.Data.Finset.Card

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

theorem branches : assembly sheets = assembly ordinary ∪ assembly extra := by
  ext T
  rw [Finset.mem_union,assembly_iff,assembly_iff,assembly_iff]
  constructor
  · rintro ⟨i,y,b,c,K,N,h,he⟩
    rcases Finset.mem_union.mp h with h'|h'
    · exact .inl ⟨i,y,b,c,K,N,h',he⟩
    · exact .inr ⟨i,y,b,c,K,N,h',he⟩
  · rintro (⟨i,y,b,c,K,N,h,he⟩|⟨i,y,b,c,K,N,h,he⟩)
    · exact ⟨i,y,b,c,K,N,ordinary_sound i h,he⟩
    · exact ⟨i,y,b,c,K,N,extra_sound i h,he⟩

private theorem assemblies_apart {D E : Pool} (hD : Sound D) (hE : Sound E)
    (hd : ∀ i, Disjoint (D i) (E i)) : Disjoint (assembly D) (assembly E) := by
  refine Finset.disjoint_left.mpr fun T h h' => ?_
  obtain ⟨i,y,b,c,K,N,hs,he⟩ := assembly_iff.mp h
  obtain ⟨j,z,d,e,L,P,ht,hf⟩ := assembly_iff.mp h'
  have a := sheet_carrier (hD i hs)
  have b' := sheet_carrier (hE j ht)
  obtain ⟨hi,_,_,_,hk,hn⟩ := ordered_unique a b' (he.trans hf.symm)
  subst j L P
  exact Finset.disjoint_left.mp (hd i) hs ht

theorem branch_disjoint : Disjoint (assembly ordinary) (assembly extra) :=
  assemblies_apart ordinary_sound extra_sound separate

theorem halves_ordered : (assembly ordinary).card = 140360 := by
  rw [assembly_card ordinary_sound ordinary_count]

theorem offsets_ordered : (assembly extra).card = 24200 := by
  rw [assembly_card extra_sound extra_count]

theorem populated_ordered (q : C22ProjectiveRoot) : (populated q).card = 164560 := by
  rw [original q,branches,Finset.card_union_of_disjoint branch_disjoint,
    halves_ordered,offsets_ordered]

/-- This is the directed first-majority-six tight contribution only.
The subtraction input is the previously proved exact ten-parent
contact, with its 120 choices per parent. -/
theorem tight_six (q : C22ProjectiveRoot) :
    ((remaining q).filter (fun T => majority T.1 = 6)).card = 48400 := by
  have hp := populated_ordered q
  rw [exact_subtraction q] at hp
  omega

end Count

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
