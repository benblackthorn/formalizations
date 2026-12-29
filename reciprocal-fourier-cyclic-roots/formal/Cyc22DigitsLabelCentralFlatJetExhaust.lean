module

public import Cyc22DigitsLabelCentralFlatJetSubset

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

/-- A statement on literal columns: there is no other accepted
one-double column. It says nothing about the number of such pairs. -/
abbrev PinnedOnly (q : C22ProjectiveRoot) :=
  ∀ U V, (U,V) ∈ sectorMasks q 2 → doubles V ≠ 0 → V ∈ pinsC ∪ pinsR

/-- Independent of support statistics and all target numbers.
The inputs are the same signed integer word and its four jets. -/
abbrev PunctureExclusion : Prop :=
  ∀ {u v : F} {N : Keys} {y t : Labels},
    InBand u v N → 3 ≤ N.card → Clean y → Clean t →
    signedBorder N y t u v = 0 → Tests y t (borderRate N u v) →
    N = cutSet u v ∨ N = cutSet v u

variable {q : C22ProjectiveRoot}

theorem pinned_of_exclusion (h : PunctureExclusion) (q : C22ProjectiveRoot) :
    PinnedOnly q := by
  intro U V hm hd
  obtain ⟨_,c,y,t,_,_,hy,ht,_,hc⟩ := two_refined hm
  rcases hc with ⟨h,d,he,_⟩|⟨u,v,N,m,hn,he,_,hz,hj⟩
  · exact False.elim (hd (by rw [← he]; exact (physical_data (c,h,d)).2.2))
  rw [← he,Finset.mem_union]
  rcases h m hn hy ht hz hj with rfl|rfl
  · exact .inl (Finset.mem_image.mpr ⟨(c,u,v),pin_mem.mpr m.toMarks.apart,rfl⟩)
  exact .inr (Finset.mem_image.mpr ⟨(c,v,u),pin_mem.mpr m.toMarks.apart.symm,rfl⟩)

theorem sector_two_exact : SectorCheck q 2 ↔ PinnedOnly q := by
  constructor
  · intro hc
    have hs := (hc (fun _ => 1) 0).trans (coloured_bill q (fun _ => 1) 0).symm
    classical
    simp only [taggedPrice,ite_self,add_zero,Finset.sum_const,nsmul_eq_mul,mul_one] at hs
    have he : coloured q = sectorMasks q 2 :=
      Finset.eq_of_subset_of_card_le (coloured_sub q) (by omega)
    intro U V hm hd
    rw [← he] at hm
    exact (coloured_mem.mp hm).2.resolve_left hd
  · intro hp
    have he : coloured q = sectorMasks q 2 := by
      refine le_antisymm (coloured_sub q) ?_
      rintro ⟨U,V⟩ hm
      refine coloured_mem.mpr ⟨hm,?_⟩
      by_cases hd : doubles V = 0
      · exact Or.inl hd
      exact Or.inr (hp U V hm hd)
    intro f w
    rw [← he]
    exact coloured_bill q f w

theorem sector_two_of_exclusion (h : PunctureExclusion) (q : C22ProjectiveRoot) :
    SectorCheck q 2 := sector_two_exact.mpr (pinned_of_exclusion h q)

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
