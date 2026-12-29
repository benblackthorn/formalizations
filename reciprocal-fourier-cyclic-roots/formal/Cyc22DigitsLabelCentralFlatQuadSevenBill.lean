module

public import Cyc22DigitsLabelCentralFlatQuadSevenWatchAll

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open C22Digits.Center (Sides sides cover)
open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

variable {q : C22ProjectiveRoot} {Y T D J : Keys} {A B : Signal} {p : Masks}
  {b c : Bool} {U V : Shore}

/-- Oriented tile indices whose response flag is set. -/
abbrev defectiveHands : Finset Hand :=
  Finset.univ.filter fun k => flagged k = true

/-- Union of mask populations with a defective orientation. -/
def defectFamilies : Finset Masks := defectiveHands.biUnion population

attribute [local irreducible] defectFamilies

theorem defect_partition (hu : Upper q) (hn : Neighbours q) :
    defects q = defectFamilies := by
  ext m
  simp only [mem_defects,exact_cover hu,displayed_eq,defectFamilies,Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨k,_,hh⟩,hm⟩
    refine ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_univ k,?_⟩,hh⟩
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hh
    exact (read_annotation (annotations k) hu hn hy).mp hm
  rintro ⟨k,hk,hh⟩
  refine ⟨⟨k,Finset.mem_univ k,hh⟩,?_⟩
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hh
  exact (read_annotation (annotations k) hu hn hy).mpr (Finset.mem_filter.mp hk).2

theorem family_disjoint : Set.PairwiseDisjoint ↑defectiveHands population := by
  intro k _ l _ hkl
  exact apart (Finset.mem_univ k) (Finset.mem_univ l) hkl

/-- The arithmetic visits only the two flags for each of 41
coefficients, not the images of the affine parameter boxes. -/
theorem defect_total (hu : Upper q) (hn : Neighbours q) :
    (defects q).card = 677600 := by
  rw [defect_partition hu hn,defectFamilies,Finset.card_biUnion family_disjoint]
  simp only [population_size]
  decide +kernel

theorem seven_join (hu : Upper q) (hn : Neighbours q) (hv : Visibility q) :
    SectorCheck q 7 :=
  seven_from_upper hv hu (defect_total hu hn)

theorem dense_join (hu : Upper q) (hn : Neighbours q) (hv : Visibility q) :
    (c22ActualCanonicalDenseBalancedLabels q).card = 3968800 :=
  dense_from_upper hv hu (defect_total hu hn)

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
