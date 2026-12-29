module

public import Cyc22DigitsLabelCentralFlatQuadSevenLock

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

/-- Union of the mask populations of all oriented tiles. -/
def displayed : Finset Masks := Finset.univ.biUnion population

attribute [local irreducible] displayed

theorem displayed_eq : displayed = Finset.univ.biUnion population := by rw [displayed]

/-- Product of orientation, translation and allowed scale counts. -/
abbrev allotment (k : Hand) :=
  2 * (2 * (11 * (11 * (spanCount (modes k.1).1 * spanCount (modes k.1).2))))

theorem box_size (k : Hand) : (box k).card = allotment k := by
  simp only [box,Finset.card_product,Finset.card_univ,ZMod.card,allowed_size,allotment,
    show Fintype.card Bool = 2 by decide]

theorem population_size (k : Hand) : (population k).card = allotment k :=
  (Finset.card_image_of_injOn (box_inj k)).trans (box_size k)

/-- This arithmetic is over the mode ledger only: 41 IDs with
two sides. No individual physical mask is enumerated. -/
theorem displayed_size : displayed.card = 2371600 := by
  rw [displayed_eq,Finset.card_biUnion apart]
  simp only [population_size]
  decide +kernel

theorem displayed_sub (q : C22ProjectiveRoot) : displayed ⊆ sectorMasks q 7 := by
  intro m hm
  rw [displayed_eq,Finset.mem_biUnion] at hm
  obtain ⟨k,_,hp⟩ := hm
  obtain ⟨p,hbox,rfl⟩ := Finset.mem_image.mp hp
  exact box_active q k hbox

theorem lower (q : C22ProjectiveRoot) : 2371600 ≤ (sectorMasks q 7).card :=
  displayed_size ▸ Finset.card_le_card (displayed_sub q)

/-- The other direction is a hypothesis, not a consequence of
the presence of a unique decoder on the displayed subset. -/
abbrev Upper (q : C22ProjectiveRoot) := (sectorMasks q 7).card ≤ 2371600

theorem exact_cover {q : C22ProjectiveRoot} (hu : Upper q) : sectorMasks q 7 = displayed :=
  (Finset.eq_of_subset_of_card_le (displayed_sub q) (hu.trans displayed_size.ge)).symm

theorem seven_from_upper {q : C22ProjectiveRoot} (hv : Visibility q) (hu : Upper q)
    (hd : (defects q).card = 677600) : SectorCheck q 7 :=
  seven_of_totals hv (le_antisymm hu (lower q)) hd

theorem dense_from_upper {q : C22ProjectiveRoot} (hv : Visibility q) (hu : Upper q)
    (hd : (defects q).card = 677600) :
    (c22ActualCanonicalDenseBalancedLabels q).card = 3968800 :=
  dense_of_totals hv (le_antisymm hu (lower q)) hd

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
