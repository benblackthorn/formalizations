module

public import Cyc22DigitsLabelCentralFlatJetFullRead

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

/-- All masks represented by physical column codes. -/
abbrev fullColumns : Finset Shore := Finset.univ.image physicalColumn
/-- Sector-two masks without any doubled column residue. -/
abbrev plainSlice (q : C22ProjectiveRoot) : Finset Masks :=
  (sectorMasks q 2).filter fun m => doubles m.2 = 0

theorem full_restrict (q : C22ProjectiveRoot) :
    restrictTwo q fullColumns = plainSlice q := by
  apply Finset.ext
  rintro ⟨U,V⟩
  rw [restrictTwo,plainSlice,Finset.mem_filter,Finset.mem_filter]
  constructor
  · rintro ⟨hm,hv⟩
    change V ∈ fullColumns at hv
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hv
    exact ⟨hm,(physical_data p).2.2⟩
  · rintro ⟨hm,hr⟩
    obtain ⟨_,c,h,d,_,_,_,_,_,hv,_⟩ := actual_full.mp ⟨hm,hr⟩
    exact ⟨hm,Finset.mem_image.mpr ⟨(c,h,d),Finset.mem_univ _,hv⟩⟩

/-- Fixed column, fixed majority row parity, original unordered
minority and omission triples. The four 013 overlaps enter only C. -/
theorem plain_per (q : C22ProjectiveRoot) (f : Tariff) (w : ℤ) (b : Bool)
    (V : Shore) (hv : V ∈ fullColumns) :
    (∑ Y ∈ trays, charges q f w b V Y) =
      770*f (0,0)+935*f (1,0)+165*f (0,1)+1980*f (2,1) := by
  obtain ⟨⟨c,h,d⟩,_,rfl⟩ := Finset.mem_image.mp hv
  have he (e : Bool) := batch_sum (charges q f w b (physicalColumn (c,h,d))) e
    (cCost e f + rCost e true f) (fun p hp => full_charges q f w b c h d hp)
  rw [← trays_split,Finset.sum_union batch_apart,he true,he false,
    c_charge,c_charge,r_sym_charge,r_skew_full]
  norm_num; ring

/-- Ordered sector-2 pairs with no repeated column key, marked
by both support coordinates and by simultaneous complement survival. -/
theorem plain_total (q : C22ProjectiveRoot) (f : Tariff) (w : ℤ) :
    (∑ m ∈ plainSlice q, taggedPrice q f w m) =
      67760*f (0,0)+82280*f (1,0)+14520*f (0,1)+174240*f (2,1) := by
  rw [← full_restrict,ledger_total q fullColumns f w _ (plain_per q f w),
    show fullColumns.card = 44 from physical_card]
  norm_num; ring

end TripleJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
