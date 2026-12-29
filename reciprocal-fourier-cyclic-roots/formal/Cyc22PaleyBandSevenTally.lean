module

public import Cyc22PaleyBandSevenValues
public import Cyc22PaleyAdjacentSeven
import Mathlib.Data.Finset.Card

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

/-- Three rectangular counts already supplied at the same root, with
neither a change of sign nor the folded multiplicity. -/
theorem column_count (q : C22ProjectiveRoot) : (byColumn q).card = 406560 := by
  have h := column_equation q
  rw [AdjFold.seven_ordered,seven_nine_count,seven_ten_count] at h
  omega

/-- These squares have no allowable tag deletion on either shore.
This predicate concerns the original dependence, not its transpose. -/
@[expose] def tight (q : C22ProjectiveRoot) :=
  (positiveSites q 7 7).filter fun T => base q T = T

theorem partition_labels (q : C22ProjectiveRoot) :
    positiveSites q 7 7 = (byColumn q ∪ byRow q) ∪ tight q := by
  ext T
  simp only [byColumn,byRow,tight,Finset.mem_union,Finset.mem_filter]
  constructor
  · intro hT
    by_cases hc : 7 < (base q T).2.card
    · exact .inl (.inl ⟨hT,hc⟩)
    by_cases hr : (base q T).1.card < 7
    · exact .inl (.inr ⟨hT,hr⟩)
    have hs := mem_shape.mp (Finset.mem_filter.mp hT).1
    have hb := base_below q T
    have hu := Finset.eq_of_subset_of_card_le hb.1 (by omega)
    have hv := Finset.eq_of_subset_of_card_le hb.2 (by omega)
    exact .inr ⟨hT,Prod.ext hu hv.symm⟩
  · rintro ((h|h)|h) <;> exact h.1

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
