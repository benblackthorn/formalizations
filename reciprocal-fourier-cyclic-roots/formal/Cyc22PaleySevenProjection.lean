module

public import Cyc22PaleySevenColour
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Lemmas

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField

theorem signed_projection (q : C22ProjectiveRoot) : ColumnProjection q := by
  intro U V p hm
  obtain ⟨hu,hv⟩ : U.card = 7 ∧ V.card = 8 :=
    mem_shape.mp (Finset.mem_filter.mp p).1
  have hs := shapes p
  have hd : doubles V = 0 := by omega
  have hh : majority V ≤ 5 := by omega
  have hk := key_total V
  have hx := key_majority V
  have he : 0 < (keys V 0).card := by omega
  have ho : 0 < (keys V 1).card := by omega
  have ha : Disjoint (keys V 0) (keys V 1) :=
    Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.card_eq_zero.mp ((key_inter V).trans hd))
  have ht : (keys V 0 ∪ keys V 1).card = 8 := by
    rw [Finset.card_union_of_disjoint ha,hk,hv]
  have hr : (c22OrderedFourierMinor q U V).rank < U.card := by
    rw [ordered_rank p,hu]; decide
  have hf := SixField.actual_fault (q := q) (U := U) (V := V) (a := 6) (b := 1)
    (by rw [hu]) hm.symm (by decide) (by rw [ht]; decide) hr
  obtain ⟨k,c,h₀,h₁⟩ := projected_keys he ho ht hf
  exact ⟨(k,c),pack_sub h₀ h₁⟩

theorem majority_six_count (q : C22ProjectiveRoot) :
    ((positiveSites q 7 8).filter (fun p => majority p.1 = 6)).card = 43560 :=
  projected_count (signed_projection q)

end SevenField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
