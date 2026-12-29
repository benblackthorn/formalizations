module

public import Cyc22PaleyNineMask
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Lemmas

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact BalancedSigns spectrum two_centres)

open Legendre.Kary.Signed.C22PrimeNewton (pushed sign_fibre signed_eq pos_iff)

attribute [local instance] primeFact

theorem hole_stats {E L : Keys} {z : F} (a : OneHole E L z) :
    (pack E L).card = 10 ∧ majority (pack E L) = 5 ∧ doubles (pack E L) = 0 := by
  rw [← key_majority,← key_inter,pack_size,pack_even,pack_odd,
    Finset.disjoint_iff_inter_eq_empty.mp a.separate,Finset.card_empty,a.even,a.odd]
  decide

theorem valid_extension {q : C22ProjectiveRoot} {U : Shore} {E L : Keys}
    {z : F} {A B : Signal} (hu : U.card = 7) (ha : majority U = 6)
    (a : OneHole E L z) (v : ChannelsAt q (keys U 0) (keys U 1) E L A B) :
    (U,pack E L) ∈ positiveSites q 7 10 := by
  obtain ⟨hv,hd,hr⟩ := hole_stats a
  obtain ⟨ht,_,hj⟩ := split_numbers U
  refine Finset.mem_filter.mpr ⟨mem_shape.mpr ⟨hu,hv⟩,?_,?_⟩
  · change majority U + doubles (pack E L) ≤ (pack E L).card ∧
      doubles U + majority (pack E L) ≤ (pack E L).card
    omega
  · apply positive_of_channels (A := A) (B := B)
    rw [pack_even,pack_odd]
    exact v

/-- Every actual ordered fitting positive (7,9) pair has a genuine
fitting positive parent. This direction does not assume a target mass. -/
theorem actual_parent {q : C22ProjectiveRoot} {U V : Shore}
    (hp : (U,V) ∈ positiveSites q 7 9) :
    ∃ W, V ⊆ W ∧ (U,W) ∈ positiveSites q 7 10 := by
  obtain ⟨hu,ha,hd,hr,hk⟩ := actual_nine_shape hp
  have hv : V.card = 9 := (mem_shape.mp (Finset.mem_filter.mp hp).1).2
  obtain ⟨h,b⟩ := actual_nine_keys hu hv ha hd hr
  obtain ⟨A,B,v⟩ := physical_channels hk
  obtain ⟨E,L,z,he,hl,ho,ht⟩ := complete_rows b h v
  exact ⟨pack E L,pack_sub he hl,valid_extension hu ha ho ht⟩

theorem nine_sites (q : C22ProjectiveRoot) : positiveSites q 7 9 = columnShadow := by
  apply Finset.Subset.antisymm _ (column_shadow_sub q)
  rintro ⟨U,V⟩ hp
  exact (mem_columnShadow q).mpr ⟨(mem_shape.mp (Finset.mem_filter.mp hp).1).2,actual_parent hp⟩

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
