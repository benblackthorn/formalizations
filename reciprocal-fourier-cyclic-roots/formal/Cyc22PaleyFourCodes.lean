module

public import Cyc22PaleyFourSynthesis
public import Cyc22PaleyDependence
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

/-- Row parameters for the four-position configuration. -/
abbrev FourRow := F × Fin 5 × Bool
/-- Column parameters with a centre and two distinct offsets. -/
abbrev FourCol := F × FourOffsets

/-- Row consisting of a singleton and a symmetric triple in either order. -/
@[expose] def fourRow (r : FourRow) : Shore :=
  match r.2.2 with
  | true => pack {r.1} (fourTriple r.1 r.2.1)
  | false => pack (fourTriple r.1 r.2.1) {r.1}

/-- Column mask made from two opposite pairs about a common centre. -/
@[expose] def fourCol (s : FourCol) : Shore :=
  pack (fourWings s.1 s.2.val.1) (fourWings s.1 s.2.val.2)

theorem four_row_stats (r : FourRow) :
    (fourRow r).card = 4 ∧ majority (fourRow r) = 3 ∧ doubles (fourRow r) = 1 := by
  rcases r with ⟨w,i,b⟩
  have hs : ({w} : Keys) ⊆ fourTriple w i :=
    Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
  rw [← key_majority,← key_inter]
  cases b <;> simp only [fourRow,pack_size,pack_even,pack_odd,four_triple_size,
    Finset.inter_eq_left.mpr hs,Finset.inter_eq_right.mpr hs,Finset.card_singleton] <;> decide

theorem four_col_stats (s : FourCol) :
    (fourCol s).card = 4 ∧ majority (fourCol s) = 2 ∧ doubles (fourCol s) = 0 := by
  have he := Finset.disjoint_iff_inter_eq_empty.mp (four_pair_disjoint s.1 s.2.property)
  rw [← key_majority,← key_inter,fourCol,pack_size,pack_even,pack_odd,
    he,Finset.card_empty,four_wings_size,four_wings_size]
  decide

theorem four_codes_positive (q : C22ProjectiveRoot) (r : FourRow) (s : FourCol) :
    (fourRow r,fourCol s) ∈ positiveSites q 4 4 := by
  obtain ⟨hr,ha,hj⟩ := four_row_stats r
  obtain ⟨hs,hd,hk⟩ := four_col_stats s
  refine Finset.mem_filter.mpr ⟨mem_shape.mpr ⟨hr,hs⟩,?_,?_⟩
  · change majority (fourRow r) + doubles (fourCol s) ≤ (fourCol s).card ∧
      doubles (fourRow r) + majority (fourCol s) ≤ (fourCol s).card
    omega
  rcases r with ⟨w,i,b⟩
  obtain ⟨A,B,g⟩ := four_synthesis q s.1 w i s.2.val.1 s.2.val.2
  cases b
  · apply positive_of_channels (A := A) (B := B)
    simpa only [fourRow,fourCol,pack_even,pack_odd] using g
  · apply positive_of_channels (A := B) (B := A)
    simpa only [fourRow,fourCol,pack_even,pack_odd] using g.swap

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
