module

public import Cyc22PaleyDependence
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

/-- Row parameters consisting of a residue and two binary choices. -/
abbrev RowParam := F × Bool × Bool
/-- Column parameters consisting of a residue and a colour choice. -/
abbrev ColParam := F × Bool

/-- Row mask built from a singleton and the majority residues in either order. -/
@[expose] def rowCode (r : RowParam) : Shore :=
  match r.2.2 with
  | true => pack {r.1} (majorKeys r.1 r.2.1)
  | false => pack (majorKeys r.1 r.2.1) {r.1}

/-- Column mask from opposite colours translated by the same amount. -/
@[expose] def colCode (v : ColParam) : Shore :=
  pack (unshift v.1 (colour v.2)) (unshift v.1 (colour (!v.2)))

theorem row_stats (r : RowParam) :
    (rowCode r).card = 7 ∧ majority (rowCode r) = 6 ∧ doubles (rowCode r) = 1 := by
  rcases r with ⟨y,b,o⟩
  have hy : y ∈ majorKeys y b := major_mem.mpr (by rw [sub_self]; exact colour_nz b)
  have hs : ({y} : Keys) ⊆ majorKeys y b := Finset.singleton_subset_iff.mpr hy
  rw [← key_majority,← key_inter]
  cases o <;> simp only [rowCode,pack_size,
    pack_even,pack_odd,major_size,Finset.card_singleton,Finset.inter_eq_left.mpr hs,
    Finset.inter_eq_right.mpr hs] <;> decide

theorem col_stats (v : ColParam) :
    (colCode v).card = 10 ∧ majority (colCode v) = 5 ∧ doubles (colCode v) = 0 := by
  have hd := Finset.disjoint_iff_inter_eq_empty.mp (colour_hole v.1 v.2).separate
  rw [← key_majority,← key_inter,colCode,pack_size,pack_even,pack_odd,hd,
    Finset.card_empty,unshift_card,unshift_card,colour_card,colour_card]
  decide

theorem codes_fit (r : RowParam) (v : ColParam) : Fits (rowCode r,colCode v) := by
  obtain ⟨_,ha,hj⟩ := row_stats r
  obtain ⟨hv,hd,hr⟩ := col_stats v
  change majority (rowCode r) + doubles (colCode v) ≤ (colCode v).card ∧
    doubles (rowCode r) + majority (colCode v) ≤ (colCode v).card
  omega

theorem codes_positive (q : C22ProjectiveRoot) (r : RowParam) (v : ColParam) :
    (rowCode r,colCode v) ∈ positiveSites q 7 10 := by
  refine Finset.mem_filter.mpr ⟨mem_shape.mpr ⟨(row_stats r).1,(col_stats v).1⟩,
    codes_fit r v,?_⟩
  rcases r with ⟨y,b,o⟩
  have h := paley_channels q v.1 y v.2 b (Finset.Subset.refl _)
  cases o
  · apply positive_of_channels (A := paleyWord q v.1 y v.2 b) (B := unitPulse y)
    simpa only [rowCode,colCode,pack_even,pack_odd] using h
  · apply positive_of_channels (A := unitPulse y) (B := paleyWord q v.1 y v.2 b)
    simpa only [rowCode,colCode,pack_even,pack_odd] using h.swap

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
