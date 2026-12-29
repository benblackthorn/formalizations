module

import Cyc22BandEight64NoHoleUnequalAffine
public import Cyc22BandSevenMajorityFiveLift
import Mathlib.Data.Finset.Lattice.Basic

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open AdjFold.Twelve
open AdjFold.Twelve.DoubleIndex (material slices by_keys fork)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

noncomputable section

open BandEight.NoHole64 (mount mount_card mount_sum shortPair short_card sectionSteps section_steps)
open BandEight.NoHole64.FullSigned (mount_inter)
open BandEight.ConstantRows (oriented_sizes)

/-- Each bit is a majority-layer choice, not a free permutation of
a mask already chosen. The two majority sizes differ from the minors. -/
abbrev Ticket := (Fin 2 × K × ↥sectionSteps × Fin 2 × K) × Fin 260

namespace Ticket

/-- Major row parity for the five-and-two ticket. -/
abbrev α (w : Ticket) := w.1.1
/-- Translation of the five-and-two row keys. -/
abbrev z (w : Ticket) := w.1.2.1
/-- Scale of the five-and-two row keys. -/
abbrev u (w : Ticket) := w.1.2.2.1.val
/-- Column parity specifying the four-element block. -/
abbrev β (w : Ticket) := w.1.2.2.2.1
/-- Translation of the four-and-three column keys. -/
abbrev c (w : Ticket) := w.1.2.2.2.2

theorem section_mem (w : Ticket) : w.u ∈ sectionSteps := w.1.2.2.1.property
theorem step_ne (w : Ticket) : w.u ≠ 0 := ((section_steps _).mp w.section_mem).1

/-- Row sites assembled from the five-and-two ticket. -/
@[expose] def row (w : Ticket) : Shore :=
  material fun b => if b = w.α then mount w.z w.u (longSet (rid w.2)) else shortPair w.z w.u

/-- Column sites assembled from the four-and-three ticket layers. -/
@[expose] def col (w : Ticket) : Shore :=
  material fun b =>
    mount w.c (slope w.2) (if b = w.β then left (cid w.2) else right (cid w.2))

/-- Seven-by-seven mask pair given by the ticket. -/
@[expose] def pair (w : Ticket) : Masks := (w.row,w.col)

theorem long (w : Ticket) : keys w.row w.α = mount w.z w.u (longSet (rid w.2)) := by
  rw [row,slices,ite_eq_left rfl]

theorem short (w : Ticket) : keys w.row (opp w.α) = shortPair w.z w.u := by
  rw [row,slices,ite_eq_right (opp_ne w.α)]

theorem quartet (w : Ticket) : keys w.col w.β = mount w.c (slope w.2) (left (cid w.2)) := by
  rw [col,slices,ite_eq_left rfl]

theorem triple (w : Ticket) :
    keys w.col (opp w.β) = mount w.c (slope w.2) (right (cid w.2)) := by
  rw [col,slices,ite_eq_right (opp_ne w.β)]

theorem sum_quartet (w : Ticket) : (∑ x ∈ keys w.col w.β,x) = 4*w.c := by
  obtain ⟨p,_,s,_⟩ := columns_valid (cid w.2)
  rw [w.quartet,mount_sum _ _ (slope_ne _) _ p,s,mul_zero,add_zero]

theorem long_size (w : Ticket) : (keys w.row w.α).card = 5 := by
  rw [w.long,mount_card _ _ w.step_ne]
  exact MajorityFive.long_size _

theorem short_size (w : Ticket) : (keys w.row (opp w.α)).card = 2 := by
  rw [w.short,short_card _ _ w.step_ne]

theorem quartet_size (w : Ticket) : (keys w.col w.β).card = 4 := by
  rw [w.quartet,mount_card _ _ (slope_ne _)]
  exact (columns_valid _).1

theorem triple_size (w : Ticket) : (keys w.col (opp w.β)).card = 3 := by
  rw [w.triple,mount_card _ _ (slope_ne _)]
  exact (columns_valid _).2.1

theorem row_shape (w : Ticket) :
    w.row.card = 7 ∧ majority w.row = 5 ∧ doubles w.row ≤ 2 := by
  obtain ⟨sum,big,dbl⟩ := oriented_sizes w.row w.α
  rw [w.long_size,w.short_size] at sum big
  refine ⟨by omega,by omega,?_⟩
  rw [← dbl]
  exact (Finset.card_le_card Finset.inter_subset_right).trans w.short_size.le

theorem col_shape (w : Ticket) :
    w.col.card = 7 ∧ majority w.col = 4 ∧ doubles w.col ≤ 1 := by
  obtain ⟨sum,big,dbl⟩ := oriented_sizes w.col w.β
  rw [w.quartet_size,w.triple_size] at sum big
  rw [w.quartet,w.triple,mount_inter _ _ (slope_ne _),mount_card _ _ (slope_ne _)] at dbl
  refine ⟨by omega,by omega,?_⟩
  rw [← dbl]
  exact (columns_valid _).2.2.2

theorem fits (w : Ticket) : Fits w.pair := by
  obtain ⟨_,five,u⟩ := w.row_shape
  obtain ⟨seven,four,v⟩ := w.col_shape
  change majority w.row + doubles w.col ≤ w.col.card ∧
    doubles w.row + majority w.col ≤ w.col.card
  constructor <;> omega

end Ticket

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
