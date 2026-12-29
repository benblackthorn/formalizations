module

import Cyc22BandEight64NoHoleUnequalAffine
public import Cyc22BandEight64FullSignedAddress
public import Cyc22BandEight64FullSignedScale
public import Cyc22BandEight64NoHoleUnequalWords
import Mathlib.Data.Finset.Lattice.Basic

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

open AdjFold.Twelve
open AdjFold.Twelve.DoubleIndex (material slices by_keys fork)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- A joint bank address, not an independent choice of its two
projections. The lift uses the minority step in the sign section
and an arbitrary nonzero column slope, even at equal means. -/
abbrev Ticket := LiftParameters × Fin 67

namespace Ticket

/-- Parity of the six long rows in a signed ticket. -/
abbrev bit (w : Ticket) := w.1.1
/-- Translation of the signed ticket row residues. -/
abbrev z (w : Ticket) := w.1.2.1
/-- Dilation of the signed ticket row residues. -/
abbrev d (w : Ticket) := w.1.2.2.1.val
/-- Translation of the signed ticket column residues. -/
abbrev center (w : Ticket) := w.1.2.2.2.1
/-- Slope of the signed ticket column coordinates. -/
abbrev slope (w : Ticket) := w.1.2.2.2.2.val
/-- Row representative selected by the signed ticket slot. -/
abbrev rid (w : Ticket) := (address w.2).2
/-- Column representative selected by the signed ticket slot. -/
abbrev cid (w : Ticket) := (address w.2).1
/-- Long residues of the signed ticket row representative. -/
abbrev longs (w : Ticket) := longSet w.rid
/-- Even column residues prescribed by the signed ticket. -/
abbrev P (w : Ticket) := left w.cid
/-- Odd column residues prescribed by the signed ticket. -/
abbrev N (w : Ticket) := right w.cid

theorem dmem (w : Ticket) : w.d ∈ sectionSteps := w.1.2.2.1.property
theorem dne (w : Ticket) : w.d ≠ 0 := ((section_steps _).mp w.dmem).1
theorem sne (w : Ticket) : w.slope ≠ 0 :=
  (Finset.mem_erase.mp w.1.2.2.2.2.property).1

/-- Row sites decoded from a full signed ticket. -/
@[expose] def row (w : Ticket) : Shore :=
  material fun b =>
    if b = w.bit then mount w.z w.d w.longs else shortPair w.z w.d

/-- Column sites decoded from a full signed ticket. -/
@[expose] def col (w : Ticket) : Shore :=
  material fun e => mount w.center w.slope (if e = 0 then w.P else w.N)

/-- Mask pair represented by a full signed ticket. -/
@[expose] def pair (w : Ticket) : Shore × Shore := (w.row,w.col)

theorem long (w : Ticket) : keys w.row w.bit = mount w.z w.d w.longs := by
  rw [row,slices,ite_eq_left rfl]

theorem short (w : Ticket) : keys w.row (opp w.bit) = shortPair w.z w.d := by
  rw [row,slices,ite_eq_right (opp_ne w.bit)]

theorem even (w : Ticket) : keys w.col 0 = mount w.center w.slope w.P := by
  rw [col,slices,ite_eq_left rfl]

theorem odd (w : Ticket) : keys w.col 1 = mount w.center w.slope w.N := by
  rw [col,slices,ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]

theorem sum_even (w : Ticket) : (∑ y ∈ keys w.col 0,y) = 4*w.center := by
  obtain ⟨hp,_,p,_,_⟩ := columns_valid w.cid
  rw [w.even,mount_sum _ _ w.sne _ hp,p,mul_zero,add_zero]

theorem long_size (w : Ticket) : (keys w.row w.bit).card = 6 := by
  rw [w.long,mount_card _ _ w.dne]
  exact FullSigned.long_size w.rid

theorem short_size (w : Ticket) : (keys w.row (opp w.bit)).card = 2 := by
  rw [w.short,short_card _ _ w.dne]

theorem row_shape (w : Ticket) :
    w.row.card = 8 ∧ majority w.row = 6 ∧ doubles w.row ≤ 2 := by
  obtain ⟨sum,big,dbl⟩ := ConstantRows.oriented_sizes w.row w.bit
  rw [w.long_size,w.short_size] at sum big
  refine ⟨sum.symm,big.symm,?_⟩
  rw [← dbl]
  exact (Finset.card_le_card Finset.inter_subset_right).trans w.short_size.le

theorem col_shape (w : Ticket) :
    w.col.card = 8 ∧ majority w.col = 4 ∧ doubles w.col ≤ 1 ∧
    (keys w.col 0).card = 4 ∧ (keys w.col 1).card = 4 := by
  obtain ⟨hp,hn,_,_,bound⟩ := columns_valid w.cid
  have p : (keys w.col 0).card = 4 := by rw [w.even,mount_card _ _ w.sne,hp]
  have n : (keys w.col 1).card = 4 := by rw [w.odd,mount_card _ _ w.sne,hn]
  obtain ⟨sum,big,dbl⟩ := ConstantRows.oriented_sizes w.col 0
  rw [show opp (0 : Fin 2) = 1 by decide,p,n] at sum big
  rw [show opp (0 : Fin 2) = 1 by decide,w.even,w.odd,mount_inter _ _ w.sne,
    mount_card _ _ w.sne] at dbl
  refine ⟨sum.symm,big.symm,?_,p,n⟩
  rw [← dbl]
  exact bound

theorem fits (w : Ticket) : Fits (w.row,w.col) := by
  obtain ⟨_,six,u⟩ := w.row_shape
  obtain ⟨eight,four,v,_,_⟩ := w.col_shape
  change majority w.row + doubles w.col ≤ w.col.card ∧
    doubles w.row + majority w.col ≤ w.col.card
  constructor <;> omega

/-- From the literal ordered shores recover bit, midpoint, row step,
even-column mean, joint column scale and the address. In particular,
we cannot use the sum gap as the scale in the centered case. -/
theorem pair_injective : Function.Injective pair := by
  intro w v eq
  have u : w.row = v.row := congrArg Prod.fst eq
  have t : w.col = v.col := congrArg Prod.snd eq
  have b : w.bit = v.bit := by
    rcases fork w.bit v.bit with h | h
    · exact h
    · have bad := w.long_size
      rw [u,h,v.short_size] at bad
      exact ((by decide : (2 : ℕ) ≠ 6) bad).elim
  have ds := w.short
  rw [u,b,v.short] at ds
  obtain ⟨z,d⟩ := short_unique w.dmem v.dmem ds.symm
  have co := w.sum_even
  rw [t,v.sum_even] at co
  have c := mul_left_cancel₀ (by decide : (4 : K) ≠ 0) co.symm
  have x := w.long
  have p := w.even
  have n := w.odd
  rw [u,b,v.long,z,d] at x
  rw [t,v.even,c] at p
  rw [t,v.odd,c] at n
  obtain ⟨cid,s⟩ := recover_scales v.center w.slope v.slope w.sne v.sne
    w.cid v.cid p.symm n.symm
  have rid : w.rid = v.rid := long_injective (mount_injective _ _ v.dne x.symm)
  have id : w.2 = v.2 := address_injective (Prod.ext cid rid)
  exact Prod.ext (Prod.ext b (Prod.ext z (Prod.ext (Subtype.ext d)
    (Prod.ext c (Subtype.ext s))))) id

end Ticket

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
