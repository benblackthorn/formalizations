module

public import Cyc22BandEight54Tickets
public import Cyc22BandEight54Transfer
import Mathlib.Data.Finset.Lattice.Basic

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → K

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open scoped BigOperators
open NoHole64
open AdjFold.Twelve
open AdjFold.Twelve.DoubleIndex (material slices by_keys fork)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

noncomputable section

namespace Ticket

/-- Row mask obtained by translating and dilating both ticket tuples. -/
@[expose] def row (w : Ticket) : Shore :=
  material fun b =>
    if b = w.bit then mount w.z w.d (longSet w.rid)
    else mount w.z w.d (shortSet w.sid)

/-- Column mask obtained by translating and dilating both ticket residue sets. -/
@[expose] def col (w : Ticket) : Shore :=
  material fun b => mount w.center w.e (if b = 0 then P w.cid else N w.cid)

/-- Joint row and column masks specified by the ticket. -/
@[expose] def pair (w : Ticket) : Shore × Shore := (w.row,w.col)

theorem long (w : Ticket) : keys w.row w.bit = mount w.z w.d (longSet w.rid) := by
  rw [row,slices,ite_eq_left rfl]

theorem short (w : Ticket) : keys w.row (opp w.bit) = mount w.z w.d (shortSet w.sid) := by
  rw [row,slices,ite_eq_right (opp_ne w.bit)]

theorem even (w : Ticket) : keys w.col 0 = mount w.center w.e (P w.cid) := by
  rw [col,slices,ite_eq_left rfl]

theorem odd (w : Ticket) : keys w.col 1 = mount w.center w.e (N w.cid) := by
  rw [col,slices,ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]

theorem short_total (w : Ticket) : (∑ y ∈ keys w.row (opp w.bit),y) = 3*w.z := by
  obtain ⟨h,m⟩ := row_data w.sid
  rw [w.short,affine_sum _ _ _ w.dne,h,m,mul_zero,add_zero,Nat.cast_ofNat]

theorem even_total (w : Ticket) : (∑ y ∈ keys w.col 0,y) = 4*w.center := by
  obtain ⟨h,_,m,_,_⟩ := columns_valid w.cid
  rw [w.even,affine_sum _ _ _ w.ene,h,m,mul_zero,add_zero,Nat.cast_ofNat]

theorem shape (w : Ticket) : Shape w.row w.col w.bit := by
  obtain ⟨p,n,_,_,_⟩ := columns_valid w.cid
  constructor
  · rw [w.long,mount_card _ _ w.dne,long_size w.rid]
  · rw [w.short,mount_card _ _ w.dne,(row_data w.sid).1]
  · rw [w.even,mount_card _ _ w.ene,p]
  · rw [w.odd,mount_card _ _ w.ene,n]

theorem row_shape (w : Ticket) :
    w.row.card = 8 ∧ majority w.row = 5 ∧ doubles w.row ≤ 3 := by
  obtain ⟨sum,big,dbl⟩ := ConstantRows.oriented_sizes w.row w.bit
  rw [w.shape.x,w.shape.y] at sum big
  refine ⟨sum.symm,big.symm,?_⟩
  rw [← dbl]
  exact (Finset.card_le_card Finset.inter_subset_right).trans w.shape.y.le

theorem col_shape (w : Ticket) :
    w.col.card = 8 ∧ majority w.col = 4 ∧ doubles w.col ≤ 2 := by
  obtain ⟨sum,big,dbl⟩ := ConstantRows.oriented_sizes w.col 0
  rw [show opp (0 : Fin 2) = 1 by decide,w.shape.p,w.shape.n] at sum big
  rw [show opp (0 : Fin 2) = 1 by decide,w.even,w.odd,
    FullSigned.mount_inter _ _ w.ene,mount_card _ _ w.ene] at dbl
  refine ⟨sum.symm,big.symm,?_⟩
  rw [← dbl]
  exact (columns_valid w.cid).2.2.2.2

theorem fits (w : Ticket) : Fits (w.row,w.col) := by
  obtain ⟨_,five,u⟩ := w.row_shape
  obtain ⟨eight,four,v⟩ := w.col_shape
  change majority w.row + doubles w.col ≤ w.col.card ∧
    doubles w.row + majority w.col ≤ w.col.card
  constructor <;> omega

theorem outer {z d e : K} {X Y : Finset K}
    (h : mount z d X = mount z e Y) : mount 0 d X = mount 0 e Y := by
  apply mount_injective z 1 one_ne_zero
  rw [FullSigned.mount_comp,FullSigned.mount_comp,one_mul,one_mul,h]

/-- Recover the two independent scales before recovering the long row.
Translations alone do not distinguish the two possible scale intervals. -/
theorem pair_injective : Function.Injective pair := by
  intro w v eq
  have u : w.row = v.row := congrArg Prod.fst eq
  have t : w.col = v.col := congrArg Prod.snd eq
  have b : w.bit = v.bit := by
    rcases fork w.bit v.bit with h | h
    · exact h
    · have bad := w.shape.x
      rw [u,h,v.shape.y] at bad
      omega
  have z : w.z = v.z := by
    have s := w.short_total
    rw [u,b,v.short_total] at s
    exact mul_left_cancel₀ (by decide : (3 : K) ≠ 0) s.symm
  have c : w.center = v.center := by
    have p := w.even_total
    rw [t,v.even_total] at p
    exact mul_left_cancel₀ (by decide : (4 : K) ≠ 0) p.symm
  have x := w.long
  have y := w.short
  have p := w.even
  have n := w.odd
  rw [u,b,v.short,z] at y
  rw [t,v.even,c] at p
  rw [t,v.odd,c] at n
  have ry : w.rs = v.rs := row_injective (outer y.symm)
  have ce : w.cs = v.cs := column_injective (Prod.ext (outer p.symm) (outer n.symm))
  have d : w.d = v.d := congrArg (fun r : RowScale => factor r.2) ry
  rw [u,b,v.long,z,d] at x
  have j : w.rid = v.rid := long_injective (mount_injective v.z v.d v.dne x.symm)
  exact reconstruct b z c ry ce j

end Ticket

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
