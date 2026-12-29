module

import Cyc22BandEight54Cover
public import Cyc22BandEight64FullSignedRecover

public section

open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
namespace FullSigned

noncomputable section

open AdjFold.Twelve
open AdjFold.Twelve.DoubleIndex (material slices by_keys fork)
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Original directed sector. No isolation, overlap, mean, scalar
normalization, or rank conditions are added to the defining filter. -/
@[expose] def sector (q : C22ProjectiveRoot) : Finset (Shore × Shore) :=
  (positiveSites q 8 8).filter fun p => majority p.1 = 6 ∧ majority p.2 = 4

theorem mem_sector (q : C22ProjectiveRoot) (U V : Shore) :
    (U,V) ∈ sector q ↔
      (U,V) ∈ positiveSites q 8 8 ∧ majority U = 6 ∧ majority V = 4 :=
  Finset.mem_filter

/-- Both room inequalities come from the original filter. In
particular the bound on the column overlap is not extra input. -/
theorem original_filter (q : C22ProjectiveRoot) {U V : Shore}
    (pos : (U,V) ∈ positiveSites q 8 8) :
    U.card = 8 ∧ V.card = 8 ∧ Fits (U,V) ∧ 0 < loss q (sites (U,V)) := by
  unfold positiveSites at pos
  obtain ⟨shapeUV,fit,lt⟩ := Finset.mem_filter.mp pos
  obtain ⟨hu,hv⟩ := mem_shape.mp shapeUV
  exact ⟨hu,hv,fit,lt⟩

theorem no_missed (q : C22ProjectiveRoot) {U V : Shore}
    (h : (U,V) ∈ sector q) : ∃ w : Ticket, w.pair = (U,V) := by
  obtain ⟨pos,six,four⟩ := (mem_sector q U V).mp h
  obtain ⟨hu,hv,fit,_⟩ := original_filter q pos
  have v2 : doubles V ≤ 2 := by
    have upper : majority U + doubles V ≤ V.card := fit.1
    omega
  obtain ⟨a,L,small⟩ := oriented_six_four hu hv six four
  have zero := (physical_iff L q fit).mp pos
  obtain ⟨d,hd,l,addr⟩ := joint_of_zero L q v2 zero
  obtain ⟨w,hw,_⟩ := reconstruct L small hd addr
  exact ⟨w,hw⟩

theorem no_extra (q : C22ProjectiveRoot) (w : Ticket) :
    w.pair ∈ sector q ∧ 7 ≤ (c22OrderedFourierMinor q w.row w.col).rank := by
  obtain ⟨L,addr⟩ := w.recover
  obtain ⟨_,six,_⟩ := w.row_shape
  obtain ⟨_,four,_,_,_⟩ := w.col_shape
  obtain ⟨zero,low⟩ := joint_to_physical L q w.slope w.sne w.2 addr
  have pos := (physical_iff L q w.fits).mpr zero
  exact ⟨(mem_sector q _ _).mpr ⟨pos,six,four⟩,low⟩

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
  renaming image_iff → belongs

theorem exact_image (q : C22ProjectiveRoot) :
    sector q = Finset.univ.image Ticket.pair := by
  ext p
  rcases p with ⟨U,V⟩
  rw [belongs]
  constructor
  · exact no_missed q
  · rintro ⟨w,hw⟩
    rw [← hw]
    exact (no_extra q w).1

theorem rank_unit (q : C22ProjectiveRoot) {U V : Shore}
    (mem : (U,V) ∈ sector q) :
    (c22OrderedFourierMinor q U V).rank = 7 ∧ loss q (sites (U,V)) = 1 := by
  obtain ⟨w,hw⟩ := no_missed q mem
  have hu' : w.row = U := congrArg Prod.fst hw
  have hv' : w.col = V := congrArg Prod.snd hw
  have ge := (no_extra q w).2
  rw [hu',hv'] at ge
  obtain ⟨hu,_,_,lt⟩ := original_filter q ((mem_sector q U V).mp mem).1
  rw [loss_sites] at lt ⊢
  change 0 < (U.card : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ) at lt
  change (c22OrderedFourierMinor q U V).rank = 7 ∧
    (U.card : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ) = 1
  constructor <;> omega

/-- Exact input for the six-four field in the directed sector join.
The opposite orientation is handled once by the join, not here. -/
theorem sixFour (q : C22ProjectiveRoot) :
    ((positiveSites q 8 8).filter fun T =>
      majority T.1 = 6 ∧ majority T.2 = 4).card = 810700 := by
  change (sector q).card = 810700
  rw [exact_image,Finset.card_image_of_injective _ Ticket.pair_injective,
    Finset.card_univ,Fintype.card_prod,lifts_count,Fintype.card_fin]

end

end FullSigned
end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.NoHole64
