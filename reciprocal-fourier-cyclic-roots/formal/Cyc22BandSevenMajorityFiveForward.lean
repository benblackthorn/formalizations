module

public import Cyc22PaleyBandSevenPartition
public import Cyc22PaleyBandSevenSingleBalance
import Cyc22PaleyBandSevenDirection
import Cyc22PaleyBandSevenSingleSubtraction
import Cyc22SquareLossBudget
import Cyc22SquareNullity
import Cyc22SquareIncidence
import Cyc22PaleyBandSevenSingleGate
import Mathlib.Data.Finset.Card

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

/-- The original, directed filter. It still includes removable labels. -/
@[expose] def raw (q : C22ProjectiveRoot) : Finset Masks :=
  (positiveSites q 7 7).filter fun p => majority p.1 = 5 ∧ majority p.2 = 4

theorem raw_data (q : C22ProjectiveRoot) {U V : Shore} (h : (U,V) ∈ raw q) :
    U.card = 7 ∧ V.card = 7 ∧ majority U = 5 ∧ majority V = 4 ∧
      Fits (U,V) ∧ doubles V ≤ 1 ∧
      (c22OrderedFourierMinor q U V).rank = 6 ∧ loss q (sites (U,V)) = 1 := by
  obtain ⟨pos,five,four⟩ := Finset.mem_filter.mp h
  change majority U = 5 at five
  change majority V = 4 at four
  obtain ⟨hs,hf,hl⟩ := Finset.mem_filter.mp pos
  obtain ⟨hu,hv⟩ : U.card = 7 ∧ V.card = 7 := mem_shape.mp hs
  obtain ⟨a,b,_⟩ := positive_bounds (q := q) (U := U) (V := V) (by omega) hf hl
  refine ⟨hu,hv,five,four,hf,?_⟩
  rw [loss_sites] at hl ⊢
  change 0 < (U.card : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ) at hl
  change doubles V ≤ 1 ∧ (c22OrderedFourierMinor q U V).rank = 6 ∧
    (U.card : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ) = 1
  obtain ⟨su,lu,_⟩ := split_numbers U
  obtain ⟨sv,lv,_⟩ := split_numbers V
  omega

theorem split_forward (q : C22ProjectiveRoot) :
    forward q = raw q ∪ Single.populated q := by
  ext T
  rcases T with ⟨U,V⟩
  rw [Finset.mem_union]
  constructor
  · intro h
    obtain ⟨pos,visit⟩ := Finset.mem_filter.mp h
    have dir : majority V < majority U := (direction pos).1.mp visit
    have data := Finset.mem_filter.mp pos
    obtain ⟨hu,hv⟩ : U.card = 7 ∧ V.card = 7 := mem_shape.mp data.1
    have a := (positive_bounds (q := q) (U := U) (V := V) (by omega)
      data.2.1 data.2.2).2.1
    have l := data.2.2
    rw [loss_sites] at l
    change 0 < (U.card : ℤ) - ((c22OrderedFourierMinor q U V).rank : ℤ) at l
    obtain ⟨sum,minor,_⟩ := split_numbers V
    by_cases six : majority U = 6
    · exact .inr (Finset.mem_filter.mpr ⟨pos,six⟩)
    · exact .inl (Finset.mem_filter.mpr ⟨pos,by
        change majority U = 5 ∧ majority V = 4
        omega⟩)
  · intro h
    rcases h with h | h
    · obtain ⟨pos,h₅,h₄⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨pos,(direction pos).1.mpr (by omega)⟩
    · obtain ⟨pos,six⟩ := Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨pos,(Single.six_orientation pos six).1⟩

/-- No band total is used to infer a missing slice. The removable
contribution is the one from the same forward filter. -/
theorem recover_tight (q : C22ProjectiveRoot) (h : (raw q).card = 629200) :
    ((remaining q).filter fun T => majority T.1 = 5).card = 435600 ∧
    (remaining q).card = 484000 ∧ bandTotal 7 = 1587520 := by
  have dis : Disjoint (raw q) (Single.populated q) := by
    apply Finset.disjoint_left.mpr
    intro p hp hs
    have a : majority p.1 = 5 := (Finset.mem_filter.mp hp).2.1
    have b : majority p.1 = 6 := (Finset.mem_filter.mp hs).2
    omega
  have f := forward_count q
  rw [split_forward,Finset.card_union_of_disjoint dis,h,
    Single.Factor.Count.populated_ordered] at f
  have r : (remaining q).card = 484000 := by omega
  have parts := seven_remaining_partition q
  rw [r,Single.Factor.Count.tight_six] at parts
  refine ⟨by omega,r,?_⟩
  exact (seventh_iff q).mpr r

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandSeven.MajorityFive
