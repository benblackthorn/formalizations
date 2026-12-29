module

public import Cyc22EraseLiveThreeObstruct

public section

/- On actual Seats, first prove the holes disjoint. No converse from a
   parity or moment screen, and no standalone count is used. -/
open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Order
open scoped BigOperators Classical

/-- Coverage of ordered legal data with disjoint triads passing the moment tests. -/
@[expose] def DisjointTop : Prop :=
  ∀ (r : Dyad) (M : Finset Axis) (y : Axis) (s : Triad), (y = 2 ∨ y = 3) →
    r.1.val < r.2.val → Rise s → Legal r M y s →
    (Triple.triple (I y) ∩ Triple.triple s).card = 0 → Moment.Pass r M y s →
    First.flat (stroke P r (I y) s M) → Located (Rkeys r M) (Ckeys y s)

variable {q : ℂ} {R C : Finset G} {y : Axis} {s : Triad}

theorem disjoint_visit (top : DisjointTop) (hq : IsPrimitiveRoot q 22)
    (seat : Ready R C) (live : Live q R C) (two : (doubled R).card = 2)
    (st : Separate (I y)) (ss : Separate s) (order : Rise s)
    (it : short C = Triple.triple (I y)) (js : holes C = Triple.triple s) :
    Located R C := by
  have pp : doubled R = Triple.pair P := seat.1.dyad two
  obtain ⟨r,nr,inc,qq⟩ := increasing_pair (missed R)
    ((complementary R seat.1.row).2.trans two)
  have legal : Legal r (alone R) y s := by
    refine ⟨nr,?_,?_,?_,?_,st,ss,?_⟩
    · have e := alone_size R
      have d := seat.1.wide
      exact two_removed e two d
    · rw [← pp,← qq,Finset.disjoint_left]
      exact fun _ a b => (Finset.mem_filter.mp b).2.1 (Finset.mem_filter.mp a).2.1
    · rw [← pp,Finset.disjoint_left]
      exact fun _ a b => (Finset.mem_filter.mp b).2.1 (Finset.mem_filter.mp a).2.1
    · rw [← qq,Finset.disjoint_left]
      exact fun _ a b => (Finset.mem_filter.mp a).2.2 (Finset.mem_filter.mp b).2.2
    · change (Triple.triple (I y) ∩ Triple.triple s).card = 0 ∨
        (Triple.triple (I y) ∩ Triple.triple s).card = 2 ∨
        (Triple.triple (I y) ∩ Triple.triple s).card = 3
      rw [← it,← js]
      have o := overlap_card C
      have c := seat.1.narrow
      have f := seat.1.branch
      exact f.two_overlap two (o.trans c)
  have a := necessary hq live P r (I y) s st ss pp qq it js
  have empty : (Triple.triple (I y) ∩ Triple.triple s).card = 0 := by
    rcases legal.overlap with h|h|h
    · exact h
    · rw [← it,← js] at h
      exact (Parity.no_two hq live pp qq nr legal.pq legal.pm legal.qm legal.cards
        seat.1.narrow ((complementary C seat.1.col).1.trans seat.1.narrow) h).elim
    · exact (Parity.no_three (last_key seat it) inc order legal a h).elim
  have v := top r (alone R) y s (last_key seat it) inc order legal empty
    (Moment.physical legal a) a
  unfold Rkeys Ckeys at v
  rw [← pp,← qq,← js,← it,← recover_row R,← recover_col C] at v
  exact v

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Order
end
