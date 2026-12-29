module

public import Cyc22EraseLiveThreeSolution

public section

/- No support simplification is hidden in this exclusion. The punctured
   minus case uses the actual other view, with arms interchanged. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Mix
open scoped BigOperators Classical

theorem no_one {q : ℂ} {R C : Finset G}
    (hq : IsPrimitiveRoot q 22) (seat : Order.Ready R C)
    (live : Live q R C) (v1 : (doubled R).card=1) : False := by
  obtain ⟨y,st,it⟩ := short_key seat.1.narrow seat.1.beginKeys.1 seat.1.beginKeys.2
  obtain ⟨s,ss,js⟩ := picked_three (holes C)
    ((complementary C seat.1.col).1.trans seat.1.narrow)
  obtain ⟨h,w,line⟩ := live.2.2.2
  have z := Probe.right_view hq line seat.1 v1.le it js
  have g := Probe.left_view hq line seat.1 v1.le it js
  have digits := verified st ss (Lifts.restricted hq st z v1)
  have sz : (alone R).card=3 ∨ (alone R).card=4 := by
    have a := alone_size R
    have b := seat.1.wide
    rw [v1, Nat.add_comm] at a
    rcases b with four|five
    · exact Or.inl (Nat.succ.inj (a.trans four))
    · exact Or.inr (Nat.succ.inj (a.trans five))
  obtain ⟨p,o⟩ := seat.1.pivot v1
  have bare : 0 ∉ alone R ∧ 1 ∉ alone R := by
    have x : 0 ∈ doubled R := by rw [p]; simp
    have y : 1 ∈ missed R := by rw [o]; simp
    exact ⟨fun m => (Finset.mem_filter.mp m).2.1 (Finset.mem_filter.mp x).2.1,
      fun m => (Finset.mem_filter.mp y).2.2 (Finset.mem_filter.mp m).2.2⟩
  have over : (Triple.triple (I y) ∩ Triple.triple s).card ≤ 1 := by
    rw [← it,← js]
    have a := overlap_card C
    have b := seat.1.narrow
    have wall := seat.1.branch
    exact wall.small_overlap v1.le (a.trans b)
  rcases narrow_left st ss over digits (narrow_row sz bare.1 bare.2) with e|e|e
  · exact Half.punctured hq seat.1 v1 st ss z g (Or.inl e)
  · exact Half.punctured hq seat.1 v1 st ss z g (Or.inr e)
  rw [e] at digits
  exact symmetric_out (Order.last_key seat it) ss digits over

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Mix
end
