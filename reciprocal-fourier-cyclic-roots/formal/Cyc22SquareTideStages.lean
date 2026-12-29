module

public import Cyc22SquareTideOriginal

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo
open GapTwo.LocalRoute
open scoped Classical

namespace Grading
namespace Regular

open Cyc22.LengthInterface

namespace Tide

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Keel Keel.Pair
open Hub.InColors.Gallery

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- Deficient width-ten cells with a lower bound on the first low count. -/
@[expose] noncomputable def pool (q : ℂ) (i : ℕ) :=
  (positive q 10).filter fun p => i≤low p.1

/-- Deficient width-ten cells with fixed first low count and bounded second count. -/
@[expose] noncomputable def lane (q : ℂ) (i j : ℕ) :=
  (positive q 10).filter fun p => low p.1=i ∧ j≤low p.2

theorem pool_step (q : ℂ) (i : ℕ) :
    (pool q i).card=(lane q i (i+1)).card+(pool q (i+1)).card := by
  have h : pool q i=lane q i (i+1) ∪ pool q (i+1) := by
    ext p
    simp only [pool,lane,Finset.mem_filter,Finset.mem_union]
    constructor
    · rintro ⟨hp,d⟩
      have t := strict_sizes hp
      by_cases z : low p.1=i
      · exact .inl ⟨hp,z,Nat.succ_le_of_lt (by simpa only [z] using t.2.1)⟩
      · exact .inr ⟨hp,Nat.succ_le_of_lt (lt_of_le_of_ne d (Ne.symm z))⟩
    · rintro (⟨hp,g,_⟩|⟨hp,g⟩)
      · exact ⟨hp,g.symm.le⟩
      · exact ⟨hp,le_trans (Nat.le_succ i) g⟩
  have d : Disjoint (lane q i (i+1)) (pool q (i+1)) := by
    refine Finset.disjoint_left.mpr ?_
    intro p h k
    have l := (Finset.mem_filter.mp h).2.1
    have u := (Finset.mem_filter.mp k).2
    rw [l] at u
    exact (not_le_of_gt (Nat.lt_succ_self i)) u
  rw [h,Finset.card_union_of_disjoint d]

theorem lane_step (q : ℂ) (i j : ℕ) :
    (lane q i j).card=(slab q i j).card+(lane q i (j+1)).card := by
  have h : lane q i j=slab q i j ∪ lane q i (j+1) := by
    ext p
    simp only [lane,in_slab,Finset.mem_filter,Finset.mem_union]
    constructor
    · rintro ⟨hp,e,d⟩
      by_cases z : low p.2=j
      · exact .inl ⟨hp,e,z⟩
      · exact .inr ⟨hp,e,Nat.succ_le_of_lt (lt_of_le_of_ne d (Ne.symm z))⟩
    · rintro (⟨hp,e,g⟩|⟨hp,e,g⟩)
      · exact ⟨hp,e,g.symm.le⟩
      · exact ⟨hp,e,le_trans (Nat.le_succ j) g⟩
  have d : Disjoint (slab q i j) (lane q i (j+1)) := by
    refine Finset.disjoint_left.mpr ?_
    intro p h k
    have l := ((in_slab q p i j).mp h).2.2
    have u := (Finset.mem_filter.mp k).2.2
    rw [l] at u
    exact (not_le_of_gt (Nat.lt_succ_self j)) u
  rw [h,Finset.card_union_of_disjoint d]

end Tide
end Regular
end Grading
end Cyc22.Rect
