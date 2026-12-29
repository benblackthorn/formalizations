module

public import Cyc22SquareTideStages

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

theorem pool_first (q : ℂ) : positive q 10=pool q 1 := by
  ext p
  simp only [pool,Finset.mem_filter]
  exact ⟨fun t => ⟨t,(strict_sizes t).1⟩,And.left⟩

theorem pool_end (q : ℂ) : (pool q 5).card=0 := by
  apply Finset.card_eq_zero.mpr
  ext p
  simp only [Finset.notMem_empty,iff_false]
  intro hp
  obtain ⟨m,d⟩ := Finset.mem_filter.mp hp
  obtain ⟨_,ord,top⟩ := strict_sizes m
  exact (not_le_of_gt (lt_of_lt_of_le ord top)) d

theorem lane_end (q : ℂ) (i : ℕ) : (lane q i 6).card=0 := by
  apply Finset.card_eq_zero.mpr
  ext p
  simp only [Finset.notMem_empty,iff_false]
  intro hp
  obtain ⟨m,_,d⟩ := Finset.mem_filter.mp hp
  have top := (strict_sizes m).2.2
  exact (by decide : ¬ (6 : ℕ) ≤ 5) (le_trans d top)

theorem original_lanes (q : ℂ) :
    (positive q 10).card=(lane q 1 2).card + (lane q 2 3).card +
      (lane q 3 4).card + (lane q 4 5).card := by
  rw [pool_first,pool_step q 1,pool_step q 2,pool_step q 3,pool_step q 4,
    pool_end]
  ring

end Tide
end Regular
end Grading
end Cyc22.Rect
