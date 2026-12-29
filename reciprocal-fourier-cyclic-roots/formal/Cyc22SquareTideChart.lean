module

public import Cyc22SquareTideActualTest

import Mathlib.Data.ZMod.Basic

public section

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo
open GapTwo.LocalRoute
open scoped Classical

namespace Grading
namespace Regular

open Cyc22.LengthInterface
open Cyc22.Eleven.Fixture.Transport hiding Code

namespace Tide

open _root_.Cyc22.Rect.Grading.Regular.Singleton Singleton.Panel Singleton.Panel.Parade
open Lag.Five Beacon
open Keel Keel.Pair
open Hub.InColors.Gallery

namespace Coast
open Recovery
attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- First component: the actual short keys. Second component:
the vacant long keys, including every vacancy on just that layer. -/
abbrev Tile := Finset Key × Finset Key
/-- A pair of tiles, one for each shore. -/
abbrev Duel := Tile × Tile

/-- The sum of the keys of a finite set. -/
@[expose] def center :=
  @Cyc22.Rect.Grading.Regular.Singleton.Panel.Parade.Hub.InColors.Gallery.Harbor.total

/-- The two sets have sizes r and r plus one, and the first has sum zero. -/
@[expose] def Ready (r : ℕ) (P : Tile) : Prop :=
  P.1.card=r ∧ P.2.card=r+1 ∧ center P.1=0

instance (r : ℕ) (P : Tile) : Decidable (Ready r P) := by
  unfold Ready
  infer_instance

/-- Form the shore with bit false from the complement of the second set and the first set. -/
@[expose] def bare (P : Tile) := bed false P.2ᶜ P.1

/-- Require the stated overlap bound on the second tile and the ten by ten test on both
shores. -/
@[expose] def fittedTest (r : ℕ) (T : Duel) : Prop :=
  (T.2.2ᶜ ∩ T.2.1).card<r ∧ testTen (bare T.1) (bare T.2)=true

instance (r : ℕ) (T : Duel) : Decidable (fittedTest r T) := by
  unfold fittedTest
  infer_instance

/-- Duels satisfying the two size conditions, normalized centers and the rank test. -/
def centered (r s : ℕ) : Finset Duel :=
  Finset.univ.filter fun T => Ready r T.1 ∧ Ready s T.2 ∧ fittedTest r T

theorem centered_read {r s : ℕ} {T : Duel} :
    T∈centered r s ↔ Ready r T.1 ∧ Ready s T.2 ∧ fittedTest r T := by
  simp only [centered,Finset.mem_filter,Finset.mem_univ,true_and]

theorem cast_nonzero {r : ℕ} (lo : 0<r) (hi : r≤5) : (r:Key)≠0 := by
  intro e
  have v := congrArg (fun x : Key => x.val) e
  change (r : ZMod 11).val = (0 : ZMod 11).val at v
  have small : r < 11 := lt_of_le_of_lt hi (by decide)
  rw [ZMod.val_natCast_of_lt small,ZMod.val_zero] at v
  exact (Nat.ne_of_gt lo) v

theorem center_move (g : Code) (Y : Finset Key) :
    center (travel g Y)=g.2.val*center Y+(Y.card:Key)*g.1 := by
  unfold center Harbor.total travel
  rw [Finset.sum_image (move_injective g).injOn]
  simp only [moveKey,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_const,
    nsmul_eq_mul]

theorem center_shift (a : Key) (Y : Finset Key) :
    center (travel (slide a) Y)=center Y+(Y.card:Key)*a := by
  rw [center_move]
  simp [slide]

end Coast
end Tide
end Regular
end Grading
end Cyc22.Rect
