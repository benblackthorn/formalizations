module

import Cyc22FixtureFiveProbe
public import Cyc22EraseLiveThreeVariance

public section

open Cyc22.Eleven.Fixture.Transport.Cover.Moment renaming cases11 → fieldCases

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Axis

/- For a<b fixed there are at most seven third keys and 21 last pairs.
   No search over an underlying Fourier matrix or a mixed row/column set. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Mix
open scoped BigOperators Classical

/-- Narrow-row checks for ordered triples and quadruples with two fixed initial entries. -/
@[expose] def PairCheck (a b : Axis) : Prop :=
  a.val < b.val →
   (∀ c : Axis, b.val < c.val → NarrowRow {a,b,c}) ∧
   (∀ c d : Axis, b.val < c.val → c.val < d.val → NarrowRow {a,b,c,d})

/-- All narrow-row pair checks with the first residue fixed. -/
@[expose] def GroupCheck (a : Axis) := ∀ b : Axis, PairCheck a b

open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Mix (rowDecide)
attribute [local instance] rowDecide

theorem batch_two : GroupCheck 2 := by
  intro b
  rcases fieldCases b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    unfold PairCheck <;> decide

theorem batch_three : GroupCheck 3 := by
  intro b
  rcases fieldCases b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    unfold PairCheck <;> decide

theorem batch_four : GroupCheck 4 := by
  intro b
  rcases fieldCases b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    unfold PairCheck <;> decide

theorem batch_five : GroupCheck 5 := by
  intro b
  rcases fieldCases b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    unfold PairCheck <;> decide

theorem batch_six : GroupCheck 6 := by
  intro b
  rcases fieldCases b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    unfold PairCheck <;> decide

theorem batch_seven : GroupCheck 7 := by
  intro b
  rcases fieldCases b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    unfold PairCheck <;> decide

theorem batch_eight : GroupCheck 8 := by
  intro b
  rcases fieldCases b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    unfold PairCheck <;> decide

theorem batch_nine : GroupCheck 9 := by
  intro b
  rcases fieldCases b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    unfold PairCheck <;> decide

theorem batch_ten : GroupCheck 10 := by
  intro b
  rcases fieldCases b with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    unfold PairCheck <;> decide

theorem groups (a : Axis) (h : 1 < a.val) : GroupCheck a := by
  rcases fieldCases a with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ((show ¬ 1 < (0:Axis).val by decide) h).elim
  · exact ((show ¬ 1 < (1:Axis).val by decide) h).elim
  · exact batch_two
  · exact batch_three
  · exact batch_four
  · exact batch_five
  · exact batch_six
  · exact batch_seven
  · exact batch_eight
  · exact batch_nine
  · exact batch_ten

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.LiveThree.Mix
end
