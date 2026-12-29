module

public import Order25LinesCyclicCore
public import Order25LinesDispatch
public import Order25ActorKeys
import Order25LinesKeyMove
import Order25ActorShift

/-! Combine the fibre-shift counts with the three remaining families of fixed counts. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open scoped Classical

open LegendrePairs.Order25.FourByFour (Row grid fixed)
open Order25.RowIncidence.Geometry (Aff)
open Order25.RowIncidence.Geometry.CountAct (idleCost)

theorem idle_grid (a : Aff) :
    idleCost a = grid 5 .id (slotTag a) := by
  have neg : (-1 : F) = 4 := by decide
  by_cases he : a.1.val = 1
  · by_cases h : a.2 = 0 <;> simp [idleCost,slotTag,he,h,grid]
  · by_cases h : a.1.val = 4 <;> simp [idleCost,slotTag,he,neg,h,grid, show (4 : F) ≠ 1 by decide]

theorem identity_scores : Scores (Equiv.refl _) .id := by
  intro a
  exact (_root_.Order25.RowIncidence.Geometry.CountAct.identity a).trans (idle_grid a)

/-- Match the canonical representative as an actual permutation.
    No identity of actor scores is used to identify the permutations. -/
theorem mirror_shift (e : F) :
    fixed act (mirror,⟨1,one_ne_zero⟩,e) =
      if e=0 then grid 5 .twoTwo .id else grid 5 .twoTwo .translation := by
  have hr : mirror = _root_.Order25.RowIncidence.Geometry.Reversal.negRow :=
    Equiv.ext fun _ => rfl
  rw [hr]
  refine (_root_.Order25.RowIncidence.Geometry.CountAct.negative_translation e).trans ?_
  by_cases he : e = 0 <;> simp [he,grid]

theorem twice_shift (e : F) :
    fixed act (twice,⟨1,one_ne_zero⟩,e) =
      if e=0 then grid 5 .four .id else grid 5 .four .translation := by
  let m := _root_.Order25.RowIncidence.Geometry.Quarter.twice
  have hr : twice = _root_.Order25.RowIncidence.Geometry.Quarter.perm m :=
    Equiv.ext fun _ => rfl
  rw [hr]
  refine (_root_.Order25.RowIncidence.Geometry.CountAct.quarter_translation m e).trans ?_
  by_cases he : e = 0 <;> simp [he,grid]

/-- Fixed counts for nonidentity scales use the entries for slope −1 or order four. -/
@[expose]
def RemainingTame (r : Perm5) (i : Row) : Prop :=
  ∀ q : Nonzero5, q.val ≠ 1 →
    fixed act (r,q,0) = grid 5 i (if q.val = -1 then .neg else .fourth)

/-- After the shift calculation the sum uses two centered nontranslation families and the row
five-cycle at the original keys. -/
theorem from_remaining
    (m : RemainingTame mirror .twoTwo)
    (d : RemainingTame twice .four)
    (u : Scores advance .five) :
    Fintype.card Classes = 284041 :=
  from_scores identity_scores (all_keys mirror _ mirror_shift m)
    (all_keys twice _ twice_shift d) u

end LegendrePairs.Order25.Lines.Orbit
