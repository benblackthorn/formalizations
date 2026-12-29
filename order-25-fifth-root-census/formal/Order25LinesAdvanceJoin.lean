module

public import Order25LinesShiftJoin
public import Order25WalkLines
import Order25LinesKeyMove
import Order25WalkKeys
import Order25WalkCost
import Order25LoopCost

/-! Insert the row five-cycle contributions into the fixed-count formula. -/

public section

namespace LegendrePairs.Order25.Lines.Orbit

attribute [local instance] LegendrePairs.Order25.Lines.primeFiveFact

open scoped Classical

open LegendrePairs.Order25.FourByFour (grid fixed)
open Order25.RowIncidence.Geometry.Walk (step stopped dilation_cost)
open Order25.RowIncidence.Geometry.Loop (simultaneous)

theorem advance_step : advance = step := Equiv.ext fun _ => rfl

theorem advance_translation (e : F) :
    fixed act (advance,⟨1,one_ne_zero⟩,e) =
      if e=0 then grid 5 .five .id else grid 5 .five .translation := by
  by_cases he : e = 0
  · subst e
    rw [ite_eq_left rfl,advance_step]
    exact stopped.trans (by decide : (125 : ℕ) = grid 5 .five .id)
  · rw [ite_eq_right he,unit_key advance e he,advance_step]
    exact simultaneous.trans (by decide : (250 : ℕ) = grid 5 .five .translation)

theorem advance_scores : Scores advance .five := by
  apply all_keys advance .five advance_translation
  intro q h
  rw [advance_step]
  refine (dilation_cost (q,0) h).trans ?_
  have hn : (-1 : F) = 4 := by decide
  by_cases hq : q.val = 4 <;> simp [hn,hq,grid]

theorem from_mixed
    (m : RemainingTame mirror .twoTwo)
    (d : RemainingTame twice .four) :
    Fintype.card Classes = 284041 :=
  from_remaining m d advance_scores

end LegendrePairs.Order25.Lines.Orbit
