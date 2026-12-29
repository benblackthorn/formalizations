module

public import BHP12KeyRows
public import BHT11ShiftSeed
public import BHT11BaseAdapter

public section

attribute [local instance] Butson.ShiftChart.Swap.Graph.All.fivePrime

/- One concrete supplier for the exact D-free key-first law.  This is
   not a claim about the definition behind an external proposition. -/
noncomputable section

namespace BHP12Maximum.KeyFirst
open Butson.ShiftChart (seed)
open Butson.ShiftChart.BaseComparison (exceptional)

/-- Quintic block seed with block label first in each column and zero additive offsets. -/
@[expose] def indexed (π : Tuple) : Board := seed root π (fun _ _ => 0)

theorem indexed_agrees (π : Tuple) : Agrees (indexed π) (column π) := by
  intro s a k x
  change root ^ (a*k + π k s*x + 0).val = root ^ (a*k + π k s*x).val
  rw [add_zero]

theorem indexed_marked : Agrees (indexed exceptional) distinguished := by
  have same : column exceptional = distinguished := by
    funext k s
    exact Butson.ShiftChart.BaseComparison.exceptional_at k s
  rw [← same]
  exact indexed_agrees exceptional

end BHP12Maximum.KeyFirst
