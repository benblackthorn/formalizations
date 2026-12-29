module

public import BHP12MaximumStatement
public import BHP12FamilyOptimum
public import BHT11BaseAdapter
public import BHC5OrdinaryTrace
public import BHP3OrderedCells

import Mathlib.LinearAlgebra.Span.Defs

public section

/- Solution-side identifications for the literal statement only.
   The two spans are the ordered submodules themselves. -/
noncomputable section

namespace BHP12Maximum.Readback
open Butson.DirectionLaw.Optimizer.Monomial
open Butson.DirectionLaw.Optimizer.Monomial.FamilyRates
open Butson.ShiftChart.BaseComparison (exceptional)
open Butson.SheetMeasure.Moments (tensor)
open BHP3Rect.Numbered (rows)

theorem marked : distinguished = column exceptional := by
  funext k s
  exact (Butson.ShiftChart.BaseComparison.exceptional_at k s).symm

variable {K : Type} [Field K]

theorem full_read (σ : K →+* ℂ) (π : Tuple) (r : ℕ) :
    fullRank σ (column π) r = Module.finrank K (rows σ (tensor r (board π))) := by
  have h : rowSet σ (column π) r =
      (rows σ (tensor r (board π)) : Set (Matrix (Word r) (Word r) K)) := rfl
  rw [fullRank,h,Submodule.span_eq]

theorem full_readback (π : Tuple) : fullGap (column π) = familyGap π := by
  funext r
  rw [fullGap,full_read,full_read]; rfl

theorem maximum : comparison := by
  refine ⟨rate exceptional,?_,?_⟩
  · rw [marked,full_readback]
    exact full_absolute exceptional
  · intro π
    refine ⟨rate π,?_,(compare_rate π).2.1⟩
    rw [full_readback]
    exact full_absolute π

end BHP12Maximum.Readback
