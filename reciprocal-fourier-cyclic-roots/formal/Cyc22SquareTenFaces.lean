module

public import Cyc22SquareTenPulse
import Cyc22EraseFourFit

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming F → Z

open scoped BigOperators

namespace Cyc22.Rect

open Shared93 Shared93.Dual Shared93.Orbit Shared93.Jet GapThree GapTwo

open GapTwo.LocalRoute

open scoped Classical

namespace Grading

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace Regular

open Cyc22.LengthInterface

namespace Singleton

open Lag.Five

namespace Decade
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne
open Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.Four.ThirtyOne.Sound

/-- false: two-element minority. true: three-element minority.
The first component specifies *absent* majority keys, not present ones. -/
@[expose] def panel (t : Bool) : Frame.LayerPair :=
  if t then ({1,8,9,10},{2,3,6}) else ({2,6,10},{0,1})

/-- Minor size two or three according to the decade branch. -/
@[expose] def minor (t : Bool) : ℕ := if t then 3 else 2
/-- First distinguished position zero or two according to the decade branch. -/
def front (t : Bool) : Z := if t then 2 else 0
/-- Second distinguished position one or three according to the decade branch. -/
def backPin (t : Bool) : Z := if t then 3 else 1
/-- Indicator of the front position in the selected decade branch. -/
def unitRow (t : Bool) (i : Z) : ℤ := if i = front t then 1 else 0
/-- Indicator of the back position and, in the larger branch, position six. -/
def pairRow (t : Bool) (i : Z) : ℤ :=
  if i = backPin t ∨ (t = true ∧ i = 6) then 1 else 0
/-- Branch scalar equal to zero for the true branch and minus one otherwise. -/
def value (t : Bool) : ℤ := if t then 0 else -1

/-- Exactly four short integer character tests. -/
theorem front_good (t : Bool) : goodPulse (panel t) (unitRow t) 1 (front t) := by
  cases t <;> refine ⟨by decide, ?_, ?_⟩ <;> intro j <;> fin_cases j <;> decide +kernel

theorem back_good (t : Bool) : goodPulse (panel t) (pairRow t) (value t) (backPin t) := by
  cases t <;> refine ⟨by decide, ?_, ?_⟩ <;> intro j <;> fin_cases j <;> decide +kernel

theorem row_sizes (t r : Bool) (w : Frame.MapKey) :
    (Frame.put r (Frame.move w (panel t))).card = 10 ∧
    low (Frame.put r (Frame.move w (panel t))) = minor t ∧
    shared (Frame.put r (Frame.move w (panel t))) = minor t := by
  obtain ⟨_,b,d⟩ := layer_read (Frame.put r (Frame.move w (panel t)))
  obtain ⟨s,n,m⟩ := Frame.put_sizes r (Frame.move w (panel t))
  obtain ⟨x,y,z⟩ := Frame.move_cards w (panel t)
  rw [s,b,n,d,m,x,y,z]
  cases t <;> decide

theorem col_sizes (k : Bool) (v : Frame.MapKey) :
    (Frame.put k (Frame.move v splitZero)).card = 10 ∧
    low (Frame.put k (Frame.move v splitZero)) = 5 ∧
    shared (Frame.put k (Frame.move v splitZero)) = 0 := by
  obtain ⟨_,b,d⟩ := layer_read (Frame.put k (Frame.move v splitZero))
  obtain ⟨s,n,m⟩ := Frame.put_sizes k (Frame.move v splitZero)
  obtain ⟨x,y,z⟩ := Frame.move_cards v splitZero
  rw [s,b,n,d,m,x,y,z]
  decide

theorem base_delete {q : ℂ} (hq : IsPrimitiveRoot q 22) (t r k : Bool)
    (w : Frame.MapKey) :
    every q (Frame.put k splitZero) (Frame.put r (Frame.move w (panel t))) := by
  apply can_delete
  have a := pulse_null hq r k w (front_good t)
  have b := pulse_null hq r k w (back_good t)
  refine split_label a b (pin r w (front t)) (pin_live q r k w (front_good t)) ?_
  have e : pairRow t (front t) = 0 := by cases t <;> decide
  rw [pin_read,e,Int.cast_zero,mul_zero,mul_zero]

end Decade

end Singleton

end Regular

end Grading

end Cyc22.Rect
