module

public import BHT11BaseAdapter
public import BHT11ShiftGram

public section

attribute [local instance] Butson.ShiftChart.Swap.Graph.All.fivePrime

/- No shift of either key. The same family is read in coefficient-first
   order (x,k) here and key-first order (k,x) by ShiftChart.seed. -/
noncomputable section

namespace Butson.DirectionLaw.Modes.Quintic
open Butson.FourierLetter Butson.SheetMeasure
open Butson.ShiftChart.BaseComparison (exceptional)
open scoped ComplexConjugate

/-- Exchange the two column coordinates to compare the two conventions for the block seed. -/
@[expose] def switchColumn : Equiv.Perm (Axis 5) where
  toFun j := (j.2,j.1)
  invFun j := (j.2,j.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem seed_ordered (i j : Axis 5) :
    seed (positive 5) exceptional i j =
      Butson.ShiftChart.seed (positive 5) exceptional (fun _ _ => 0)
        i (switchColumn j) := by
  change tone (positive 5) (i.2*j.2+j.1*exceptional j.2 i.1) =
    tone (positive 5) (i.2*j.2+exceptional j.2 i.1*j.1+0)
  rw [add_zero,mul_comm j.1 (exceptional j.2 i.1)]

theorem seed_balanced : Physical.Balanced (seed (positive 5) exceptional) := by
  let H := Butson.ShiftChart.seed (positive 5) exceptional (fun _ _ => 0)
  have hb : Physical.Balanced H :=
    Butson.ShiftChart.balanced (positive_primitive 5) exceptional (fun _ _ => 0)
  constructor
  · intro i j
    simp only [seed_ordered]
    exact hb.flat i (switchColumn j)
  · intro i k
    simp only [seed_ordered]
    exact (Equiv.sum_comp switchColumn (fun j => H i j * conj (H k j))).trans (hb.rows i k)
  · intro i k
    simp only [seed_ordered]
    trans if switchColumn i = switchColumn k then (Fintype.card (Axis 5) : ℂ) else 0
    · exact hb.cols (switchColumn i) (switchColumn k)
    · by_cases h : i=k
      · subst k
        simp
      · simp [h,switchColumn.injective.ne h]

end Butson.DirectionLaw.Modes.Quintic
