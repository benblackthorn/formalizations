module

public import BHC5BalanceTensor
public import BHP3LevelCross
public import BHP3LiteralBH5
public import BHP3OrderedDefects
public import BHT11FifthGapStatement
public import BHT11ShiftSwap
public import BHT11ClockDetect
public import Mathlib.RingTheory.RootsOfUnity.Complex
import BHT11SwapRanks
import BHT11ShiftTowerConditional

public section

/-! A standalone explicit witness. No identification with any earlier
specimen or registered statement is part of this theorem. -/
open Butson.PrimeClock (Word paired)
open Butson.SheetMeasure
namespace Butson.ShiftChart.Swap

/-- Primitive fifth root used for the concrete transposition example. -/
noncomputable abbrev fifth : ℂ := BHT11FifthGap.root

theorem literal_tower :
    IsPrimitiveRoot fifth 5 ∧
    Fintype.card Axis = 25 ∧ (∀ i j, matrix fifth i j ^ 5 = 1) ∧
    Physical.Balanced (matrix fifth) ∧
    IsLeast (BHP3Rect.Level.attainable (matrix fifth)) 5 ∧
    (∀ a : Axis, BHP3Rect.Numbered.defects (matrix fifth) a = (64, 40)) ∧
    ∀ r : ℕ,
      let M := paired (p := 5) (r := r) (matrix fifth) fifth
      let a : Axis × Word 5 r := ((0, 0), 0)
      let N := Fintype.card (Axis × Word 5 r)
      let g := (BHP3Rect.Numbered.defects M a).1 - (BHP3Rect.Numbered.defects M a).2
      N = 25 * 5 ^ r ∧ BHP3Rect.Level.BH5 M ∧
      IsLeast (BHP3Rect.Level.attainable M) 5 ∧
      g = 24 * (5 ^ r) ^ 2 ∧ 625 * g = 24 * N ^ 2 := by
  have hz : IsPrimitiveRoot fifth 5 := Complex.isPrimitiveRoot_exp 5 (by decide)
  obtain ⟨card, roots, hb, level⟩ := physical hz
  refine ⟨hz, card, roots, hb, level, anchored hz, ?_⟩
  intro r
  obtain ⟨n, bh, leastM, _, _, _, _, gap, _, _⟩ :=
    Tower.from_seed_rows hz perm zeroD (real_full hz) (rational_full hz) r
  refine ⟨n, bh, leastM, gap, ?_⟩
  exact (congrArg (fun d : ℕ => 625 * d) gap).trans
    ((show 625 * (24 * (5 ^ r) ^ 2) = 24 * (25 * 5 ^ r) ^ 2 by ring).trans
      (congrArg (fun m : ℕ => 24 * m ^ 2) n).symm)

end Butson.ShiftChart.Swap
