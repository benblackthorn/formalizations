module

public import BHT11ShiftSeed
public import BHT11ClockDetect
public import BHP3LevelCross
public import BHP3LiteralBH5
public import BHP3OrderedDefects

import BHT11ShiftTowerBare
import BHT11ShiftTowerRank
import BHT11ShiftPair
import BHT11ShiftGram
import BHT11ClockLetters
import BHT11ShiftSectorSum
import BHT11ShiftFlow
import BHT11FifthTotals
import BHT1GaugeCut

public section

attribute [local instance] Butson.ShiftChart.Swap.Graph.All.fivePrime

/- Conditional on the two full row dimensions of this very seed.
   No swap witness is used to discharge either input. -/
namespace Butson.ShiftChart.Tower

open Butson.PrimeClock (Word paired paired_root)
open Butson.PrimeClock.FifthCount (total dephase)
open Butson.LinearDephase (tangent_finrank)
open Butson.SheetMeasure.Physical (Balanced)

theorem from_seed_rows {ξ : ℂ} (hz : IsPrimitiveRoot ξ 5)
    (π : F → Equiv.Perm F) (D : F → F → F)
    (he : Module.finrank ℝ (BHP3Rect.Numbered.rows Complex.ofRealHom (seed ξ π D)) = 113)
    (hj : Module.finrank ℚ (BHP3Rect.Numbered.rows (Rat.castHom ℂ) (seed ξ π D)) = 89)
    (r : ℕ) :
    let M := paired (p := 5) (r := r) (seed ξ π D) ξ
    let a : Axis × Word 5 r := ((0, 0), 0)
    Fintype.card (Axis × Word 5 r) = 25 * 5 ^ r ∧
    BHP3Rect.Level.BH5 M ∧ IsLeast (BHP3Rect.Level.attainable M) 5 ∧
    Module.finrank ℝ (BHP3Rect.Numbered.rows Complex.ofRealHom M) = 93 * (5 ^ r) ^ 2 + 20 * 5 ^ r ∧
    Module.finrank ℚ (BHP3Rect.Numbered.rows (Rat.castHom ℂ) M) = 69 * (5 ^ r) ^ 2 + 20 * 5 ^ r ∧
    (BHP3Rect.Numbered.defects M a).1 = 93 * (5 ^ r) ^ 2 - 30 * 5 ^ r + 1 ∧
    (BHP3Rect.Numbered.defects M a).2 = 69 * (5 ^ r) ^ 2 - 30 * 5 ^ r + 1 ∧
    (BHP3Rect.Numbered.defects M a).1 - (BHP3Rect.Numbered.defects M a).2 = 24 * (5 ^ r) ^ 2 ∧
    0 < (BHP3Rect.Numbered.defects M a).2 ∧
    (BHP3Rect.Numbered.defects M a).2 < (BHP3Rect.Numbered.defects M a).1 := by
  intro M a
  have hb : Balanced M := paired_balanced hz (balanced hz π D) r
  have bh : BHP3Rect.Level.BH5 M :=
    ⟨hb.flat, hb.rows, paired_root (r := r) hz (dvd_refl 5) (seed ξ π D) (entries hz π D)⟩
  have e0 := (real_seed hz π D).trans he
  have j0 := (rational_seed hz π D).trans hj
  obtain ⟨x, y, x', y', gap⟩ := sector_totals hz π D r e0 j0
  let E := fun τ : F => ∑ h : F, Module.finrank ℂ (sector ξ π D ({1} : Set Fˣ) h τ)
  let J := fun τ : F => ∑ h : F, Module.finrank ℂ (sector ξ π D (Set.univ : Set Fˣ) h τ)
  have ex : Module.finrank ℝ (BHP3Rect.Numbered.rows Complex.ofRealHom M) = total r E :=
    real_total hz π D r
  have jy : Module.finrank ℚ (BHP3Rect.Numbered.rows (Rat.castHom ℂ) M) = total r J :=
    rational_total hz π D r
  have dx : (BHP3Rect.Numbered.defects M a).1 = dephase r (total r E) := by
    have hx := (tangent_finrank a _
      (Butson.TensorScale.Literal.GaugeCut.gauge_in hb Complex.ofRealHom)).2
    rw [paired_order r, ex] at hx
    exact hx
  have dy : (BHP3Rect.Numbered.defects M a).2 = dephase r (total r J) := by
    have hy := (tangent_finrank a _
      (Butson.TensorScale.Literal.GaugeCut.gauge_in hb (Rat.castHom ℂ))).2
    rw [paired_order r, jy] at hy
    exact hy
  have diff : (BHP3Rect.Numbered.defects M a).1 - (BHP3Rect.Numbered.defects M a).2 =
      24 * (5 ^ r) ^ 2 := by
    rw [dx, dy]
    exact gap
  refine ⟨paired_order r, bh, paired_least hz π D r, ex.trans x, jy.trans y,
    dx.trans x', dy.trans y', diff, ?_, ?_⟩
  · rw [dy.trans y']
    exact Nat.succ_pos _
  · have hp : 0 < 24 * ((5 : ℕ) ^ r) ^ 2 :=
      Nat.mul_pos (by decide) (Nat.pow_pos (Nat.pow_pos (by decide)))
    refine lt_of_not_ge ?_
    intro h
    exact hp.ne' (diff.symm.trans (Nat.sub_eq_zero_of_le h))

end Butson.ShiftChart.Tower
