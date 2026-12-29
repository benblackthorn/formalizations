module

public import BHT11SwapLiteral
import BHT11SwapRanks
import BHT11ShiftTowerConditional

public section

attribute [local instance] Butson.ShiftChart.Swap.Graph.All.fivePrime

/- Same literal, same ordered word and first mark. No new graph or rank input. -/
open Butson.PrimeClock (Word paired)
open Butson.SheetMeasure
namespace Butson.ShiftChart.Swap

theorem joined_literal :
    IsPrimitiveRoot fifth 5 ∧
    Fintype.card Axis = 25 ∧ (∀ i j, matrix fifth i j ^ 5 = 1) ∧
    Physical.Balanced (matrix fifth) ∧
    IsLeast (BHP3Rect.Level.attainable (matrix fifth)) 5 ∧
    Module.finrank ℝ (BHP3Rect.Numbered.rows Complex.ofRealHom (matrix fifth)) = 113 ∧
    Module.finrank ℚ (BHP3Rect.Numbered.rows (Rat.castHom ℂ) (matrix fifth)) = 89 ∧
    (∀ a : Axis, BHP3Rect.Numbered.defects (matrix fifth) a = (64, 40)) ∧
    ∀ r : ℕ,
      let M := paired (p := 5) (r := r) (matrix fifth) fifth
      let a : Axis × Word 5 r := ((0, 0), 0)
      let N := Fintype.card (Axis × Word 5 r)
      let g := (BHP3Rect.Numbered.defects M a).1 - (BHP3Rect.Numbered.defects M a).2
      N = 25 * 5 ^ r ∧ BHP3Rect.Level.BH5 M ∧
      IsLeast (BHP3Rect.Level.attainable M) 5 ∧
      Module.finrank ℝ (BHP3Rect.Numbered.rows Complex.ofRealHom M) =
        93 * (5 ^ r) ^ 2 + 20 * 5 ^ r ∧
      Module.finrank ℚ (BHP3Rect.Numbered.rows (Rat.castHom ℂ) M) = 69 * (5 ^ r) ^ 2 + 20 * 5 ^ r ∧
      (BHP3Rect.Numbered.defects M a).1 = 93 * (5 ^ r) ^ 2 - 30 * 5 ^ r + 1 ∧
      (BHP3Rect.Numbered.defects M a).2 = 69 * (5 ^ r) ^ 2 - 30 * 5 ^ r + 1 ∧
      g = 24 * (5 ^ r) ^ 2 ∧ 625 * g = 24 * N ^ 2 ∧
      0 < (BHP3Rect.Numbered.defects M a).2 ∧
      (BHP3Rect.Numbered.defects M a).2 < (BHP3Rect.Numbered.defects M a).1 := by
  obtain ⟨hz, size, powers, bal, least, marks, words⟩ := literal_tower
  have he := real_full hz
  have hj := rational_full hz
  refine ⟨hz, size, powers, bal, least, he, hj, marks, ?_⟩
  intro r
  have same : matrix fifth = seed fifth perm zeroD := rfl
  rw [same] at he hj
  have rows := Tower.from_seed_rows hz perm zeroD he hj r
  rw [← same] at rows
  obtain ⟨card, bh, level, e, j, ea, ja, gap, pos, lt⟩ := rows
  obtain ⟨_, _, _, _, ratio⟩ := words r
  exact ⟨card, bh, level, e, j, ea, ja, gap, ratio, pos, lt⟩

end Butson.ShiftChart.Swap
