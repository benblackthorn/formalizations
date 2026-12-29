module

public import BHP3DisplayStatement
import BHP3DisplaySquare
import BHC5CurveRowsPhysical

noncomputable section

namespace BHP3Printed
open Butson.OrderedFive.Display (Slot board)
open Butson.SheetMeasure

private theorem square_read : square = BHP3CRT.DisplaySquare.square board := by
  rw [BHP3CRT.DisplaySquare.same]
  apply Matrix.ext
  intro i j
  exact (BHP3CRT.DisplaySquare.ordered board i j).symm

private theorem actual_five {I : Type} [Fintype I] [DecidableEq I]
    (H : Matrix I I ℂ) (physical : BHP3Rect.Level.BH5 H)
    (least : IsLeast (BHP3Rect.Level.attainable H) 5) :
    IsLeast (levels H) 5 := by
  rw [← CurveRows.attainable_eq H] at least
  constructor
  · refine ⟨by decide, fun _ => 1, fun _ => 1, by simp, by simp, ?_⟩
    have same : (Matrix.of fun i j => (1 : ℂ) * H i j * 1) = H := by
      apply Matrix.ext
      intro i j
      change (1 : ℂ) * H i j * 1 = H i j
      rw [one_mul, mul_one]
    change BH (Matrix.of fun i j => (1 : ℂ) * H i j * 1) 5
    rw [same]
    exact physical
  · intro k h
    obtain ⟨pos, r, c, hr, hc, transformed⟩ := h
    exact least.2 ⟨pos, r, c, hr, hc, transformed.2.2⟩

/-- Both exact physical levels, with the raw Butson certificates retained. -/
public theorem physical :
    CurveRows.defects board (false,0) = (0,0) ∧
    CurveRows.defects square ((false,0),(false,0)) = (419,259) ∧
    IsLeast (levels board) 5 ∧ IsLeast (levels square) 5 ∧
    Fintype.card (Slot × Slot) = 100 ∧ Fintype.card Slot = 10 ∧
    BH board 5 ∧ BH square 5 := by
  rw [square_read]
  obtain ⟨seedPair, squarePair, seedLevel, squareLevel, order, seedOrder, seedBH, squareBH⟩ :=
    BHP3CRT.DisplaySquare.displayed
  exact ⟨seedPair, squarePair, actual_five _ seedBH seedLevel,
    actual_five _ squareBH squareLevel, order, seedOrder, seedBH, squareBH⟩

public theorem solution : statement := by
  obtain ⟨seedPair, squarePair, seedLevel, squareLevel, order, _⟩ := physical
  exact ⟨seedPair, squarePair, seedLevel, squareLevel, order⟩

end BHP3Printed
