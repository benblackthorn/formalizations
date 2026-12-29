module

public import BHT4DisplayBoard
public import BHC5CurveRows
public import BHP3LiteralSeed

import BHT4DisplayDigits
import BHP3MarkedReadback
import BHP3Numbered

public section

noncomputable section
namespace BHP3CRT.DisplaySquare
open BHP3Rect
open BHP3Rect.Gauss (Axis)
open Butson.OrderedFive
open Butson.SheetMeasure

/-- A pair of seed indices labels each row or column of the tensor square. -/
abbrev SquareAxis := Axis × Axis

/-- Tensor square in the product order on both row and column indices. -/
def square (A : Matrix Axis Axis ℂ) : Matrix SquareAxis SquareAxis ℂ :=
  Matrix.of fun x y => A x.1 y.1 * A x.2 y.2

theorem ordered (A : Matrix Axis Axis ℂ) (x y : SquareAxis) :
    Numbered.tensorSquare A x y = A x.1 y.1 * A x.2 y.2 := rfl

theorem same (A : Matrix Axis Axis ℂ) :
    square A = Numbered.tensorSquare A :=
  Matrix.ext fun x y => (ordered A x y).symm

theorem seed : Display.board = Numbered.printed Numbered.fifthRoot := by
  apply Matrix.ext
  rintro ⟨b,s⟩ ⟨c,t⟩
  change Numbered.fifthRoot ^ (Display.digit (b,s) (c,t)).val =
    Numbered.fifthRoot ^ (E b c s t).val
  have eq : Display.form (b,s) (c,t) = E b c s t := by
    cases b <;> cases c <;> revert s t <;> decide
  rw [Display.all_cells, eq]

/-- The original ten labelled sites and their ordered Cartesian square. -/
theorem displayed :
    CurveRows.defects Display.board (false,0) = (0,0) ∧
    CurveRows.defects (square Display.board) ((false,0),(false,0)) = (419,259) ∧
    IsLeast (Level.attainable Display.board) 5 ∧
    IsLeast (Level.attainable (square Display.board)) 5 ∧
    Fintype.card SquareAxis = 100 ∧ Fintype.card Axis = 10 ∧
    Level.BH5 Display.board ∧ Level.BH5 (square Display.board) := by
  rw [same, seed]
  exact ⟨MarkedReadback.same_marks.1, MarkedReadback.same_marks.2, Numbered.isolated_square.2.2⟩

end BHP3CRT.DisplaySquare
