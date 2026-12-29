module

public import BHP3LevelRead
public import BHP3RectCarrier
public import BHFifthRoot

public section

/- Literal down-the-left-then-right order. The index (false,0)
denotes the displayed first row and the displayed first column. -/
namespace BHP3Rect.Numbered
open Gauss Level Stack

theorem printed_primitive : IsPrimitiveRoot fifthRoot 5 :=
  Complex.isPrimitiveRoot_exp 5 (by decide)

/-- The displayed seed evaluated from its four blocks of fifth-root exponents. -/
@[expose] noncomputable def printed (ζ : ℂ) : Matrix Axis Axis ℂ :=
  Matrix.of fun i j => ζ ^ (E i.1 j.1 i.2 j.2).val

/-- Ordinary tensor square with the two row and two column labels paired. -/
@[expose] noncomputable def tensorSquare (H : Matrix Axis Axis ℂ) : Matrix Site Site ℂ :=
  Matrix.of fun i j => H i.1 j.1 * H i.2 j.2

theorem read_seed (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) :
    seed ζ hζ = printed ζ := rfl

theorem read_square (ζ : ℂ) (hζ : IsPrimitiveRoot ζ 5) :
    square ζ hζ = tensorSquare (printed ζ) := by
  apply Matrix.ext
  intro i j
  exact square_read ζ hζ i j

end BHP3Rect.Numbered
