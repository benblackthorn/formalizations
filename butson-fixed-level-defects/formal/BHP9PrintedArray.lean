module

public import BHDisplayNumerals
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt

public section

open scoped Butson.DisplayNumerals

/- Literal order and positive twelfth root of the numbered array. -/
noncomputable section
namespace BHP9.Printed

/-- A row or column index of the displayed six-by-six twelfth-root matrix. -/
abbrev Site := Fin 6

/-- One row of six exponents addressed by its column index. -/
@[expose] def line {T : Type} (a b c d e f : T) (j : Site) : T :=
  if j.val = 0 then a else if j.val = 1 then b else if j.val = 2 then c
  else if j.val = 3 then d else if j.val = 4 then e else f

/-- Twelfth-root exponents of the displayed dephased matrix. -/
@[expose] def digit (i : Site) : Site → ℕ :=
  line
    (line 0 0 0 0 0 0)
    (line 0 0 3 6 6 9)
    (line 0 3 9 4 10 6)
    (line 0 6 7 1 4 10)
    (line 0 6 1 10 7 4)
    (line 0 9 6 7 1 3)
    i

/-- Primitive twelfth root with argument `π/6`. -/
@[expose] def root : ℂ := (((Real.sqrt 3 : ℝ) : ℂ) + Complex.I) / 2

/-- Displayed order-six matrix formed by exponentiating the dephased table. -/
@[expose] def H : Matrix Site Site ℂ := Matrix.of fun i j => root ^ digit i j

end BHP9.Printed
end
