module

public import BHChartProjectionStatement

public section

noncomputable section

namespace BHChartProjection

open BHPrintedPair.P8 (base atFirst)

/-- All 25 interior cells of the dephased order-six matrix. -/
@[expose] def interior (p : Fin 6 × Fin 6) : Bool := decide (p.1 ≠ 0 ∧ p.2 ≠ 0)

/-- Top and bottom halves of the real and imaginary equations for the 15 row pairs. -/
abbrev Equation := Bool × {p : Fin 6 × Fin 6 // p.1 < p.2} × Bool

/-- A and B stacked on a single rational array. -/
@[expose] def stacked : Matrix Equation {p : Fin 6 × Fin 6 // interior p} ℚ :=
  Matrix.of fun r c => block r.1 r.2.1.val.1 r.2.1.val.2 r.2.2 c.val

/-- Doubling the two coefficient blocks on any specified set of cells.
    The opening calculation keeps every interior cell. -/
@[expose] def doubledOn (keep : Fin 6 × Fin 6 → Bool) :
    Matrix Equation (Bool × {p : Fin 6 × Fin 6 // keep p}) ℚ :=
  Matrix.of fun r c =>
    let i := r.2.1.val.1
    let k := r.2.1.val.2
    let imag := r.2.2
    let a := block false i k imag c.2.val
    let b := block true i k imag c.2.val
    if r.1 then (if c.1 then a else b) else (if c.1 then 2*b else a)

/-- Both rational ranks and the third-row velocities in the opening example. -/
@[expose] def opening : Prop :=
  (doubledOn interior).rank = 42 ∧ stacked.rank = 24 ∧
  ∃ X, X ∈ atFirst Complex.ofRealHom base 0 ∧
    X 2 = ![0, 0, -1, 0, Real.sqrt 2, -1]

end BHChartProjection
end
