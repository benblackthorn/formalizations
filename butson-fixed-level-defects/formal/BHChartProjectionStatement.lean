module

public import BHP8ArrayGeometry
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.Rank

public section

noncomputable section

namespace BHChartProjection

open BHPrintedPair.P8 (base atFirst table)

/-- Four entries of the opening matrix, in chart order and indexed from zero. -/
@[expose] def selected : Fin 4 → Fin 6 × Fin 6 := ![(2,3), (1,2), (1,1), (1,4)]

/-- The original dephased tangent, with the first row and column fixed. -/
@[expose] def tangent : Submodule ℝ (Matrix (Fin 6) (Fin 6) ℝ) :=
  Submodule.span ℝ (atFirst Complex.ofRealHom base 0)

/-- The interior cells remaining after deletion of the four chart coordinates. -/
@[expose] def kept (p : Fin 6 × Fin 6) : Bool :=
  decide (p.1 ≠ 0 ∧ p.2 ≠ 0 ∧ ∀ j, p ≠ selected j)

/-- Coefficients of twice the real part of an eighth root in the basis 1, √2.
    The flag selects the coefficient of √2 when true. -/
@[expose] def component (b : Bool) (t : ZMod 8) : ℤ :=
  if b then ![0,1,0,-1,0,-1,0,1] t else ![2,0,0,0,-2,0,0,0] t

/-- Twice a split row equation. The imaginary equation shifts the exponent by six. -/
@[expose] def weight (b : Bool) (i k j : Fin 6) (imag : Bool) : ℤ :=
  component b (table i j - table k j + if imag then 6 else 0)

/-- The two rational blocks A and B restricted to the surviving interior cells. -/
@[expose] def block (b : Bool) (i k : Fin 6) (imag : Bool) (p : Fin 6 × Fin 6) : ℚ :=
  ((if p.1 = i then 1 else 0) - (if p.1 = k then 1 else 0)) *
    (weight b i k p.2 imag : ℚ)

/-- The restricted doubled system [A, 2B; B, A] over the rationals. -/
@[expose] def doubled :
    Matrix (Bool × {p : Fin 6 × Fin 6 // p.1 < p.2} × Bool)
      (Bool × {p : Fin 6 × Fin 6 // kept p}) ℚ :=
  Matrix.of fun r c =>
    let i := r.2.1.val.1
    let k := r.2.1.val.2
    let imag := r.2.2
    let a := block false i k imag c.2.val
    let b := block true i k imag c.2.val
    if r.1 then (if c.1 then a else b) else (if c.1 then 2*b else a)

/-- The four entries give linear coordinates on the real dephased tangent.
    Deleting these entries from both halves of the doubled system leaves full column rank. -/
@[expose] def claim : Prop :=
  (∀ X, X ∈ tangent ↔ X ∈ atFirst Complex.ofRealHom base 0) ∧
  (∃ e : ↥tangent ≃ₗ[ℝ] (Fin 4 → ℝ),
    ∀ X j, e X j = X.val (selected j).1 (selected j).2) ∧
  Fintype.card (Bool × {p : Fin 6 × Fin 6 // kept p}) = 42 ∧ doubled.rank = 42

end BHChartProjection
end
