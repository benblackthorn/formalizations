module

public import BHSecantCountsStatement
public import BHC5CurveRows
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-! The exceptional permutation acts at row block zero. The matrix is in the
printed order, with rows `(s,a)` and columns `(t,j)`. The two marked dimensions
fix the first row and column of the phase velocities. -/

public section

namespace Butson.Secant

open SheetMeasure.CurveRows (rows defects)
open scoped ComplexConjugate

/-- The single exceptional block over the prime field at the positive root. -/
@[expose] noncomputable def matrix {p : ℕ} [Fact p.Prime] (π : Equiv.Perm (ZMod p)) :
    Matrix (ZMod p × ZMod p) (ZMod p × ZMod p) ℂ :=
  Matrix.of fun i j =>
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (p : ℂ)) ^
      (i.1 * j.1 + i.2 * (if i.1 = 0 then π j.2 else j.2)).val

/-- Both Gram identities, the level bound and both full and dephased defect formulas. -/
@[expose] def PhysicalRanks : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (π : Equiv.Perm (ZMod p)),
    ((∀ i j, matrix π i j * conj (matrix π i j) = 1) ∧
      (∀ i k, (∑ j, matrix π i j * conj (matrix π k j)) =
        if i = k then (Fintype.card (ZMod p × ZMod p) : ℂ) else 0) ∧
      (∀ i k, (∑ j, matrix π j i * conj (matrix π j k)) =
        if i = k then (Fintype.card (ZMod p × ZMod p) : ℂ) else 0)) ∧
    (∀ i j, matrix π i j ^ p = 1) ∧
    Module.finrank ℝ (rows Complex.ofRealHom (matrix π)) = realCount π ∧
    Module.finrank ℚ (rows (Rat.castHom ℂ) (matrix π)) = rationalCount π ∧
    defects (matrix π) (0, 0) =
      (realCount π - (2 * p ^ 2 - 1), rationalCount π - (2 * p ^ 2 - 1))

end Butson.Secant
