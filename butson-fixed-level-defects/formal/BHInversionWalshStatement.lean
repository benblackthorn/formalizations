module

public import BHInversionBorderStatement
public import BHC5CurveRows

/-! The inversion seed at five and its Walsh amplifications. -/

public section

noncomputable section

namespace BHInversionWalsh

open BHT11Amplify (hadamard product gap)
open BHT10Inversion (Axis seed)
open Butson.SheetMeasure.CurveRows (attainable)

/-- Real Walsh signs, viewed as complex entries. -/
@[expose] def walsh (r : ℕ) : Matrix (Fin r → Bool) (Fin r → Bool) ℂ :=
  Matrix.of fun i j => ∏ t, if i t && j t then (-1 : ℂ) else 1

/-- The exact level allows independent row and column phases on the whole
tensor product. The gap is the difference of the two full defects. -/
@[expose] def claim : Prop :=
  let H := seed 5
  hadamard H ∧ BHInversionBorder.normalized 5 ∧ IsLeast (attainable H) 10 ∧ gap H = 5 ∧
  ∀ r : ℕ, Fintype.card (Fin r → Bool) = 2 ^ r ∧ hadamard (walsh r) ∧
    Fintype.card (Axis 5 × (Fin r → Bool)) = 10 * 2 ^ r ∧ hadamard (product H (walsh r)) ∧
    IsLeast (attainable (product H (walsh r))) 10 ∧ gap (product H (walsh r)) ≥ 5 * 2 ^ r

end BHInversionWalsh
end
