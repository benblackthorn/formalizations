module

public import BHT10InversionStatement
public import BHT4DisplayBoard

public section

open scoped Butson.DisplayNumerals

noncomputable section
namespace BHT10Inversion.Examples
open Butson.OrderedFive.Display (board)

/-- The signed four chirps in outer-bit then inner-key order, with the
    common phase removed. No rank or equivalence test defines this input. -/
@[expose] def reference : Matrix (Axis 5) (Axis 5) ℂ :=
  Matrix.of fun i j =>
    let x := (j.2 - i.2)^2
    if i.1 then
      if j.1 then -tone (4*x) else -tone (2*x)
    else
      if j.1 then -tone (3*x) else tone (1*x)

/-- Dephased real and rational dimensions at the first site of the first block. -/
@[expose] def atOrigin (H : Matrix (Axis 5) (Axis 5) ℂ) : ℕ × ℕ :=
  (marked Complex.ofRealHom H (false,0), marked (Rat.castHom ℂ) H (false,0))

/-- The order-ten inversion defect pair differs from the signed chirp and fifth-root pairs. -/
@[expose] def separated : Prop :=
  atOrigin (seed 5) ≠ atOrigin reference ∧ atOrigin (seed 5) ≠ atOrigin board

end BHT10Inversion.Examples
end
