module

public import Cyc22BandEight54Bank
public import Cyc22BandEight64NoHoleInverseBlocks

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour

open Polynomial
open scoped BigOperators
open NoHole64

noncomputable section

local notation "F₁₁" => ZMod 11

/-- First five coordinates of an eight-entry vector. -/
@[expose] def firstFive (x : Fin 8 → F₁₁) (i : Fin 5) : F₁₁ := x (i.castAdd 3)
/-- Final three coordinates of an eight-entry vector. -/
@[expose] def lastThree (x : Fin 8 → F₁₁) (i : Fin 3) : F₁₁ := x (Fin.natAdd 5 i)

/-- Block transformation built from the two parts of an eight-entry vector. -/
@[expose] def inverseBlocks (x : Fin 8 → F₁₁) (B : Matrix (Fin 8) (Fin 8) F₁₁[X]) :
    Matrix (Fin 8) (Fin 8) F₁₁[X] :=
  fun i j => Fin.addCases
    (liftColumn (firstFive x) (fun l => B (l.castAdd 3) j))
    (liftColumn (lastThree x) (fun l => B (Fin.natAdd 5 l) j)) i

theorem inverseBlocks_long (x : Fin 8 → F₁₁) (B : Matrix (Fin 8) (Fin 8) F₁₁[X])
    (r : Fin 5) (j : Fin 8) :
    inverseBlocks x B (r.castAdd 3) j =
      liftColumn (firstFive x) (fun l => B (l.castAdd 3) j) r := by
  rw [inverseBlocks,Fin.addCases_left]

theorem inverseBlocks_short (x : Fin 8 → F₁₁) (B : Matrix (Fin 8) (Fin 8) F₁₁[X])
    (r : Fin 3) (j : Fin 8) :
    inverseBlocks x B (Fin.natAdd 5 r) j =
      liftColumn (lastThree x) (fun l => B (Fin.natAdd 5 l) j) r := by
  rw [inverseBlocks,Fin.addCases_right]

/-- Only multiplication by a block matrix is needed for divisibility.
Invertibility is used in the row readback, never assumed across blocks. -/
theorem inverseBlocks_order (x : Fin 8 → F₁₁) (B : Matrix (Fin 8) (Fin 8) F₁₁[X])
    (ord : X^23 ∣ B.det) : X^23 ∣ (inverseBlocks x B).det := by
  let f : F₁₁ →+* F₁₁[X] := C
  have formula := five_three_det (inverseBlocks x B) B
    (f.mapMatrix ((Matrix.vandermonde (firstFive x))⁻¹))
    (f.mapMatrix ((Matrix.vandermonde (lastThree x))⁻¹))
    (fun i j => inverseBlocks_long x B i j)
    (fun i j => inverseBlocks_short x B i j)
  rw [formula]
  exact dvd_mul_of_dvd_right ord _

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.BandEight.FiveFour
