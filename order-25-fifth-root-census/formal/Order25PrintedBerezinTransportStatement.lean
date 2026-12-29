module

public import Order25GapPairLiteralStatement
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! State how one embedding and all four embeddings determine the two dimensions. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapData

open scoped BigOperators Classical ComplexConjugate
open Matrix

/-- Output is the ordered pair of rows; input is the original row and column.
Choosing the first or second row projection gives the two printed blocks. -/
@[expose] def orderedBerezinBlock (H : Square) (rowAt : Grid → Site) : Matrix Grid Grid ℂ :=
  Matrix.of fun (i,l) (r,y) => if rowAt (i,l) = r then H i y * conj (H l y) else 0

/-- Full ordered velocity dimension, before any row or column is dephased. -/
@[expose] def orderedBerezinDimension (K : Type) [Field K] [Algebra K ℂ] (A : EMatrix) : ℕ :=
  Module.finrank K ↥(Submodule.span K {V : Matrix Site Site K |
    ∀ i l : Site, residual A (fun x y => V x y) i l = 0})

/-- The same original BH table feeds both ordered maps at each primitive
clock. The rational dimension uses simultaneous, not single-clock, fixity. -/
@[expose] def printedBerezinTransportClaim : Prop :=
  ∀ A : EMatrix, isButson A →
    (∀ w : Fˣ,
      let H := entries (fun i j => (w : F) * A i j)
      let X := orderedBerezinBlock H Prod.fst
      let Y := orderedBerezinBlock H Prod.snd
      Xᴴ * X = (25 : ℂ) • (1 : Matrix Grid Grid ℂ) ∧
      Yᴴ * Y = (25 : ℂ) • (1 : Matrix Grid Grid ℂ) ∧
      (25 : ℂ)⁻¹ • (Xᴴ * Y) = angular A w ∧
      angular A w = X⁻¹ * Y ∧
      (angular A w)ᴴ * angular A w = 1 ∧
      ∀ v : Grid → ℂ, (angular A w *ᵥ v = v ↔
        ∀ i l, residual (fun x y => (w : F) * A x y) (fun x y => v (x,y)) i l = 0)) ∧
    orderedBerezinDimension ℝ A =
      Module.finrank ℂ ↥(LinearMap.ker ((angular A 1).mulVecLin - LinearMap.id)) ∧
    orderedBerezinDimension ℚ A =
      Module.finrank ℂ ↥(⨅ w : Fˣ, LinearMap.ker ((angular A w).mulVecLin - LinearMap.id))

end LegendrePairs.Order25.FifthCensus.GapData
end
