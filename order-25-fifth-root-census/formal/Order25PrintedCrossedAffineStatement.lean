module

public import Order25CrossedAffineData
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-! State the fixed-dimension formula for the crossed affine action. -/

public section

namespace LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine

/-- The fixed subspace dimensions and the multiplicities of the twenty original labels. -/
@[expose] def printedCrossedAffineClaim : Prop :=
  (∀ c : Aff, ∃ K : Submodule (ZMod 5) Grid,
    (∀ x : Grid, x ∈ K ↔ x = J c.1.val c.2 x) ∧
      Module.finrank (ZMod 5) K = (![6, 2, 3, 1, 1] : Fin 5 → ℕ) (crossedType c)) ∧
  (∀ i : Fin 5, (Finset.univ.filter (fun c : Aff => crossedType c = i)).card =
    (![1, 4, 5, 5, 5] : Fin 5 → ℕ) i)

end LegendrePairs.QuinticTranslation.LabelGuard.Stabilizer.Normalized.CrossScale.Affine
end
