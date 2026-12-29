module

public import Order25FifthProfileStatement
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Equiv.Basic

/-! Define the four strips and state the dimension of each profile quotient. -/

public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.ProfileData

/-- A raw phase table, with physical key k preceding input s. -/
abbrev PhysicalPhaseBoard := (F × F) → F

/-- The printed four additive strips, on the full original coordinate set.
Their set is already linear; using span does not add a further relation. -/
@[expose] def physicalFourStrips (π : Directions) : Submodule F PhysicalPhaseBoard :=
  Submodule.span F {X | ∃ f g j h : F → F, ∀ k s,
    X (k,s) = f s + g k + k*j s + π k s*h k}

/-- Only the phase dimension column, before any stabilizer or transpose
quotient. The chart word lives in the original key order. -/
@[expose] def printedPhaseClaim : Prop :=
  let direction : Fin 6 → Equiv.Perm F :=
    ![Equiv.refl F, Equiv.swap 3 4, Equiv.swap 2 3,
      (Equiv.swap 2 3).trans (Equiv.swap 2 4),
      (Equiv.swap 2 4).trans (Equiv.swap 2 3), Equiv.swap 2 4]
  let word : Fin 10 → Fin 5 → Fin 6 :=
    ![![0,0,0,0,0], ![0,0,0,0,1], ![0,0,0,1,1], ![0,0,0,1,2],
      ![0,0,1,1,2], ![0,0,1,2,1], ![0,0,1,2,3], ![0,0,1,2,4],
      ![0,1,2,3,4], ![0,1,2,5,4]]
  let π : Fin 10 → Directions := fun i k =>
    direction (word i ⟨k.val,ZMod.val_lt k⟩)
  let dimension : Fin 10 → ℕ := ![9,8,7,7,7,7,7,7,7,7]
  ∀ i : Fin 10, Module.finrank F (PhysicalPhaseBoard ⧸ physicalFourStrips (π i)) =
    dimension i

end LegendrePairs.Order25.FifthCensus.ProfileData
end
