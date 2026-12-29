module

public import Order25GapPairLiteralStatement
public import Order25FifthProfileStatement
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! State how weighted cycles determine the fixed dimension at the primary embedding. -/
public section
noncomputable section
namespace LegendrePairs.Order25.FifthCensus.GapData

open scoped BigOperators Classical

/-- The original primary-frequency state is ((s,k),(x,-d)).
The third coordinate stays x; the last is the negative of the printed d'. -/
@[expose] def primaryFrequencyStep (π : ProfileData.Directions) (z : Grid) : Grid :=
  let r := (π z.1.2).symm (π z.1.2 z.1.1 + z.2.2)
  let j := z.1.2 + z.2.1
  ((r,j),(z.2.1,π j r - π j z.1.1))

/-- The printed gain D(s,j)-D(r,j)+D(r,k)-D(s,k), without conjugating it. -/
@[expose] def primaryFrequencyGain (π : ProfileData.Directions) (D : PhaseTable)
    (z : Grid) : F :=
  let y := (primaryFrequencyStep π z).1
  D (z.1.1,y.2) - D y + D (y.1,z.1.2) - D z.1

/-- The sites on the cycle of z under the specified permutation. -/
abbrev PrimaryCycleSites (p : Equiv.Perm Grid) (z : Grid) :=
  {y : Grid // p.SameCycle z y}

/-- Every site gives its outgoing primary edge, including the closing edge. -/
@[expose] def primaryCycleCharge (p : Equiv.Perm Grid) (π : ProfileData.Directions)
    (D : PhaseTable) (z : Grid) : F :=
  ∑ y : PrimaryCycleSites p z, primaryFrequencyGain π D y.val

/-- The complex span of solutions to the primary weighted recurrence on one cycle. -/
@[expose] def primaryCycleFixed (p : Equiv.Perm Grid) (π : ProfileData.Directions)
    (D : PhaseTable) (z : Grid) : Submodule ℂ (PrimaryCycleSites p z → ℂ) :=
  Submodule.span ℂ {v | ∀ y : PrimaryCycleSites p z,
    v y = phase (primaryFrequencyGain π D y.val) *
      v ⟨p y.val,y.property.apply_right⟩}

/-- The primary fixed direction on a cycle, and the distinct full and
dephased dimensions under the exact primary Fourier polynomial. -/
@[expose] def printedPrimaryCycleAndDimensionClaim : Prop :=
  (∀ π : ProfileData.Directions, ∃ p : Equiv.Perm Grid,
    (∀ z, p z = primaryFrequencyStep π z) ∧
    ∀ D z,
      ((∃ v : ↥(primaryCycleFixed p π D z), v ≠ 0) ↔ primaryCycleCharge p π D z = 0) ∧
      (primaryCycleCharge p π D z = 0 → Module.finrank ℂ ↥(primaryCycleFixed p π D z) = 1)) ∧
  (∀ A : EMatrix, isButson A → (angular A 1).charpoly = fourier →
    Module.finrank ℂ ↥(LinearMap.ker ((angular A 1).mulVecLin - LinearMap.id)) = 145 ∧
    defect ℝ A = 96)

end LegendrePairs.Order25.FifthCensus.GapData
end
