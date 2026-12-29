module

public import Order25PrintedWeightedFullStatement
public import Order25PrintedPrimaryCycleDimensionStatement
public import Order25PrintedRealMaxStatement
public import Mathlib.Data.Fintype.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! State the passage from the ordered operator to a weighted permutation. -/

public section
noncomputable section



namespace LegendrePairs.Order25.FifthCensus.GapData

open scoped Classical ComplexConjugate Matrix
open ProfileData (Directions plain sameProfile)
open GapPair.Projected.FourierRigidity (printedProfile)

/-- Weighted permutation formula: the matched operators on all velocities, their
primary cycle dimensions, zero offset and the table, both marked defects
under transposition, the general unitary identity and the Fourier-polynomial implication. -/
@[expose] def printedWeightedPassageClaim : Prop :=
  let board (π : Directions) (D : PhaseTable) := Lines.A ⟨π,fun k s => D (s,k)⟩
  printedWeightedFullClaim ∧
  printedPrimaryCycleAndDimensionClaim ∧
  ProfileData.printedRealMaxClaim ∧
  (∀ π : Directions, ∃ p : Equiv.Perm Grid,
    (∀ i, p i = primaryFrequencyStep π i) ∧
    (∀ s d k x : F,
      let r := (π k).symm (π k s - d)
      let j := k + x
      p ((s,k),(x,-d)) = ((r,j),(x,-(π j s - π j r))) ∧
      ∀ D : PhaseTable, primaryFrequencyGain π D ((s,k),(x,-d)) =
        D (s,j) - D (r,j) + D (r,k) - D (s,k)) ∧
    ∀ D : PhaseTable, defect ℝ (board π D) ≤ defect ℝ (board π 0) ∧
      defect ℝ (board π D) + 49 =
        (Finset.univ.filter fun c : Quotient (Equiv.Perm.SameCycle.setoid p) =>
          primaryCycleCharge p π D c.out = 0).card) ∧
  (∀ i : Fin 10, ∃ p : Equiv.Perm Grid,
    (∀ z, p z = primaryFrequencyStep (printedProfile i) z) ∧
    Fintype.card (Quotient (Equiv.Perm.SameCycle.setoid p)) =
      (![145,113,89,85,81,81,81,77,81,81] : Fin 10 → ℕ) i) ∧
  (∀ π : Directions, ¬ sameProfile plain π → ∀ D : PhaseTable, ∀ A : EMatrix,
    (ordinaryEquiv (board π D) A ∨ ordinaryEquiv (transposed (board π D)) A) →
      defect ℝ A ≤ 64 ∧ signed A < 80) ∧
  (∀ A : EMatrix, isButson A →
    (∀ (K : Type) [Field K] [Algebra K ℂ], ∀ V : Motion K,
      (∀ i r, residual A V i r = 0) ↔
        (∀ i r, residual (transposed A) (fun x y => V y x) i r = 0)) ∧
    defect ℝ A = defect ℝ (transposed A) ∧ defect ℚ A = defect ℚ (transposed A)) ∧
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ),
    Uᴴ * U = 1 → U * Uᴴ = 1 → ∀ V : ι → ι → ℂ,
      (∀ i r, (∑ j, U i j * conj (U r j) * (V i j - V r j)) = 0) ↔
        (∀ i r, (∑ j, U j i * conj (U j r) * (V j i - V j r)) = 0))

end LegendrePairs.Order25.FifthCensus.GapData
end
