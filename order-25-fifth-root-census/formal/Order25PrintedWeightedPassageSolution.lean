module

public import Order25PrintedWeightedPassageStatement
public import Order25PrimaryCycleTable
import Order25PrimaryCycleTranspose
import Order25UnitaryRows
import Order25PrintedWeightedFullSolution
import Order25PrintedRealMaxSolution
import Order25PrintedPrimaryCycleDimensionSolution
import Order25GapPairOriginalDomain
import Order25GapPairOrdinaryFlip

/-! Relate the original ordered operator to the weighted permutation. -/

public section
noncomputable section



namespace LegendrePairs.Order25.FifthCensus.GapData

open scoped Classical ComplexConjugate Matrix
open _root_.Order25.ScalarCycleSums (Cycle)
open ProfileData (Directions plain sameProfile)
open GapPair.Projected (physical_complete flip_defect)
open GapPair.Projected.FourierRigidity (printedProfile)
open GapPair.Projected.General (letter)
open PrimaryProduct
  (counted zero_maximum_iff table_orbit_counts nonconstant_cap ordered_rows_columns)

/-- One mathematical statement joining the clock, orbit and marked
equations. Its count is on actual physical cycles of a common permutation. -/
theorem printed_weighted_passage_native :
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
    ∀ D : PhaseTable, defect ℝ (letter π D) ≤ defect ℝ (letter π 0) ∧
      defect ℝ (letter π D) + 49 =
        (Finset.univ.filter fun c : Cycle p =>
          primaryCycleCharge p π D c.out = 0).card) ∧
  (∀ i : Fin 10, ∃ p : Equiv.Perm Grid,
    (∀ z, p z = primaryFrequencyStep (printedProfile i) z) ∧
    Fintype.card (Cycle p) =
      (![145,113,89,85,81,81,81,77,81,81] : Fin 10 → ℕ) i) ∧
  (∀ π : Directions, ¬ sameProfile plain π → ∀ D : PhaseTable, ∀ A : EMatrix,
    (ordinaryEquiv (letter π D) A ∨ ordinaryEquiv (transposed (letter π D)) A) →
      defect ℝ A ≤ 64 ∧ signed A < 80) ∧
  (∀ A : EMatrix, isButson A →
    (∀ (K : Type) [Field K] [Algebra K ℂ], ∀ V : Motion K,
      (∀ i r, residual A V i r = 0) ↔
        (∀ i r, residual (transposed A) (fun x y => V y x) i r = 0)) ∧
    defect ℝ A = defect ℝ (transposed A) ∧ defect ℚ A = defect ℚ (transposed A)) ∧
  (∀ (ι : Type) [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ),
    Uᴴ * U = 1 → U * Uᴴ = 1 → ∀ V : ι → ι → ℂ,
      (∀ i r, (∑ j, U i j * conj (U r j) * (V i j - V r j)) = 0) ↔
        (∀ i r, (∑ j, U j i * conj (U j r) * (V j i - V j r)) = 0)) := by
  refine ⟨printedWeightedFull,printedPrimaryCycleAndDimension,ProfileData.printedRealMaxima,
    ?_,table_orbit_counts,?_,?_,?_⟩
  · intro π
    obtain ⟨p,hp,hcount⟩ := counted π
    obtain ⟨_,_,hmax⟩ := zero_maximum_iff π
    refine ⟨p,hp,?_,fun D => ⟨(hmax D).1,hcount D⟩⟩
    intro s d k x
    have hs : π k s + -d = π k s - d := (sub_eq_add_neg _ _).symm
    constructor
    · rw [hp]
      simp only [primaryFrequencyStep,hs,neg_sub]
    · intro D
      simp only [primaryFrequencyGain,primaryFrequencyStep,hs]
  · intro π hπ D A h
    obtain ⟨r,_,q,_⟩ := nonconstant_cap π hπ D A h
    exact ⟨r,by omega⟩
  · intro A h
    have g := physical_complete (A := A) h
    refine ⟨?_,flip_defect g ℝ,flip_defect g ℚ⟩
    intro K _field _algebra V
    exact ordered_rows_columns A h V
  · intro ι _finite _dec U h₁ h₂ V
    exact PrimaryProduct.unitary_rows_columns U h₁ h₂ V

/-- The original ordered boards and literal quotient, with no theorem
assumptions or list of cycle representatives supplied by the caller. -/
theorem printedWeightedPassage : printedWeightedPassageClaim :=
  printed_weighted_passage_native

end LegendrePairs.Order25.FifthCensus.GapData
end
