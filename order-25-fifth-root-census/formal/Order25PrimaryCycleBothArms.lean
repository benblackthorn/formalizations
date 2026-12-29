module

public import Order25PrimaryCycleTotal
public import Order25GapPairBerezinInterpretation
import Order25GapPairOrdinaryFlip
import Order25LinesTone

/-! Transport the count of complex fixed modes at the primary embedding to both matrix
orientations. -/

public section
noncomputable section



namespace LegendrePairs.Order25.FifthCensus.GapData.PrimaryProduct

open scoped BigOperators Classical
open _root_.Order25.ScalarCycleSums (Cycle)
open GapPair.Projected (Complete compare_defect flip_defect gram_compare gram_flip)
open GapPair.Projected.General (letter sound)
open GapPair.BerezinNorm (fixedAt physical_fixed_space_interpretation)
open LegendrePairs.Order25.Lines (tone_fifth)

/-- Before dephasing, the real dimension equals the complex fixed dimension at one embedding.
The rational computation uses simultaneous fixity at all four embeddings. -/
theorem physical_at_one (A : EMatrix) (h : Complete A) :
    Module.finrank ℂ ↥(fixedAt A 1) = defect ℝ A + 49 := by
  have hb : isButson A := ⟨fun i j => tone_fifth (A i j),h.1⟩
  have cost : GapPair.fullDim Complex.ofRealHom (entries A) = defect ℝ A + 49 :=
    GapPair.Projected.Strips.cost_at_origin ℝ A h.1
  exact (physical_fixed_space_interpretation A hb).2.1.symm.trans cost

/-- No spectral invariance is presumed: use exchange of actual row and
column equations, then ordinary change of coordinates over the same field. -/
theorem transport (π : ProfileData.Directions) (D : PhaseTable) (A : EMatrix)
    (h : ordinaryEquiv (letter π D) A ∨ ordinaryEquiv (transposed (letter π D)) A) :
    Complete A ∧
    ∀ (K : Type) [Field K] [Algebra K ℂ], defect K A = defect K (letter π D) := by
  have g := sound π D
  rcases h with h|h
  · refine ⟨gram_compare h g,?_⟩
    intro K _field _algebra
    exact (compare_defect h g K).symm
  · refine ⟨gram_compare h (gram_flip g),?_⟩
    intro K _field _algebra
    exact ((flip_defect g K).trans (compare_defect h (gram_flip g) K)).symm

/-- For both orientations count the same original T₁ orbits. No equality
of the characteristic polynomial under transposition is used. -/
theorem both_arms_counted (π : ProfileData.Directions) :
    ∃ p : Equiv.Perm Grid, (∀ i, p i = primaryFrequencyStep π i) ∧
      ∀ D : PhaseTable, ∀ A : EMatrix,
        (ordinaryEquiv (letter π D) A ∨ ordinaryEquiv (transposed (letter π D)) A) →
        Module.finrank ℂ ↥(fixedAt A 1) =
          (Finset.univ.filter fun c : Cycle p => primaryCycleCharge p π D c.out = 0).card ∧
        defect ℝ A = defect ℝ (letter π D) ∧ defect ℚ A = defect ℚ (letter π D) := by
  obtain ⟨p,hp,hc⟩ := counted π
  refine ⟨p,hp,?_⟩
  intro D A h
  obtain ⟨g,e⟩ := transport π D A h
  refine ⟨?_,e ℝ,e ℚ⟩
  rw [physical_at_one A g,e ℝ,hc D]

end LegendrePairs.Order25.FifthCensus.GapData.PrimaryProduct
end
