module

public import Order25PrimaryCycleBothArms
public import Order25PrintedProfileOrbitData
import Order25PrintedProfileCoverage
import Order25PrintedRealMaxSolution
import Order25PrintedProfileOrdinaryMax
import Order25PrintedPrimaryCycleDimensionSolution
import Order25LinesTone

/-! Count the primary cycles for the ten profiles and bound the defect gap for nonconstant
profiles. -/

public section
noncomputable section



namespace LegendrePairs.Order25.FifthCensus.GapData.PrimaryProduct

open scoped Classical
open _root_.Order25.ScalarCycleSums (Cycle)
open GapPair.Projected (compare_self)
open GapPair.Projected.General (letter rational_floor)
open GapPair.Projected.FourierRigidity
  (printedProfile printedWord hasPrintedProfile printed_profile_read)
open GapPair.Projected.FourierRigidity.Roster (ten_representatives)
open ProfileData (Directions sameProfile plain printedRealMaxima)

private theorem first_profile : printedProfile 0 = plain := by
  funext k
  have h : ∀ j : Fin 5, printedWord 0 j = 0 := by decide
  unfold printedProfile
  rw [h]; rfl

/-- Directed orbit counts before dephasing, in the table's exact order.
The same T₁ is used for every D in its row. -/
theorem table_orbit_counts (i : Fin 10) :
    ∃ p : Equiv.Perm Grid, (∀ z, p z = primaryFrequencyStep (printedProfile i) z) ∧
      Fintype.card (Cycle p) =
        (![145,113,89,85,81,81,81,77,81,81] : Fin 10 → ℕ) i := by
  obtain ⟨p,hp,hcount,_⟩ := charged_loss (printedProfile i)
  have ht : defect ℝ (letter (printedProfile i) 0) =
      (![96,64,40,36,32,32,32,28,32,32] : Fin 10 → ℕ) i := (printedRealMaxima i).2.1
  refine ⟨p,hp,?_⟩
  rw [← hcount,ht]
  exact (show ∀ j : Fin 10,
    (![96,64,40,36,32,32,32,28,32,32] : Fin 10 → ℕ) j + 49 =
      (![145,113,89,85,81,81,81,77,81,81] : Fin 10 → ℕ) j by decide) i

/-- Nonconstant means not equivalent to the constant profile under the
actual profile relation; it does not mean unequal raw permutations. -/
theorem nonconstant_cap (π : Directions) (hne : ¬ sameProfile plain π)
    (D : PhaseTable) (A : EMatrix)
    (h : ordinaryEquiv (letter π D) A ∨ ordinaryEquiv (transposed (letter π D)) A) :
    defect ℝ A ≤ 64 ∧ 16 ≤ defect ℚ A ∧ signed A ≤ 48 ∧
      (angular A 1).charpoly ≠ fourier := by
  obtain ⟨i,hi,_⟩ := ten_representatives π
  have ne : i ≠ 0 := by
    intro e
    rw [e,first_profile] at hi
    exact hne hi
  have hm : hasPrintedProfile i (letter π D) :=
    ⟨π,hi,fun s k => D (s,k),compare_self _⟩
  obtain ⟨T,ht⟩ := (printed_profile_read i _).mp hm
  have upper : defect ℝ (letter π D) ≤
      (![96,64,40,36,32,32,32,28,32,32] : Fin 10 → ℕ) i :=
    (printedRealMaxima i).2.2.2 ⟨letter π D,⟨T,ht⟩,rfl⟩
  have tab : ∀ j : Fin 10, j ≠ 0 →
      (![96,64,40,36,32,32,32,28,32,32] : Fin 10 → ℕ) j ≤ 64 := by decide
  obtain ⟨ha,e⟩ := transport π D A h
  have r : defect ℝ A ≤ 64 := (e ℝ).le.trans (upper.trans (tab i ne))
  have q : 16 ≤ defect ℚ A := (show 16 ≤ defect ℚ (letter π D) from
    rational_floor π D).trans (e ℚ).symm.le
  refine ⟨r,q,?_,?_⟩
  · unfold signed
    omega
  · intro hf
    have hb : isButson A := ⟨fun i j => Lines.tone_fifth (A i j),ha.1⟩
    have bad := (printedPrimaryCycleAndDimension.2 A hb hf).2
    omega

end LegendrePairs.Order25.FifthCensus.GapData.PrimaryProduct
end
