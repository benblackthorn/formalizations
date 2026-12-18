module

public import ConductorDescent.Statements.NineteenCompanions
import ConductorDescent.Support.Nineteen.CompanionTypes
import ConductorDescent.Support.Nineteen.SignTypes
import ConductorDescent.SmallNorm.NineteenMoments

/-!
# The two sizes of the seventh part and the eleven-cycle exclusion
-/

public section

namespace ConductorDescent.Statements

open Order19 Boundary

/-- If the first row sum of a Legendre pair vanishes, the second row can
be phased to one of the three stated inventories. -/
theorem vanishing_companions_at_nineteen :
  ∀ k : ℕ, Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    rowSum A = 0 → VanishingRow k A ∧ ∃ a ∈ roots k, ∃ S, DifferenceTriple S ∧
      (B₁ k S (phase a B) ∨ B₂ k S (phase a B) ∨ B₃ k S (phase a B)) := by
  intro k ho least A B pair zero
  obtain ⟨l,a,ha,U,⟨S,hs,shape,e⟩,h⟩ :=
    SmallNorm.nineteen_rows ho least size_time pair zero
  refine ⟨vanishing_iff.mpr l,a,ha,S,⟨hs.1,hs.2,shape⟩,?_⟩
  rcases e with rfl | rfl
  · exact .inl (first_companion h hs.1)
  exact .inr (later_companion h hs.1)

theorem vanishing_companions_at_nineteen_statement : VanishingCompanionsAtNineteen :=
  vanishing_companions_at_nineteen


/-- In a Legendre pair, a row of type 5+7+7 rules out a companion of type B₁. -/
theorem eleven_companion_at_nineteen :
  ∀ k : ℕ, Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    VanishingRow k A → ∀ S, DifferenceTriple S → ¬ B₁ k S B := by
  rintro k ho least A B pair l S hs ⟨e,a,ha,b,hb,h⟩
  exact SmallNorm.exclude_eleven_at_nineteen ho least size_time pair
    (vanishing_iff.mp l) hs.1
    ⟨l.1,e,a,ha,b,hb,rfl⟩ h

theorem eleven_companion_at_nineteen_statement : ElevenCompanionAtNineteen :=
  eleven_companion_at_nineteen

end ConductorDescent.Statements
