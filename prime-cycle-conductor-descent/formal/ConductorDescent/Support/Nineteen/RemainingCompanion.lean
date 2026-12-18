module

public import ConductorDescent.Statements.NineteenColumns
import ConductorDescent.Support.Nineteen.ConstantMoment

/-!
# The shape of the surviving companion
-/

public section

namespace ConductorDescent.Statements

open Order19

/-- In a Legendre pair with a row of type 5+7+7, the column test excludes a
B₃ companion and forces the three pentagons of a B₂ companion to coincide. -/
theorem remaining_companion_at_nineteen :
  ∀ k : ℕ, Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    VanishingRow k A → ∀ S, DifferenceTriple S →
      ¬ B₃ k S B ∧ (B₂ k S B → ∃ a ∈ roots k, ThreePentagons S B a a a) := by
  intro k ho least A B pair van S hs
  obtain ⟨full,punctured⟩ := constant_moment_at_nineteen k ho least A B pair van S hs
  obtain ⟨force,no⟩ := coincident_pentagons_at_nineteen k ho S hs B
  refine ⟨fun h => no (punctured h).2 h,fun h => ?_⟩
  have law := (full h).2
  obtain ⟨a,ha,b,hb,c,hc,eq⟩ := h
  obtain ⟨ab,ac⟩ := force law a ha b hb c hc eq
  refine ⟨a,ha,?_⟩
  rwa [ThreePentagons,← ab,← ac] at eq

theorem remaining_companion_at_nineteen_statement : RemainingCompanionAtNineteen :=
  remaining_companion_at_nineteen

end ConductorDescent.Statements
