module

public import ConductorDescent.Statements.NineteenAgreements
import ConductorDescent.Support.Nineteen.VanishingTypes
import ConductorDescent.Support.Nineteen.RemainingCompanion
import ConductorDescent.Support.Nineteen.AgreementCeiling
import ConductorDescent.SmallNorm.SingleTail
import ConductorDescent.Interval.ShortRows

/-!
# No vanishing row at nineteen sites
-/

public section

namespace ConductorDescent.Statements

open Order19

/-- No row of a pair with least prime divisor five can vanish at length nineteen. -/
theorem vanishing_exclusion_at_nineteen :
  ∀ k : ℕ, Odd k → 5 = k.minFac → ∀ A B : Row, (A, B) ∈ legendrePairs k Time →
    rowSum A ≠ 0 ∧ rowSum B ≠ 0 := by
  intro k ho least A B pair
  have nonzero (W V : Row) (h : (W,V) ∈ legendrePairs k Time) : rowSum W ≠ 0 := by
    intro zero
    obtain ⟨van,a,ha,S,hs,form⟩ := vanishing_companions_at_nineteen k ho least W V h zero
    have ph := SmallNorm.phase_second ho.pos h ha
    obtain ⟨no,forced⟩ := remaining_companion_at_nineteen k ho least W _ ph van S hs
    rcases form with h₁ | h₂ | h₃
    · exact eleven_companion_at_nineteen k ho least W _ ph van S hs h₁
    · obtain ⟨u,hu,eq⟩ := forced h₂
      obtain ⟨_,high,low⟩ := agreement_ceiling_at_nineteen k ho least W _ ph van S hs u hu eq
      exact (by decide : ¬ 162 ≤ 18 * 8) (low.trans high)
    exact no h₃
  exact ⟨nonzero A B pair,nonzero B A (Interval.swap_pair pair)⟩

theorem vanishing_exclusion_at_nineteen_statement : VanishingExclusionAtNineteen :=
  vanishing_exclusion_at_nineteen

end ConductorDescent.Statements
