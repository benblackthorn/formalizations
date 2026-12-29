module

public import RFT41LogFree
public import RFT41LogLag

public section

/- Literal original signed time-zero equations and the corresponding generic-family chart. No
owner names or implicit roster inputs. -/

open scoped BigOperators
namespace CyclicLocalizationFragment.LogChart
noncomputable section

variable {I L R A : Type*} [Fintype I] [Fintype L] [DecidableEq I]
  [CommRing R] [CommRing A] [Algebra ℂ A]

variable {n : ℕ} [NeZero n] {q : ℂ}

/-- Central chart algebra with the time-zero coordinate eliminated. -/
abbrev TimeZero (n : ℕ) [NeZero n] (q : ℂ) := FreeAt (central n q) (0 : G n)

theorem signed_time (n : ℕ) (q : ℂ) :
    timeRow (central n q) (origin n) (0 : G n) := fun _ => rfl

end
end CyclicLocalizationFragment.LogChart
