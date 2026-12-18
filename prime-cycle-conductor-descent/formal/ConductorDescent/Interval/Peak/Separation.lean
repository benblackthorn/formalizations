module

public import ConductorDescent.Statements.HeightData

/-!
# Separating the two speed triples
-/

public section

namespace ConductorDescent.Interval.Peak.Balanced.FortyThree

/-- Neither a permutation nor a common sign change can turn a unit speed into three. -/
theorem unequal_speeds : ¬ MatchesTriple ![3,3,0] ![1,1,0] := by
  rintro ⟨σ, eq | eq⟩
  · have bad (i : Fin 3) : (![1,1,0] : Fin 3 → ℤ) i ≠ 3 := by decide +revert
    exact bad (σ 0) (congrFun eq 0).symm
  have bad (i : Fin 3) : -(![1,1,0] : Fin 3 → ℤ) i ≠ 3 := by decide +revert
  exact bad (σ 0) (congrFun eq 0).symm

end ConductorDescent.Interval.Peak.Balanced.FortyThree
