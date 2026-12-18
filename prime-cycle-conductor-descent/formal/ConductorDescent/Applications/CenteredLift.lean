module

public import ConductorDescent.Applications.RowDilation
public import ConductorDescent.Applications.PhaseLabels
public import ConductorDescent.Statements.CyclicPairs
import ConductorDescent.Applications.PooledActual
import ConductorDescent.Applications.PooledExclusion
import ConductorDescent.Applications.PooledSieve
import ConductorDescent.Applications.PooledStandard

/-!
# Every exact order-125 pair at length twenty-nine has a centered lift

The support test needs neither an integer matrix rank calculation
nor a classification of height directions. A multiplier can be chosen
so that the centered label exponents respect all the required equalities
of differences, with no wrap in any comparison.
-/

public section

namespace ConductorDescent

open ConductorDescent.Dilation

/-- There are no isolated label patterns at order 125 on the 29-cycle. -/
theorem centered_lift_at_125 {A B : CyclicTime 29 → ℂ}
    (hp : (A, B) ∈ normalizedPairs 125 (CyclicTime 29)) (hc : rowConductor A = 125) :
    ∃ ζ, IsPrimitiveRoot ζ 25 ∧ RowLift 25 (digits 25 ζ (labels A)) (digits 25 ζ (labels B)) := by
  obtain ⟨ζ, u, v, x, p, hx, hl⟩ := Pooled.standard hp hc
  refine ⟨ζ, p.root, ?_⟩
  rw [Pooled.marked_digits p.root p.left, Pooled.marked_digits p.root p.right]
  by_contra hn
  obtain ⟨_, h, he⟩ := Pooled.exceptional p.repeated p.admissible hl hx hn
  exact h.excluded p he

end ConductorDescent
