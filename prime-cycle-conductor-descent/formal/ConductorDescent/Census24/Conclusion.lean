module

public import ConductorDescent.Census24.Base
import ConductorDescent.Census24.ReducedRoot
import ConductorDescent.Census24.EmptyTwelve
import ConductorDescent.Census24.ParentsTwelve
import ConductorDescent.Census24.EmptySix
import ConductorDescent.Census24.ParentsSix
import ConductorDescent.Census24.ParentsThree

/-!
# The upper bound for the fifth-root census

Starting at full resolution, add the bounds on matching children
and restore both orientations of each row at every split. At three
columns use the multiplicities of the symmetry representatives.
-/

public section

namespace ConductorDescent.Census24

open Census Finset
open scoped Classical

theorem bound : solutions.card ≤ 405504 := by
  have h₁ : Ready 12 twelve :=
    reduce_layer parentsTwelve (by decide +kernel) emptyTwelve (by decide +kernel) (ready_done 24)
  have h₂ : Ready 6 six :=
    reduce_layer parentsSix (by decide +kernel) emptySix (by decide +kernel) h₁
  exact of_estimates (reduce_parents parentsThree (by decide +kernel) h₂)

theorem five_bound : (normalizedPairs 5 (CyclicTime 24)).encard ≤ 405504 :=
  upper bound

end ConductorDescent.Census24
