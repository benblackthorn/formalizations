module

public import ConductorDescent.SmallNorm.Rectangles
import Mathlib.Tactic.FinCases

/-!
# At most four directions on four blocks
-/

public section

namespace ConductorDescent.Interval.Upper

open Finset SmallNorm
open scoped Classical

variable {z : ℂ}

/-- A fixed nonzero ratio whose square and cube differ from one occurs
on at most four ordered pairs of blocks. Each edge lies in two triangles. -/
theorem four_directions {m : ℕ} (a : Fin 4 → ℂ) (nz : ∀ i, a i ≠ 0)
    (good : NontrivialRatio z) : (directions m a z).card ≤ 4 := by
  have diag (i : Fin 4) : a i ^ m / a i ^ m ≠ z := by
    rw [div_self (pow_ne_zero _ (nz i))]
    exact good.ne.symm
  let e (i j : Fin 4) : ℕ := if a i ^ m / a j ^ m = z then 1 else 0
  have tri (i j l : Fin 4) :
      e i j + e i l + (e j i + e j l) + (e l i + e l j) ≤ 2 := by
    have h := triangle_directions (m := m) ![a i, a j, a l]
      (by intro t; fin_cases t <;> exact nz _) good
    rw [directions, card_filter, sum_product] at h
    simpa [Fin.sum_univ_three, diag, e, -sum_boole] using! h
  have t0 := tri 0 1 2
  have t1 := tri 0 1 3
  have t2 := tri 0 2 3
  have t3 := tri 1 2 3
  simp only [directions, card_filter, sum_product, Fin.sum_univ_four, diag, ite_false]
  change 0 + e 0 1 + e 0 2 + e 0 3 +
    (e 1 0 + 0 + e 1 2 + e 1 3) + (e 2 0 + e 2 1 + 0 + e 2 3) +
    (e 3 0 + e 3 1 + e 3 2 + 0) ≤ 4
  omega

end ConductorDescent.Interval.Upper
