module

import ConductorDescent.SmallNorm.FibreDescent
public import ConductorDescent.SmallNorm.SeptConclusion
import ConductorDescent.SmallNorm.SeptAllC
import ConductorDescent.SmallNorm.SeptAllD
import ConductorDescent.SmallNorm.SeptNormalize

/-!
# Signed descent at order ten

The short rows would persist after all primes larger than seven
were removed. Without seven the first comparison suffices.
With seven the three further comparisons recover the same
obstruction. The two remaining rows are punctured eleven-cycles.
-/

public section

namespace ConductorDescent.SmallNorm.Time.Ten

open Boundary Fibre

universe u

variable {G : Type u} [Group G] [Fintype G] {k : ℕ} {A B : G → ℂ}

theorem no_short_pair (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 10)
    (pair : (A, B) ∈ legendrePairs k G) (left : ShortRow k (rowBag A))
    (right : ShortRow k (rowBag B)) : False := by
  obtain ⟨m, _, odd, min, small, C, D, next, a, b⟩ :=
    short_small_primes ho least size pair left right
  have three : 3 ∣ m := min.symm ▸ Nat.minFac_dvd m
  have seven := short_needs_seven odd min size next a b
  apply Fibre.Seven.short_impossible odd three seven size small next a b
  · intro d
    cases d
    · exact passesC
    exact passesD
  intro d
  cases d
  · exact Fibre.Seven.successC
  exact Fibre.Seven.successD

theorem signed_ten_rows (ho : Odd k) (least : 3 = k.minFac)
    (size : Fintype.card G = 10) (pair : (A, B) ∈ legendrePairs k G)
    (left : rowSum A = -1 ∨ rowSum A = 1) (right : rowSum B = -1 ∨ rowSum B = 1) :
    ElevenRow k (rowBag A) ∧ ElevenRow k (rowBag B) := by
  rcases signed_ten_reduction ho least size pair left right with h | ⟨a, b⟩
  · exact h
  exact (no_short_pair ho least size pair a b).elim

theorem signed_ten (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 10)
    (pair : (A, B) ∈ legendrePairs k G) (left : rowSum A = -1 ∨ rowSum A = 1)
    (right : rowSum B = -1 ∨ rowSum B = 1) : 11 ∣ k ∧ (A, B) ∈ normalizedPairs 11 G := by
  obtain ⟨a, b⟩ := signed_ten_rows ho least size pair left right
  exact eleven_normalized pair a b

end ConductorDescent.SmallNorm.Time.Ten
