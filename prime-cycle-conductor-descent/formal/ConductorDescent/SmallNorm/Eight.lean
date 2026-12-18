module

public import ConductorDescent.SmallNorm.Six
import ConductorDescent.SmallNorm.EightPunctures
import ConductorDescent.SmallNorm.ShortCompletion
import ConductorDescent.SmallNorm.SingleTail
import ConductorDescent.SmallNorm.Nonzero

/-!
# No vanishing row at order eight

The same index-two comparison works for all groups of order eight.
The label bound is independent of the exponent of each prime in
the alphabet, so both the subgroup test and its finite comparison
apply to the original pair after just a phase change.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary

universe u

variable {k : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

private theorem coordinates (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 8)
    (pair : (A, B) ∈ legendrePairs k G) (zero : rowSum A = 0) :
    ∃ C, (A, C) ∈ legendrePairs k G ∧ ∃ ξ : ℂ, IsPrimitiveRoot ξ 105 ∧
      ∃ Y, Eight.Second Y ∧ Eight.Fits ξ Y (rowBag C) := by
  rcases companion ho pair zero with ⟨sd, a, ha, S, part, eq⟩ | ⟨dv, a, ha, span⟩
  · have phased := phase_second ho.pos pair ha
    exact ⟨_, phased, Eight.seventh_fits ho least sd part (letters_rowBag _ phased.2.1)
      (by rw [card_rowBag, size]) eq⟩
  have phased := phase_second ho.pos pair ha
  obtain ⟨b, hb, u, w, hu, hw, eq⟩ := fifteen_completion span (partner ho.pos phased zero).2
  have more := phase_second ho.pos phased (letter_of_dvd dv hb)
  refine ⟨_, more, Eight.marked_fits ho least dv hu hw (letters_rowBag _ more.2.1)
    (by rw [card_rowBag, size]) ?_⟩
  change rowSum (phase b (phase a B)) + _ = 0
  rwa [rowSum_phase]

theorem exclude_eight (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G = 8)
    (pair : (A, B) ∈ legendrePairs k G) (zero : rowSum A = 0)
    (first : Two k 3 5 (rowBag A)) : False := by
  obtain ⟨C, more, ξ, h, Y, second, right⟩ := coordinates ho least size pair zero
  obtain ⟨t, left⟩ := Eight.first_fits h ho.pos first
  exact Eight.compare ho size more h left right second

theorem nonzero_through_eight (ho : Odd k) (least : 3 = k.minFac) (size : Fintype.card G ≤ 8)
    (pair : (A, B) ∈ legendrePairs k G) : rowSum A ≠ 0 := by
  intro zero
  by_cases early : Fintype.card G ≤ 7
  · exact nonzero_through_seven ho least early pair zero
  rcases third_row ho least (by omega) pair zero with ⟨_, _⟩ | ⟨n, h⟩ | ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩
  · omega
  · exact exclude_eight ho least n pair zero h
  all_goals omega

end ConductorDescent.SmallNorm
