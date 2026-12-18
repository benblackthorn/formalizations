module

public import ConductorDescent.SmallNorm.FivePartitions
import ConductorDescent.SmallNorm.ProjectedCompanions
import ConductorDescent.SmallNorm.LargeBlock
import ConductorDescent.SmallNorm.SingleTail
import ConductorDescent.SmallNorm.Nonzero

/-!
# No zero sum at order sixteen

Only the pentagon and eleven-cycle fit in the first row. Both companions
remaining after the trace test retain energy two on raising the letters
to the eleventh power. This would require sixteen nonidentity lags, one too many.
-/

public section

namespace ConductorDescent.SmallNorm

open Boundary Finset

universe u

variable {k : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}

private theorem exclude_sixteen (ho : Odd k) (least : 5 = k.minFac)
    (size : Fintype.card G = 16) (pair : (A, B) ∈ legendrePairs k G)
    (first : Two k 5 11 (rowBag A))
    (second : ((rowBag B).map (· ^ 11)).sum * star ((rowBag B).map (· ^ 11)).sum = 2) :
    False := by
  classical
  obtain ⟨many, _⟩ := large_block ho least (by omega) pair (by decide : Nat.Prime 11)
    le_rfl first second
  have cap := card_filter_le (univ.erase 1) (fun t => lagValue 11 1 A B t ≠ 0)
  rw [card_erase_of_mem (mem_univ _), card_univ] at cap
  omega

/-- Nonvanishing at sixteen with least prime five. -/
theorem five_at_16 (ho : Odd k) (least : 5 = k.minFac) (size : Fintype.card G = 16)
    (pair : (A, B) ∈ legendrePairs k G) : rowSum A ≠ 0 := by
  intro zero
  obtain ⟨sd, layout, a, ha, S, part, form⟩ := five_partitions ho least (by omega) pair zero
  have first : Two k 5 11 (rowBag A) := by
    have := card_rowBag A
    rcases layout with (h | h | h | h | h) | odd
    · omega
    · omega
    · omega
    · exact h.2
    · omega
    unfold FiveOdd at odd
    omega
  have phased := phase_second ho.pos pair ha
  have two := (partner ho.pos phased zero).2
  apply exclude_sixteen ho least size phased first
  have len := card_rowBag (phase a B)
  have cases := part.size
  have prime : Nat.Prime 11 := by decide
  rcases form with ⟨Y, h, eq⟩ | marked
  · rw [eq, Multiset.card_add, seventh_card] at len
    have tail : Two k 5 7 Y := by
      rcases h with h | h | h | h | h | h
      · omega
      · exact h.2
      all_goals omega
    exact literal_power prime (by decide) eq (tail.cycles (by decide) (by decide))
      (tail.vanish (by decide) (by decide) (by decide) (by decide)) two
  rcases marked with ⟨eq, _⟩ | ⟨_, _, _, h⟩ | h
  · apply missing_power (X := rowBag (phase a B)) (S := Sᶜ) prime (by decide) _ _ two
    · rw [eq, punctures_sum (by decide : Nat.Prime 5)]
    rw [eq, punctures_power (by decide : Nat.Prime 5) first.1 (seventh_letters sd _)
      (by decide)]
  all_goals omega

end ConductorDescent.SmallNorm
