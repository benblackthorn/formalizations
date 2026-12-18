module

public import ConductorDescent.Interval.Small.Nine.Digits
public import ConductorDescent.Interval.Small.Nine.Scores

/-!
# The three prime sums vanish
-/

public section

namespace ConductorDescent.Interval.Small.NineSites

open Boundary SmallNorm Finset Strict Time
open scoped Classical

universe u

variable {k p q r m : ℕ} {G : Type u} [Group G] [Fintype G] {A B : G → ℂ}
    {X Y : Multiset ℂ} {L : List ℕ} {t : G}

/-- Signed trace weight after subtracting the common offset 2³⁰. -/
@[expose]
def probeWeight (i : ℕ) : ℤ := (digit i : ℤ) - 1073741824

theorem tested : IntegralTest probeWeight := by
  unfold IntegralTest
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem amount_lt (i j : ℕ) : amount i j < 2 ^ 31 := by
  unfold amount
  split
  · exact (by decide +kernel : ∀ i : Fin 105, digit i.val < 2 ^ 31)
      ⟨_, Nat.mod_lt _ (by decide)⟩
  decide

theorem amount_eq (i j : ℕ) :
    (amount i j : ℤ) = entry probeWeight i j + 1073741824 := by
  unfold amount entry
  split <;> simp [probeWeight]

end ConductorDescent.Interval.Small.NineSites
