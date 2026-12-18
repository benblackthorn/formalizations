module

public import ConductorDescent.Interval.TimeTables
public import ConductorDescent.SmallNorm.UniqueEdge

/-!
# The rectangle modulo seven

A unique directed edge forces a rectangular total over all lags.
All admissible endpoint sizes are at most thirteen. A positive
outside contribution leaves no room for a collapsed thirteen.
The remaining residue is incompatible with every rectangle.
-/

public section

namespace ConductorDescent.Interval.Time

universe u v

open Boundary Finset
open scoped Classical

open SmallNorm

/-- Endpoints of a crossing between different blocks of one
of the two possible types of signed rows. -/
@[expose]
def Allowed (s : ℕ × ℕ) : Prop :=
  s.1 ≤ 13 ∧ s.2 ≤ 13 ∧ (s.1 * s.2 = 13 ∨ s.1 * s.2 = 169 ∨
    s.1 * s.2 = 42 ∨ s.1 * s.2 = 49)

theorem plus_edges : (edges 3 3).card ≤ 18 ∧
    ∀ e ∈ edges 3 3, Allowed (edgeSizes positiveSizes positiveSizes e) := by
  unfold Allowed
  decide

theorem both_edges : (edges 3 4).card ≤ 18 ∧
    ∀ e ∈ edges 3 4, Allowed (edgeSizes positiveSizes negativeSizes e) := by
  unfold Allowed
  decide

variable {G : Type u} [Group G] [Fintype G] {S T : Finset G}

theorem rectangle (n : Fintype.card G = 27) (dis : Disjoint S T) (ok : Allowed (S.card, T.card))
    {v : ℕ} (low : 1 ≤ v) (high : v ≤ 2)
    (count : ∀ t : G, t ≠ 1 → ∃ i j : ℕ, cuts S T t = v + 7 * i + 13 * j) : False := by
  obtain ⟨l, r, size⟩ := ok
  dsimp only at l r size
  have step (t : G) : ∃ i : ℕ, t ≠ 1 → cuts S T t = v + 7 * i := by
    by_cases ne : t = 1
    · exact ⟨0, fun h => (h ne).elim⟩
    obtain ⟨i, j, eq⟩ := count t ne
    have := (cuts_sizes S T t).1
    exact ⟨i, fun _ => by omega⟩
  choose a eq using step
  have total := cuts_off dis
  rw [sum_congr rfl (fun t ht => eq t (mem_erase.mp ht).1), sum_add_distrib,
    sum_const, ← mul_sum, card_erase_of_mem (mem_univ _), card_univ, n, smul_eq_mul] at total
  omega

end ConductorDescent.Interval.Time
