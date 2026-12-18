module

public import ConductorDescent.Interval.Upper.UniformRows
import ConductorDescent.Interval.Upper.EvenBags
import ConductorDescent.Interval.ShortRows
import Mathlib.Tactic.IntervalCases

/-!
# Signs at an even completed length

At the endpoint a positive row would have two cycles of
length 2p − 1. This number is composite for p = 11, 13, 17.
For larger primes the same direction count works throughout.
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range Assembly

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

private theorem more_than_seventeen (pp : p.Prime) (lo : 11 ≤ p)
    (qp : q.Prime) (eq : 4 * p = 2 * q + 2) : 17 < p := by
  have val : q = 2 * p - 1 := by omega
  subst q
  by_contra! bad
  interval_cases p <;> revert pp qp <;> decide

variable [Group G]

theorem even_mixed (b : Bounds k p G) (pair : (A, B) ∈ legendrePairs k G)
    (neg : rowSum A = -1) (pos : rowSum B = 1) (even : Even (Fintype.card G + 1)) :
    False := by
  obtain ⟨r, rp, rd, minus, len⟩ := even_negative b pair neg even
  obtain ⟨q, qp, qd, plus, len'⟩ := even_positive b (swap_pair pair) pos even
  have ban {h : ℕ} := reject_opposites (h := h) (j := 2) (lists_of b pair) b.size
    rp rd minus qp qd plus
  have lo := b.lo
  rcases len with len | ⟨rfl, last⟩
  · exact ban len (by omega) (by unfold pairs; omega)
  have := more_than_seventeen rp lo qp (by omega)
  exact ban last (by omega) (by unfold pairs; omega)

theorem even_signs (b : Bounds k p G) (even : Even (Fintype.card G + 1)) : Signed k G := by
  intro A B pair sa sb
  rcases sa with a | a <;> rcases sb with c | c
  · obtain ⟨r, rp, rd, minus, _⟩ := even_negative b pair a even
    obtain ⟨q, qp, qd, other, _⟩ := even_negative b (swap_pair pair) c even
    exact agree b rp rd minus qp qd other
  · exact (even_mixed b pair a c even).elim
  · exact (even_mixed b (swap_pair pair) c a even).elim
  obtain ⟨r, rp, rd, plus, len⟩ := even_positive b pair a even
  obtain ⟨q, qp, qd, other, _⟩ := even_positive b (swap_pair pair) c even
  have eq := agree_positive b rp rd plus qp qd other
  subst q
  exact (b.positive_short pair rp rd plus other len).elim

end ConductorDescent.Interval.Upper
