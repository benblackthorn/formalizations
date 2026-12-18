module

public import ConductorDescent.Interval.Upper.CrossBudget
public import ConductorDescent.Interval.Upper.WideGap
public import ConductorDescent.Interval.TimePowers
import Mathlib.Tactic.Linarith

/-!
# A single block limits the whole pair to four cycles per lag
-/

public section

namespace ConductorDescent.Interval.Upper

open Boundary Further.Range Assembly

universe u

variable {k p r q h j : ℕ} {G : Type u} [Fintype G] {A B : G → ℂ}
  {X Y : Multiset ℂ}

/-- For some prime `q` at least the row length minus one, all but at most
one entry have the same `q`th power. -/
@[expose]
def Dominant (A : G → ℂ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ Fintype.card G ≤ q + 1 ∧
    ∃ a : ℂ, Fintype.card G ≤ powerCount q a (rowBag A) + 1

variable [Group G]

theorem large_limits (b : Bounds k p G) (pair : (A, B) ∈ legendrePairs k G)
    (lt : Fintype.card G + 1 < 4 * p) (hi : 3 * p ≤ Fintype.card G + 1)
    (one : Dominant A ∨ Dominant B) : AtMost k 4 A B := by
  intro t ne
  obtain ⟨L, pack, count⟩ := at_most_six b pair lt t ne
  have lo := b.lo
  have many : ∃ q : ℕ, q.Prime ∧ Fintype.card G ≤ q + 1 ∧
      L.length < powerCount q 1 (rowBag (correctedList A B t)) := by
    rcases one with ⟨q, qp, hq, a, mass⟩ | ⟨q, qp, hq, a, mass⟩
    · have := overlap_bound (A := A) b.hk.ne_zero pair.1 q a t
      exact ⟨q, qp, hq, by rw [corrected_count]; omega⟩
    have := overlap_bound (A := B) b.hk.ne_zero pair.2.1 q a t
    exact ⟨q, qp, hq, by rw [corrected_count]; omega⟩
  obtain ⟨q, qp, big, many⟩ := many
  obtain ⟨r, mem, dvd⟩ := pack.force b.hk.ne_zero many
  obtain rfl := (Nat.prime_dvd_prime_iff_eq (pack.part mem).1 qp).mp dvd
  obtain ⟨_, ⟨i, parity⟩, weight⟩ := pack.reserve b.odd b.least
  specialize weight r mem
  have len := pack.total.trans (corrected_length A B t)
  refine ⟨L, pack, ?_⟩
  by_contra! high
  have six : L.length = 6 := by omega
  rw [six] at weight
  omega

theorem regular_of_four (b : Bounds k p G) (row : IsRow k A)
    (lim : AtMost k 4 A B) : Regular k A := by
  intro q r a c U qp qd rp rd ha hc sub part count
  by_contra diff
  have lo := b.lo
  have first := b.low qp qd
  have second := b.low rp rd
  have cut := crossing_budget b row lim qp rp diff ha hc sub part le_rfl
    (by omega) (by rw [card_cycleBag]; omega)
  rw [card_cycleBag] at cut
  have low := Nat.mul_le_mul (show p - 2 ≤ U.card - 1 by omega) (show p - 1 ≤ r - 1 by omega)
  have high : 8 * p ≤ (p - 2) * (p - 1) := by
    zify [show 2 ≤ p by omega, show 1 ≤ p by omega]
    nlinarith only [sq_nonneg ((p : ℤ) - 11), lo]
  have := high.trans low
  have := b.hi
  omega

end ConductorDescent.Interval.Upper
