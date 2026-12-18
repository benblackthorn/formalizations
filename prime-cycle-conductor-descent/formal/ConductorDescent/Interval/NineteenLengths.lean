module

public import ConductorDescent.Interval.StrictCrossings
public import ConductorDescent.SmallNorm.FiveLengths

/-!
# The budget for the four shortest cycle lengths

For every other prime we charge at least seventeen. The resulting
inequality, with equality at the exact weights when there are no
other primes, suffices for the long-block tests at nineteen sites.
-/

public section

namespace ConductorDescent.Interval.Nineteen

open Boundary Finset SmallNorm Strict Time
open scoped Classical

universe u

variable {k p q r s m : ℕ} {G : Type u} [Fintype G] [Group G] {A B : G → ℂ}
  {X Y : Multiset ℂ} {L : List ℕ} {t : G} {z w : ℂ}

/-- Counts for the short primes with the remaining weight left unassigned. -/
@[expose]
def Budget (L : List ℕ) : Prop :=
  L.count 5 + L.count 7 + L.count 11 + L.count 13 ≤ L.length ∧
    17 * L.length ≤ L.sum + 12 * L.count 5 + 10 * L.count 7 +
      6 * L.count 11 + 4 * L.count 13 ∧
    (L.count 5 + L.count 7 + L.count 11 + L.count 13 = L.length →
      L.sum = 5 * L.count 5 + 7 * L.count 7 + 11 * L.count 11 + 13 * L.count 13)

theorem budget (least : 5 = k.minFac) (h : Packing k X L) : Budget L := by
  unfold Budget
  induction h with
  | nil => simp
  | @cons q a Y R qp qd ha tail ih =>
    have low := least.trans_le (Nat.minFac_le_of_dvd qp.two_le qd)
    simp only [List.sum_cons, List.length_cons, List.count_cons, beq_iff_eq]
    rcases lt_or_ge q 17 with small | big
    · rcases prime_to_sixteen qp low (by omega) with rfl | rfl | rfl | rfl <;>
        norm_num <;> omega
    simp only [show q ≠ 5 by omega, show q ≠ 7 by omega, show q ≠ 11 by omega,
      show q ≠ 13 by omega, ite_false]
    omega

theorem parity (ko : Odd k) (h : Packing k X L) : L.length % 2 = L.sum % 2 := by
  induction h with
  | nil => rfl
  | cons _ qd _ _ ih =>
    obtain ⟨i, hi⟩ := ko.of_dvd_nat qd
    rw [List.sum_cons, List.length_cons]
    omega

theorem accounted (full : L.count 5 + L.count 7 + L.count 11 + L.count 13 = L.length)
    (mem : q ∈ L) : q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 := by
  have bound (R : List ℕ) :
      R.count 5 + R.count 7 + R.count 11 + R.count 13 ≤ R.length := by
    induction R with
    | nil => simp
    | cons r R ih =>
      simp only [List.length_cons, List.count_cons, beq_iff_eq]
      split_ifs <;> omega
  induction L with
  | nil => simp at mem
  | cons r L ih =>
    simp only [List.length_cons, List.count_cons, beq_iff_eq] at full
    have := bound L
    rcases List.mem_cons.mp mem with rfl | tail
    · split_ifs at full <;> omega
    exact ih (by split_ifs at full <;> omega) tail

theorem all_five (full : L.count 5 = L.length) (mem : q ∈ L) : q = 5 := by
  induction L with
  | nil => simp at mem
  | cons r L ih =>
    have := List.count_le_length (a := 5) (l := L)
    simp only [List.length_cons, List.count_cons, beq_iff_eq] at full
    split at full
    · rcases List.mem_cons.mp mem with rfl | tail
      · assumption
      exact ih (by omega) tail
    omega

end ConductorDescent.Interval.Nineteen
