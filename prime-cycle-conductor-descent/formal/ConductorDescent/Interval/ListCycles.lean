module

public import ConductorDescent.Interval.Splitting
public import ConductorDescent.Statements.Cycles
import ConductorDescent.Interval.PrimeInventory
import ConductorDescent.Interval.Test
import ConductorDescent.Boundary.Splitting

/-!
# Prime cycles in completed rows and corrected lists

A completed row falls within the four-cycle bound throughout the
interval. A corrected list falls under the three-prime bound throughout
the interval from seven on, and through the stated shorter ranges for
three and five. With at most two primes there is no length restriction.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u

variable {k p q n : ℕ} {X : Multiset ℂ}

/-- Splitting with no length restriction if only two prime divisors
are available. The two primes may coincide. -/
theorem cycles_of_two_primes (hk : 0 < k)
    (only : ∀ r : ℕ, r.Prime → r ∣ k → r = p ∨ r = q)
    (letters : AllLetters k X) (zero : X.sum = 0) : Cycles k X := by
  refine cycles_below_threshold hk letters ?_ zero
  intro a b c ap bp cp ad bd cd ab bc
  have := only a ap ad
  have := only b bp bd
  have := only c cp cd
  omega

/-- Numerical consequences of the three-prime length bound. -/
theorem below_threshold (ko : Odd k) (least : p = k.minFac)
    (size : (p = 3 ∧ n < 14) ∨ (p = 5 ∧ n < 34) ∨ (7 ≤ p ∧ n ≤ 8 * p)) :
    BelowThreshold k n := by
  intro a b c ap _ cp ad bd cd ab bc
  have pa : p ≤ a := least ▸ Nat.minFac_le_of_dvd ap.two_le ad
  obtain ⟨i, ai⟩ := ko.of_dvd_nat ad
  obtain ⟨j, bj⟩ := ko.of_dvd_nat bd
  obtain ⟨l, cl⟩ := ko.of_dvd_nat cd
  rcases size with ⟨rfl, len⟩ | ⟨rfl, len⟩ | ⟨p7, len⟩
  · have low : 3 * 4 ≤ a * (b - 1) := Nat.mul_le_mul pa (by omega)
    omega
  · by_cases b7 : b = 7
    · have ne : c ≠ 9 := by rintro rfl; exact (by decide : ¬ Nat.Prime 9) cp
      have low : 5 * 6 ≤ a * (b - 1) := Nat.mul_le_mul pa (by omega)
      omega
    · have low : 5 * 7 ≤ a * (b - 1) := Nat.mul_le_mul pa (by omega)
      omega
  · have low : p * 8 ≤ a * (b - 1) := Nat.mul_le_mul pa (by omega)
    rw [mul_comm p] at low
    omega

variable {G : Type u} [Fintype G] {A B : G → ℂ}

/-- Every normalized row in the interval completes to prime cycles. -/
theorem completed_cycles (ko : Odd k) (least : p = k.minFac) (n : Fintype.card G + 1 ≤ 4 * p)
    (row : IsRow k A) (sum : rowSum A = -1) : Cycles k (rowBag (completedRow A)) := by
  obtain ⟨letters, van⟩ := completed_zero row sum
  exact short_zero_cycles ko least _ (letters_rowBag _ letters)
    (by rwa [card_rowBag, Fintype.card_option]) van

variable [Group G]

/-- The corrected lag uses twice as many sites as a completed row. -/
theorem corrected_length (A B : G → ℂ) (t : G) :
    (rowBag (correctedList A B t)).card = 2 * (Fintype.card G + 1) := by
  rw [card_rowBag, Fintype.card_sum, Fintype.card_option, two_mul]

/-- Every nonidentity lag splits under the three-prime length test. -/
theorem corrected_cycles_of_bound (hk : 0 < k)
    (bound : BelowThreshold k (2 * (Fintype.card G + 1)))
    (pair : (A, B) ∈ legendrePairs k G) {t : G} (ne : t ≠ 1) :
    Cycles k (rowBag (correctedList A B t)) := by
  have row := corrected_row (P := (A, B)) pair.1 pair.2.1 t
  exact cycles_below_threshold hk (letters_rowBag _ row) (by rwa [corrected_length])
    (corrected_zero pair ne)

/-- In particular, from seven on, the corrected list at each nonidentity
lag splits into prime cycles throughout the interval, including the endpoint. -/
theorem corrected_cycles (ko : Odd k) (least : p = k.minFac)
    (hi : (p = 3 ∧ Fintype.card G ≤ 5) ∨ (p = 5 ∧ Fintype.card G ≤ 15) ∨
      (7 ≤ p ∧ Fintype.card G ≤ 4 * p - 1))
    (pair : (A, B) ∈ legendrePairs k G) {t : G} (ne : t ≠ 1) :
    Cycles k (rowBag (correctedList A B t)) :=
  corrected_cycles_of_bound ko.pos (below_threshold ko least (by omega)) pair ne

end ConductorDescent.Interval
