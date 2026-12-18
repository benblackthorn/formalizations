module

public import ConductorDescent.Statements.ShortSums
import ConductorDescent.Interval.ListCycles

/-!
# Splitting from the number of distinct roots

The support bound of Lam and Leung gives one more case at the least prime
three. In a list of length fourteen two occurrences of one leave at most
thirteen distinct letters.
-/

public section

namespace ConductorDescent

open ConductorDescent.Interval

private theorem fewer_distinct (X : Multiset ℂ) (repeatOne : 2 ≤ X.count 1) :
    X.toFinset.card < X.card := by
  refine lt_of_le_of_ne X.toFinset_card_le ?_
  intro eq
  have := Multiset.nodup_iff_count_le_one.mp
    (Multiset.toFinset_card_eq_card_iff_nodup.mp eq) 1
  omega

/-- The uniform ranges, including the repeated entry at the first threshold. -/
theorem splitting_ranges :
  ∀ k p : ℕ, 1 < k → Odd k → p = k.minFac → LamLeung k p →
    (∀ q v : ℕ, NextFactor k p q → NextFactor k q v →
      (p = 3 → 14 ≤ p * (q - 1) + v - q) ∧
      (p = 5 → 34 ≤ p * (q - 1) + v - q)) ∧
    ∀ X : Multiset ℂ, (∀ z ∈ X, z ∈ roots k) → X.sum = 0 →
      (X.card ≤ 4 * p ∨ (7 ≤ p ∧ X.card ≤ 8 * p) ∨
        (p = 3 ∧ X.card ≤ 14 ∧ 2 ≤ X.count 1)) → PrimePartition k X := by
  intro k p hk ko least ll
  have pp : p.Prime := least ▸ Nat.minFac_prime hk.ne'
  have pk : p ∣ k := least ▸ Nat.minFac_dvd k
  have p2 := pp.two_le
  obtain ⟨i, hi⟩ := ko.of_dvd_nat pk
  have bound (n : ℕ) (size : (p = 3 ∧ n < 14) ∨ (p = 5 ∧ n < 34) ∨
      (7 ≤ p ∧ n ≤ 8 * p)) (q v : ℕ) (hq : NextFactor k p q) (hv : NextFactor k q v) :
      n < p * (q - 1) + v - q := by
    have := below_threshold ko least size p q v pp hq.1 hv.1 pk hq.2.1 hv.2.1
      hq.2.2.1 hv.2.2.1
    have := hv.2.2.1
    omega
  constructor
  · intro q v hq hv
    exact ⟨fun e => bound 13 (.inl ⟨e, by decide⟩) q v hq hv,
           fun e => bound 33 (.inr (.inl ⟨e, by decide⟩)) q v hq hv⟩
  intro X letters zero size
  refine ll X letters zero (bound _ ?_)
  have len := X.toFinset_card_le
  rcases size with h | ⟨hp, h⟩ | ⟨hp, h, twice⟩
  · omega
  · omega
  · have := fewer_distinct X twice
    omega

end ConductorDescent
