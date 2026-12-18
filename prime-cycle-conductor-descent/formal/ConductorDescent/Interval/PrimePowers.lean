module

public import ConductorDescent.Interval.ListCycles
import ConductorDescent.Interval.Realization
import ConductorDescent.Interval.CountPairs
import ConductorDescent.Interval.PrimeInventory
import ConductorDescent.Interval.SignedRows
import ConductorDescent.Interval.Test
import ConductorDescent.Boundary.Splitting

/-!
# Odd prime-power alphabets at all group orders greater than one

Here the length of every vanishing list is a multiple of the same
prime. A nonidentity lag therefore determines the residue of the group
order, which excludes a zero or positive row sum. No solvability or
upper bound on the group order is used.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u

variable {k p h : ℕ} {I G : Type u} [Fintype I] [Fintype G] {A B : G → ℂ}

private theorem only_prime (pp : p.Prime) (power : ∃ e : ℕ, k = p ^ e)
    (q : ℕ) (qp : q.Prime) (dv : q ∣ k) : q = p := by
  obtain ⟨e, rfl⟩ := power
  exact (Nat.prime_dvd_prime_iff_eq qp pp).mp (qp.dvd_of_dvd_pow dv)

/-- The vanishing-list divisibility test for a prime power. -/
theorem prime_power_length (hk : 0 < k) (pp : p.Prime) (power : ∃ e : ℕ, k = p ^ e)
    {X : Multiset ℂ} (letters : AllLetters k X) (zero : X.sum = 0) : p ∣ X.card := by
  have only := only_prime pp power
  have cyc := cycles_of_two_primes hk (q := p) (fun q qp dv => .inl (only q qp dv)) letters zero
  obtain ⟨h, size, _⟩ := uniform_decomposition only cyc
  rw [size]
  exact Nat.dvd_mul_left p h

/-- An arbitrary vanishing list of length hp over the prime power gives h
cycles on the original occurrences. -/
theorem prime_power_cycles (hk : 0 < k) (pp : p.Prime) (power : ∃ e : ℕ, k = p ^ e)
    {W : I → ℂ} (letters : IsRow k W) (zero : rowSum W = 0)
    (size : Fintype.card I = h * p) : SplitsIntoCycles h p W := by
  have only := only_prime pp power
  apply realize_uniform hk.ne' pp only _ size
  exact cycles_of_two_primes hk (q := p) (fun q qp dv => .inl (only q qp dv))
    (letters_rowBag W letters) zero

private theorem exclude_zero (hk : 0 < k) (pp : p.Prime) (power : ∃ e : ℕ, k = p ^ e)
    (d : p ∣ Fintype.card G + 1) (row : IsRow k A) : rowSum A ≠ 0 := by
  intro zero
  have dv := prime_power_length hk pp power (letters_rowBag A row) zero
  rw [card_rowBag] at dv
  exact pp.not_dvd_one ((Nat.dvd_add_iff_right dv).mpr d)

private theorem exclude_positive (ko : Odd k) (least : p = k.minFac) (pp : p.Prime)
    (power : ∃ e : ℕ, k = p ^ e) (d : p ∣ Fintype.card G + 1)
    (row : IsRow k A) : rowSum A ≠ 1 := by
  intro positive
  have small (q) (next : NextPrime k p q) : Fintype.card G < (p - 1) * (q - 1) :=
    (next.lt.ne (only_prime pp power q next.prime next.dvd).symm).elim
  obtain ⟨Y, eq, letters, zero⟩ := positive_remainder ko.pos least pp small row positive
  have dv := prime_power_length ko.pos pp power letters zero
  have p3 := odd_ge_three pp (ko.of_dvd_nat (least ▸ Nat.minFac_dvd k : p ∣ k))
  have size := congrArg Multiset.card eq
  rw [card_rowBag, Multiset.card_add, Multiset.card_singleton] at size
  rw [show Fintype.card G + 1 = Y.card + 2 by omega] at d
  exact (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 2) p3) ((Nat.dvd_add_iff_right dv).mpr d)

variable [Group G]

/-- On a nontrivial group a pair over an odd prime power forces the prime
to divide the completed length, even before normalization. -/
theorem prime_power_divides (ko : Odd k) (least : p = k.minFac) (pp : p.Prime)
    (power : ∃ e : ℕ, k = p ^ e) (n : 1 < Fintype.card G)
    (pair : (A, B) ∈ legendrePairs k G) : p ∣ Fintype.card G + 1 := by
  have : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp n
  obtain ⟨t, ne⟩ := exists_ne (1 : G)
  have row := corrected_row (P := (A, B)) pair.1 pair.2.1 t
  have dv := prime_power_length ko.pos pp power (letters_rowBag _ row) (corrected_zero pair ne)
  rw [corrected_length] at dv
  have p3 := odd_ge_three pp (ko.of_dvd_nat (least ▸ Nat.minFac_dvd k : p ∣ k))
  exact (pp.dvd_mul.mp dv).resolve_left (Nat.not_dvd_of_pos_of_lt (by decide) p3)

/-- Unique normalization and both partitions over a prime-power alphabet
hold without an upper bound on the group order. -/
theorem prime_power_normalization (hk : 1 < k) (ko : Odd k) (least : p = k.minFac)
    (power : ∃ e : ℕ, k = p ^ e) (n : 1 < Fintype.card G)
    (pair : (A, B) ∈ legendrePairs k G) :
    let H := Fintype.card G + 1
    let h := H / p
    H = h * p ∧
      ∃ a b : ℂ, IsUniqueNormalizingPhase k A a ∧ IsUniqueNormalizingPhase k B b ∧
        (phase a A, phase b B) ∈ normalizedPairs k G ∧
        SplitsIntoCycles h p (completedRow (phase a A)) ∧
        SplitsIntoCycles h p (completedRow (phase b B)) ∧
        ∀ t : G, t ≠ 1 →
          SplitsIntoCycles (2 * h) p (correctedList (phase a A) (phase b B) t) := by
  intro H h
  have pp : p.Prime := least ▸ Nat.minFac_prime hk.ne'
  have d := prime_power_divides ko least pp power n pair
  have eq : H = h * p := (Nat.div_mul_cancel d).symm
  obtain ⟨a, ha, b, hb, norm, sa, sb⟩ := signed_pair ko pair
    (exclude_zero ko.pos pp power d (A := A) pair.1)
    (exclude_zero ko.pos pp power d (A := B) pair.2.1)
  have asum := sa.resolve_right (exclude_positive ko least pp power d norm.1)
  have bsum := sb.resolve_right (exclude_positive ko least pp power d norm.2.1)
  refine ⟨eq, a, b, unique_phase ha asum, unique_phase hb bsum, ⟨norm, asum, bsum⟩, ?_, ?_, ?_⟩
  · obtain ⟨letters, van⟩ := completed_zero norm.1 asum
    exact prime_power_cycles ko.pos pp power letters van (Fintype.card_option.trans eq)
  · obtain ⟨letters, van⟩ := completed_zero norm.2.1 bsum
    exact prime_power_cycles ko.pos pp power letters van (Fintype.card_option.trans eq)
  · intro t ne
    have letters := corrected_row (P := (phase a A, phase b B)) norm.1 norm.2.1 t
    apply prime_power_cycles ko.pos pp power letters (corrected_zero norm ne)
    rw [Fintype.card_sum, Fintype.card_option, ← two_mul, mul_assoc]
    exact congrArg (2 * ·) eq

/-- Ordered count over an odd prime power, including empty solution sets. -/
theorem prime_power_count (hk : 1 < k) (ko : Odd k) (least : p = k.minFac)
    (power : ∃ e : ℕ, k = p ^ e) (n : 1 < Fintype.card G) :
    (legendrePairs k G).encard = ↑(k ^ 2) * (normalizedPairs k G).encard := by
  apply count_pairs ko.pos n
  rintro ⟨A, B⟩ pair
  obtain ⟨_, a, b, ha, hb, normalized, _⟩ := prime_power_normalization hk ko least power n pair
  exact ⟨a, ha.1, b, hb.1, normalized⟩

end ConductorDescent.Interval
