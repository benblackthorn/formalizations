module

public import ConductorDescent.Applications.FinitePentagons
public import ConductorDescent.Applications.PureAt
import ConductorDescent.Applications.PrimePurity
import ConductorDescent.Applications.CoprimePowers
import ConductorDescent.Applications.ThirdPower
import Mathlib.Data.Nat.Factors

/-!
# Reducing the finite alphabet range at order twenty-four

A prime factor q different from five can be removed by raising every
letter to the q-th power. Iterating this leaves only prime multiples
of five and a single bounded power of five.
-/

public section

namespace ConductorDescent

private theorem power_alphabet {ι : Type*} {W : ι → ℂ} {k q : ℕ}
    (h : IsRow (5 * (q * k)) W) : IsRow (5 * k) (fun x => W x ^ q) := by
  intro i
  change (W i ^ q) ^ (5 * k) = 1
  rw [← pow_mul, ← Nat.mul_assoc, Nat.mul_comm q, Nat.mul_assoc]
  exact h i

private theorem reduce_factor {q k : ℕ} (hc : q.Coprime 5) (hq : PureAt q) (hk : PureAt k) :
    PureAt (q * k) := by
  intro A B hp ha hb
  obtain ⟨h₁, h₂⟩ := hk _ _ (hp.power hc) (power_alphabet ha) (power_alphabet hb)
  apply hq A B hp
  · intro i
    change A i ^ (5 * q) = 1
    rw [Nat.mul_comm, pow_mul]
    exact h₁ i
  · intro i
    change B i ^ (5 * q) = 1
    rw [Nat.mul_comm, pow_mul]
    exact h₂ i

private theorem reduce_five_power (h : PureAt 25) {a : ℕ} : PureAt (5 ^ a) := by
  have hs : normalizedPairs 125 (CyclicTime 24) ⊆ normalizedPairs 5 (CyclicTime 24) := by
    rintro ⟨U, V⟩ hw
    have hp := split_of_normalized (r := 5) (n := 2) (by simp [CyclicTime]) hw
    obtain ⟨hu, hv⟩ := h U V hp hw.1.1 hw.1.2.1
    exact hp.normalized hu hv
  intro A B hp ha hb
  have he := third_power_twenty_four hs (by omega : 1 ≤ a + 1)
  rw [pow_succ'] at he
  have ht := he.subset (hp.normalized ha hb)
  exact ⟨ht.1.1, ht.1.2.1⟩

/-- It suffices to test order 125 and orders five times a prime at most
53 other than five. All the test domains are finite. -/
theorem bounded_of_prime_tests (h₅ : PureAt 25)
    (hq : ∀ q : ℕ, q.Prime → q ≤ 53 → q ≠ 5 → PureAt q) :
    BoundedPentagons (CyclicTime 24) 5 := by
  intro m hm hl
  change PureAt m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases he : ∃ q, Nat.Prime q ∧ q ∣ m ∧ q ≠ 5
    · obtain ⟨q, hp, hd, hn⟩ := he
      have htest : PureAt q := by
        by_cases hb : 53 < q
        · exact prime_purity (hq 2 Nat.prime_two (by decide) (by decide)) hp hb
        exact hq q hp (by omega) hn
      obtain ⟨k, rfl⟩ := hd
      have hk := Nat.pos_of_mul_pos_left hm
      have hlt : k < q * k := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hk
      exact reduce_factor ((Nat.coprime_primes hp Nat.prime_five).mpr hn)
        htest (ih k hlt hk (hlt.le.trans hl))
    · have hp := Nat.eq_prime_pow_of_unique_prime_dvd (p := 5) hm.ne'
        (fun {q} hprime hd => by_contra fun hn => he ⟨q, hprime, hd, hn⟩)
      rw [hp]
      exact reduce_five_power h₅

end ConductorDescent
