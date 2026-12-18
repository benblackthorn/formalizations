module

public import ConductorDescent.Statements.PhaseFibre
import ConductorDescent.Boundary.Counting
import ConductorDescent.Boundary.Energy
import ConductorDescent.Boundary.Normalization
import ConductorDescent.Boundary.Splitting
import ConductorDescent.Interval.CommonPrime
import ConductorDescent.Interval.Counting
import ConductorDescent.Interval.PrimeInventory
import ConductorDescent.Interval.PrimePowers
import ConductorDescent.Interval.ShortRows
import ConductorDescent.Interval.SignedRows

/-!
# Descent and counts through the two-cycle boundary

The same conclusions hold in the whole printed interval for a prime
alphabet. The odd-order theorem is used only in the composite alphabet
case at the two-cycle boundary.
-/

public section

namespace ConductorDescent.Interval

open Boundary

universe u

variable {k p r : ℕ} {G : Type u} [Group G] [Fintype G]

private theorem reach_prime (hk : 1 < k) (ko : Odd k) (least : p = k.minFac)
    (n : 1 < Fintype.card G)
    (range : k.Prime ∨ Fintype.card G + 1 < 2 * p ∨
      (Fintype.card G + 1 = 2 * p ∧ FeitThompson G))
    (some : (legendrePairs k G).Nonempty) :
    ∃ r : ℕ, r.Prime ∧ r ∣ k ∧ r ∣ Fintype.card G + 1 ∧
      ∀ A B : G → ℂ, (A, B) ∈ legendrePairs k G →
        ∃ a b : ℂ, IsUniqueNormalizingPhase k A a ∧ IsUniqueNormalizingPhase k B b ∧
          (phase a A, phase b B) ∈ normalizedPairs r G := by
  obtain ⟨⟨C, D⟩, pair⟩ := some
  rcases range with kp | short | ⟨eq, ft⟩
  · have pow : ∃ e : ℕ, k = k ^ e := ⟨1, (pow_one _).symm⟩
    have least' := kp.minFac_eq.symm
    refine ⟨k, kp, dvd_refl _, prime_power_divides ko least' kp pow n pair, ?_⟩
    intro A B h
    obtain ⟨_, a, b, ha, hb, normalized, _⟩ := prime_power_normalization hk ko least' pow n h
    exact ⟨a, b, ha, hb, normalized⟩
  · obtain ⟨prime, dv, _⟩ := short_normalization hk ko least n short pair
    exact ⟨_, prime, dv, dvd_refl _, fun _ _ h => (short_normalization hk ko least n short h).2.2⟩
  · have len : Fintype.card G = 2 * p - 1 := by omega
    have pp : p.Prime := least ▸ Nat.minFac_prime hk.ne'
    have dv : p ∣ k := least ▸ Nat.minFac_dvd k
    refine ⟨p, pp, dv, by rw [eq]; exact Nat.dvd_mul_left _ _, ?_⟩
    rintro A B ⟨ra, rb, lag⟩
    obtain ⟨⟨a, ⟨ha, sa⟩, _⟩, ⟨b, ⟨hb, sb⟩, _⟩⟩ :=
      normalizing_phases hk ko least len A B ra rb lag
    refine ⟨a, b, unique_phase ha sa, unique_phase hb sb, ?_⟩
    rw [← normalized_eq hk ko least len ft]
    exact ⟨⟨phase_row a ha A ra, phase_row b hb B rb,
      phase_lags ko.pos.ne' ha hb (A := A) (B := B) lag⟩, sa, sb⟩

/-- The prime, normalizations, partitions, conductors, inventories, existence
and literal equality through two cycles or throughout for a prime alphabet. -/
theorem interval_through_two_or_prime (hk : 1 < k) (ko : Odd k) (least : p = k.minFac)
    (n : 1 < Fintype.card G) (hi : Fintype.card G ≤ 4 * p - 1)
    (range : k.Prime ∨ Fintype.card G + 1 < 2 * p ∨
      (Fintype.card G + 1 = 2 * p ∧ FeitThompson G))
    (some : (legendrePairs k G).Nonempty) :
    let H := Fintype.card G + 1
    ∃ r : ℕ, r.Prime ∧ r ∣ k ∧ r ∣ H ∧
      (∀ q : ℕ, q.Prime → q ∣ k → q ∣ H → q = r) ∧
      let h := H / r
      H = h * r ∧ 1 ≤ h ∧ h ≤ 4 ∧
      (∀ A B : G → ℂ, (A, B) ∈ legendrePairs k G →
        ∃ a b : ℂ, IsUniqueNormalizingPhase k A a ∧ IsUniqueNormalizingPhase k B b ∧
          (phase a A, phase b B) ∈ normalizedPairs k G ∧
          SplitsIntoCycles h r (completedRow (phase a A)) ∧
          SplitsIntoCycles h r (completedRow (phase b B)) ∧
          (∀ t : G, t ≠ 1 →
            SplitsIntoCycles (2 * h) r (correctedList (phase a A) (phase b B) t)) ∧
          rowConductor A = r ∧ rowConductor B = r ∧
          HasPrimeInventory h r (phase a A) ∧ HasPrimeInventory h r (phase b B)) ∧
      (legendrePairs r G).Nonempty ∧ normalizedPairs k G = normalizedPairs r G := by
  intro H
  obtain ⟨r, rp, rd, rh, normalize⟩ := reach_prime hk ko least n range some
  obtain ⟨only, eq, low, high⟩ := common_prime_bounds ko least (by omega) (by omega) rp rd rh
  have r3 := odd_ge_three rp (ko.of_dvd_nat rd)
  refine ⟨r, rp, rd, rh, only, eq, low, high, ?_, ?_, Set.Subset.antisymm ?_ (normalized_mono rd)⟩
  · intro A B h
    obtain ⟨a, b, ha, hb, pair⟩ := normalize A B h
    obtain ⟨ia, ca⟩ := prime_inventory rp eq pair.1.1 pair.2.1
    obtain ⟨ib, cb⟩ := prime_inventory rp eq pair.1.2.1 pair.2.2
    exact ⟨a, b, ha, hb, normalized_mono rd pair, ca, cb, prime_lag_cycles rp eq pair.1,
      inventory_conductor r3 low (letter_ne_zero ko.pos.ne' ha.1) ia,
      inventory_conductor r3 low (letter_ne_zero ko.pos.ne' hb.1) ib, ia, ib⟩
  · obtain ⟨⟨A, B⟩, h⟩ := some
    obtain ⟨a, b, _, _, pair⟩ := normalize A B h
    exact ⟨_, pair.1⟩
  · rintro ⟨A, B⟩ ⟨h, sa, sb⟩
    obtain ⟨a, b, ha, hb, pair⟩ := normalize A B h
    have ea : a = 1 := phase_unique A ha.2.1 (by rw [rowSum_phase, one_mul]; exact sa)
    have eb : b = 1 := phase_unique B hb.2.1 (by rw [rowSum_phase, one_mul]; exact sb)
    have one (W : G → ℂ) : phase 1 W = W := funext fun x => one_mul (W x)
    simpa only [ea, eb, one] using pair

end ConductorDescent.Interval
