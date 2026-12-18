module

public import ConductorDescent.Statements.PhaseFibre
import ConductorDescent.Interval.FromThree
import ConductorDescent.SmallNorm.TernaryDescent
import ConductorDescent.Interval.FromFive
import ConductorDescent.Interval.FromSeven
import ConductorDescent.Interval.AssemblyCounts
import ConductorDescent.Applications.AtNineteen

/-!
# Descent through four cycles

The least prime separates the two short intervals from the general case.
At five the last possible order is excluded. In the other cases
we use the corresponding descent throughout the interval.
-/

public section

namespace ConductorDescent

open ConductorDescent.Interval

universe u

/-- Existence descends throughout the four-cycle interval. -/
theorem interval_descent :
  ∀ (k p : ℕ) (G : Type u) [Group G] [Fintype G],
    1 < k → Odd k → p = k.minFac → 1 < Fintype.card G → Fintype.card G ≤ 4 * p - 1 →
    FeitThompson G → (legendrePairs k G).Nonempty →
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
          (normalizedPairs k G = normalizedPairs r G →
            rowConductor A = r ∧ rowConductor B = r ∧
            HasPrimeInventory h r (phase a A) ∧ HasPrimeInventory h r (phase b B))) ∧
      (legendrePairs r G).Nonempty ∧
      (¬ ((Nonempty (G ≃* CyclicTime 8) ∧ 15 ∣ k) ∨
          (Fintype.card G = 4 * p - 1 ∧ 11 ≤ p)) →
        normalizedPairs k G = normalizedPairs r G) := by
  intro k p G _ _ hk odd least n hi ft
  have prime : p.Prime := least ▸ Nat.minFac_prime hk.ne'
  have oddp : Odd p := odd.of_dvd_nat (least ▸ Nat.minFac_dvd k)
  have cases : p = 3 ∨ p = 5 ∨ 7 ≤ p := by
    have := prime.two_le
    obtain ⟨v, hv⟩ := oddp
    omega
  rcases cases with rfl | rfl | seven
  · refine from_three hk odd least n hi ft ?_
    intro size A B pair sa sb split
    exact ⟨3, 4, Nat.prime_three, least ▸ Nat.minFac_dvd k, by omega,
      SmallNorm.Time.Eleven.Ternary.signed_eleven odd least size pair sa sb split⟩
  · exact from_five no_pair_at_nineteen hk odd least n hi ft
  · exact from_seven hk odd least n hi ft seven

/-- Counting the two row phases gives the ordered-pair formulas. -/
theorem existence_and_counts :
  ∀ (k p r : ℕ) (G : Type u) [Group G] [Fintype G],
    1 < k → Odd k → p = k.minFac → 1 < Fintype.card G → Fintype.card G ≤ 4 * p - 1 →
    r.Prime → r ∣ k → r ∣ Fintype.card G + 1 → FeitThompson G →
    legendrePairs r G ⊆ legendrePairs k G ∧
    ((legendrePairs k G).Nonempty ↔ (legendrePairs r G).Nonempty) ∧
    (legendrePairs k G).encard = ↑(k ^ 2) * (normalizedPairs k G).encard ∧
    (normalizedPairs k G = normalizedPairs r G →
      (legendrePairs k G).encard = ↑((k / r) ^ 2) * (legendrePairs r G).encard) := by
  intro k p r G _ _ hk odd least n hi rp rd rh ft
  exact Assembly.counts odd n rp rd rh (p := p) (interval_descent k p G hk odd least n hi ft)

end ConductorDescent
