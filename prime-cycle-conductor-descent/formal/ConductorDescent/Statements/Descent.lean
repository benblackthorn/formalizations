module

public import ConductorDescent.Statements.Primary
public import ConductorDescent.Statements.PhaseFibre

/-!
# Descent through four cycles

Existence descends to the prime alphabet throughout the interval. Literal equality
of the normalized sets has two possible exceptions. The odd-order theorem, when
used, is an explicit hypothesis on the given group.
-/

public section

namespace ConductorDescent

universe u

/-- For odd `k` with least prime factor `p` and `1 < |G| ≤ 4p − 1`, assume `FeitThompson G`.
If a pair exists over the `k`th roots, exactly one prime divides both `k` and `|G| + 1`.
The conductor and inventory conclusions hold whenever the normalized sets agree. -/
@[expose]
def IntervalDescent : Prop :=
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
        normalizedPairs k G = normalizedPairs r G)

/-- The existence and count formulas following descent. The comparison includes
the case when both sets of ordered pairs are empty. -/
@[expose]
def ExistenceAndCounts : Prop :=
  ∀ (k p r : ℕ) (G : Type u) [Group G] [Fintype G],
    1 < k → Odd k → p = k.minFac → 1 < Fintype.card G → Fintype.card G ≤ 4 * p - 1 →
    r.Prime → r ∣ k → r ∣ Fintype.card G + 1 → FeitThompson G →
    legendrePairs r G ⊆ legendrePairs k G ∧
    ((legendrePairs k G).Nonempty ↔ (legendrePairs r G).Nonempty) ∧
    (legendrePairs k G).encard = ↑(k ^ 2) * (normalizedPairs k G).encard ∧
    (normalizedPairs k G = normalizedPairs r G →
      (legendrePairs k G).encard = ↑((k / r) ^ 2) * (legendrePairs r G).encard)

/-- The primary projection fixes the primary roots and kills the complementary
roots. It maps each rotated `r`-cycle bijectively onto a cycle, preserving partitions. -/
@[expose]
def ProjectionPreservesCycles : Prop :=
  ∀ k r : ℕ, 0 < k → r.Prime → r ∣ k →
    let a := k.factorization r
    let b := k / r ^ a
    let π := primaryProjection k r
    1 ≤ a ∧ 0 < b ∧ k = r ^ a * b ∧ ¬ (r ∣ b) ∧
    (∀ z ∈ roots k, π z ∈ roots (r ^ a)) ∧
    (∀ z ∈ roots k, ∀ w ∈ roots k, π (z * w) = π z * π w) ∧
    (∀ z ∈ roots (r ^ a), π z = z) ∧ (∀ z ∈ roots b, π z = 1) ∧
    (∀ z ∈ roots r, π z = z) ∧
    (∀ c ∈ roots k, Set.BijOn π ((fun z => c * z) '' roots r)
      ((fun z => π c * z) '' roots r)) ∧
    ∀ (ι : Type u) (h : ℕ) (W : ι → ℂ), IsRow k W → SplitsIntoCycles h r W →
      SplitsIntoCycles h r (π ∘ W)

/-- Some vanishing list of roots no longer sums to zero after primary projection. -/
@[expose]
def ProjectionCanChangeSums : Prop :=
  ∃ k r m : ℕ, 0 < k ∧ r.Prime ∧ r ∣ k ∧ 0 < m ∧
    ∃ W : Fin m → ℂ, IsRow k W ∧ rowSum W = 0 ∧ rowSum (primaryProjection k r ∘ W) ≠ 0

end ConductorDescent
