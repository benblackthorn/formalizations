module

public import ConductorDescent.Interval.AssemblyParts

/-!
# Combining the local conclusions

The local descent result for an already normalized pair remembers
the same witnesses as the global assertion. Uniqueness of the common
prime and the length formula will make all such witnesses agree.
-/

public section

namespace ConductorDescent.Interval.Assembly

universe u v

variable {G : Type u} [Group G] [Fintype G]

/-- Every pair admits independent phases in the alphabet with both sums negative. -/
@[expose]
def Normalizes (k : ℕ) (G : Type u) [Group G] [Fintype G] : Prop :=
  ∀ Q ∈ legendrePairs k G, ∃ a ∈ roots k, ∃ b ∈ roots k,
    (phase a Q.1, phase b Q.2) ∈ normalizedPairs k G

/-- Partitions of a normalized pair, and descent for it up to the two exceptions. -/
@[expose]
def Local (k p : ℕ) (P : (G → ℂ) × (G → ℂ)) : Prop :=
  ∃ r h : ℕ, r.Prime ∧ r ∣ k ∧ Parts h r P ∧ (legendrePairs r G).Nonempty ∧
    (¬ ((Nonempty (G ≃* CyclicTime 8) ∧ 15 ∣ k) ∨
        (Fintype.card G = 4 * p - 1 ∧ 11 ≤ p)) → P ∈ normalizedPairs r G)

/-- The complete interval conclusion at a fixed alphabet, least prime and time group. -/
@[expose]
def Result (k p : ℕ) (G : Type u) [Group G] [Fintype G] : Prop :=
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

end ConductorDescent.Interval.Assembly
