module

public import ConductorDescent.Statements.PrimaryFamilies

/-!
# The larger range, comparison matrices and fixed-cycle families
-/

public section

namespace ConductorDescent

universe u

/-- A completed row of length five times the least prime fits for primes above forty. -/
@[expose]
def FiveCyclesInRange : Prop :=
  ∀ p : ℕ, p.Prime → 40 < p → InPrimaryRange p (5 * p)

/-- The estimates on the quotient and remainder in the completed length. -/
@[expose]
def PrimarySlack : Prop :=
  ∀ p H : ℕ, 11 ≤ p → p ≤ H → InPrimaryRange p H →
    let b : ℤ := ↑(H / p)
    let d : ℤ := ↑(H % p)
    let c := (p : ℤ) - 2 * b * (b - 1)
    2 * H < p ^ 2 ∧ 1 ≤ c ∧ 2 * (2 * b - 1) * d < c * p

/-- The arithmetic upper bound on available cycles after reserving two at each lag. -/
@[expose]
def CapacityBound : Prop :=
  ∀ p H : ℕ, 11 ≤ p → p ≤ H → InPrimaryRange p H →
    let b : ℚ := ↑(H / p)
    let v := (H : ℚ) / p
    (2 * b - 2) * ((H : ℚ) - 2) ≤ (2 * v - 2) * ((H : ℚ) - 2) ∧
    (2 * v - 2) * ((H : ℚ) - 2) < (p : ℚ) ^ 2 - 4 * (v - 1)

/-- The uniform prime length and its projection. Normalizing phases are in
the original alphabet. -/
@[expose]
def PrimaryRangeDescent : Prop :=
  ∀ (k p : ℕ) (G : Type u) [Group G] [Fintype G],
    1 < k → p = k.minFac → 11 ≤ p → 1 < Fintype.card G →
    InPrimaryRange p (Fintype.card G + 1) →
    (legendrePairs k G).Nonempty →
    let H := Fintype.card G + 1
    ∃ r : ℕ, r.Prime ∧ r ∣ H ∧ r ∣ k ∧
      (∀ q : ℕ, q.Prime → q ∣ H → q ∣ k → q = r) ∧
      let h := H / r
      let m := r ^ k.factorization r
      let π := primaryProjection k r
      (∀ A B : G → ℂ, (A, B) ∈ legendrePairs k G →
        r ∣ rowConductor A ∧ r ∣ rowConductor B ∧
        ∃ a b : ℂ, IsUniqueNormalizingPhase k A a ∧ IsUniqueNormalizingPhase k B b ∧
          (phase a A, phase b B) ∈ normalizedPairs k G ∧
          SplitsIntoCycles h r (completedRow (phase a A)) ∧
          SplitsIntoCycles h r (completedRow (phase b B)) ∧
          ∀ t : G, t ≠ 1 →
            SplitsIntoCycles (2 * h) r (correctedList (phase a A) (phase b B) t)) ∧
      (∀ P ∈ normalizedPairs k G, (π ∘ P.1, π ∘ P.2) ∈ normalizedPairs m G) ∧
      ((legendrePairs k G).Nonempty ↔ (legendrePairs m G).Nonempty)

/-- The largest odd prime power is bounded for every comparison matrix.
With a cross comparison the same bound applies to every odd divisor. -/
@[expose]
def ComparisonTorsion : Prop :=
  ∀ (h n : ℕ) [NeZero h] (M : Comparisons h n),
    ∃ d, IsSmithExponent M d ∧
      (∀ q a : ℕ, q.Prime → Odd q → 1 ≤ a → q ^ a ∣ d → q ^ a ≤ comparisonBound h) ∧
      (HasCross M → ∀ u : ℕ, Odd u → u ∣ d → u ≤ comparisonBound h)

/-- Abstract comparisons attain the bound with a cross comparison.
No realization by a Legendre pair is asserted. -/
@[expose]
def SharpComparisonBound : Prop :=
  ∀ (h : ℕ) [NeZero h], 2 ≤ h →
    ∃ (n : ℕ) (M : Comparisons h n), HasCross M ∧ IsSmithExponent M (comparisonBound h)

/-- For four slots no odd prime above nineteen occurs, and nineteen occurs. -/
@[expose]
def FourSlotPrimes : Prop :=
  (∀ (n : ℕ) (M : Comparisons 4 n) (d q : ℕ), IsSmithExponent M d →
    q.Prime → Odd q → q ∣ d → q ≤ 19) ∧
  ∃ (n : ℕ) (M : Comparisons 4 n), IsSmithExponent M 19

/-- For fixed cycles the primary projection has a small member in its family.
When the least prime exceeds the indicated bound, the original pair itself
lies in a family through a pair over the prime alphabet. -/
@[expose]
def PrimaryFamilyBound : Prop :=
  ∀ (k p r h : ℕ) (G : Type u) [Group G] [Fintype G],
    1 < k → Odd k → p = k.minFac → r.Prime → r ∣ k → 1 ≤ h → 1 < Fintype.card G →
    Fintype.card G + 1 = h * r → ∀ P ∈ normalizedPairs k G,
    SplitsIntoCycles h r (completedRow P.1) → SplitsIntoCycles h r (completedRow P.2) →
    (∀ t : G, t ≠ 1 → SplitsIntoCycles (2 * h) r (correctedList P.1 P.2 t)) →
    let π := primaryProjection k r
    let Q := (π ∘ P.1, π ∘ P.2)
    let m := r ^ (1 + Nat.log r (comparisonBound h))
    let limit := if h = 4 then 19 else comparisonBound h
    (∃ R ∈ normalizedPairs k G, R ∈ normalizedPairs m G ∧ InUnitFamily R Q) ∧
    (limit < r → (normalizedPairs r G).Nonempty) ∧
    (limit < p → ∃ R ∈ normalizedPairs r G, InUnitFamily R P)

/-- In the primary range, existence descends to the prime alphabet
when the least prime divisor of `k` exceeds the comparison bound. -/
@[expose]
def FixedCycleExistence : Prop :=
  ∀ (k p r h : ℕ) (G : Type u) [Group G] [Fintype G],
    1 < k → p = k.minFac → 11 ≤ p → 1 ≤ h → comparisonBound h < p →
    r.Prime → r ∣ k → 1 < Fintype.card G → Fintype.card G + 1 = h * r →
    InPrimaryRange p (Fintype.card G + 1) →
    ((legendrePairs k G).Nonempty ↔ (legendrePairs r G).Nonempty)

end ConductorDescent
