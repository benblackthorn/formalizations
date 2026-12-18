module

public import ConductorDescent.Statements.Pairs
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Short vanishing lists and missing letters

Multisets record occurrences. The splitting threshold uses the number of distinct
letters, whereas the shortage estimate uses the lengths with multiplicity.
-/

public section

namespace ConductorDescent

/-- The least prime divisor of `k` strictly above `p`. -/
@[expose]
def NextFactor (k p q : ℕ) : Prop :=
  q.Prime ∧ q ∣ k ∧ p < q ∧ ∀ r : ℕ, r.Prime → r ∣ k → p < r → q ≤ r

/-- The list is the multiset sum of translated cycles with prime lengths dividing `k`. -/
@[expose]
def PrimePartition (k : ℕ) (X : Multiset ℂ) : Prop :=
  ∃ b : ℕ, ∃ r : Fin b → ℕ, ∃ c ω : Fin b → ℂ,
    (∀ i, (r i).Prime ∧ r i ∣ k ∧ c i ∈ roots k ∧ IsPrimitiveRoot (ω i) (r i)) ∧
    X = ∑ i : Fin b, (Finset.univ : Finset (Fin (r i))).val.map
      (fun j => c i * ω i ^ j.val)

/-- The vanishing-sum result of Lam and Leung at the given alphabet, with `p`
its least prime divisor. With fewer than three primes the support test is empty. -/
@[expose]
def LamLeung (k p : ℕ) : Prop :=
  ∀ X : Multiset ℂ, (∀ z ∈ X, z ∈ roots k) → X.sum = 0 →
    (∀ q v : ℕ, NextFactor k p q → NextFactor k q v →
      X.toFinset.card < p * (q - 1) + v - q) → PrimePartition k X

/-- The short-list ranges, including the two corrections when the length is fourteen.
The size of the support in the outside result counts each root only once. -/
@[expose]
def SplittingRanges : Prop :=
  ∀ k p : ℕ, 1 < k → Odd k → p = k.minFac → LamLeung k p →
    (∀ q v : ℕ, NextFactor k p q → NextFactor k q v →
      (p = 3 → 14 ≤ p * (q - 1) + v - q) ∧
      (p = 5 → 34 ≤ p * (q - 1) + v - q)) ∧
    ∀ X : Multiset ℂ, (∀ z ∈ X, z ∈ roots k) → X.sum = 0 →
      (X.card ≤ 4 * p ∨ (7 ≤ p ∧ X.card ≤ 8 * p) ∨
        (p = 3 ∧ X.card ≤ 14 ∧ 2 ≤ X.count 1)) → PrimePartition k X

/-- Average powers over units modulo `k`. For a `k`th root this gives its normalized trace. -/
@[expose]
noncomputable def normalizedTrace (k : ℕ) [NeZero k] (z : ℂ) : ℂ :=
  (∑ a : (ZMod k)ˣ, z ^ (a : ZMod k).val) / (Nat.totient k : ℂ)

/-- The exact normalized trace and its two bounds away from the identity. -/
@[expose]
def TraceBounds : Prop :=
  ∀ (k p : ℕ) [NeZero k], 1 < k → Odd k → p = k.minFac → ∀ z ∈ roots k,
    (∀ d : ℕ, d ∣ k → IsPrimitiveRoot z d →
      normalizedTrace k z = (ArithmeticFunction.moebius d : ℂ) / (Nat.totient d : ℂ)) ∧
    (z ≠ 1 →
      -1 / ((p - 1 : ℕ) : ℝ) ≤ (normalizedTrace k z).re ∧
      (∀ q, NextFactor k p q →
        (normalizedTrace k z).re ≤ 1 / (((p - 1 : ℕ) : ℝ) * ((q - 1 : ℕ) : ℝ))) ∧
      ((¬ ∃ q, NextFactor k p q) → (normalizedTrace k z).re ≤ 0))

/-- For equal sums with `X.card < p`, a deficiency in `Y` forces a second prime
divisor of `k` and the indicated lower bound on the length of `Y`. -/
@[expose]
def MissingLetter : Prop :=
  ∀ k p : ℕ, 1 < k → Odd k → p = k.minFac → ∀ X Y : Multiset ℂ,
    (∀ z ∈ X, z ∈ roots k) → (∀ z ∈ Y, z ∈ roots k) →
    X.sum = Y.sum → X.card < p → ¬ X ≤ Y →
    ∃ q, NextFactor k p q ∧ (p - X.card) * (q - 1) ≤ Y.card

end ConductorDescent
