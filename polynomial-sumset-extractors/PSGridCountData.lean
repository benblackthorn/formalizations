module

public import PSGridSampleData

/-! Counting signed grids of sums and passing from flat sources to weighted bias. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

/-- Bits for two linear maps, the restricted bilinear form, both coordinate lists
and one k-bit vector and one sign per list position. -/
@[expose] def gridBits (n k a b R S : ℕ) : ℕ :=
  n * (a + b) + a * b + a * R + b * S + k * (R + S) + R + S

/-- The cells pay for the record, the four size parameters and the failure exponent. -/
@[expose] def GridCost (n k a b R S e t : ℕ) : Prop :=
  (gridBits n k a b R S + 8 * n + t + 1) * 2 ^ (2 * e + 4) ≤ R * S

/-- A finite cover of both lists and their combined correction table.
The cover may include records that fail the independence test. -/
@[expose] def GridRecordBound : Prop :=
  ∀ n k a b R S : ℕ,
    ∃ C : Finset ((Fin R → V n) × (Fin S → V n) × (Fin R × Fin S → F)),
      C.card ≤ 2 ^ gridBits n k a b R S ∧
      ∀ (X : Fin R → V n) (Y : Fin S → V n),
        spanDim (Set.range X) = a → spanDim (Set.range Y) = b →
        ∀ (L : V n →ₗ[F] V n →ₗ[F] F) (U : Fin R → V k) (W : Fin S → V k)
        (r : V R) (s : V S),
          (X, Y, fun z => L (X z.1) (Y z.2) + U z.1 ⬝ᵥ W z.2 + r z.1 + s z.2) ∈ C

/-- Some independent grid within budget has signed mean above the threshold.
Only the mask g is fixed before the choice of f. -/
@[expose] def GridBad {n D : ℕ} (k e t : ℕ) (g : V n → V n → F) (f : Coeff n D) : Prop :=
  ∃ (R S : ℕ) (X : Fin R → V n) (Y : Fin S → V n)
    (L : V n →ₗ[F] V n →ₗ[F] F) (U : Fin R → V k) (W : Fin S → V k)
    (r : V R) (s : V S),
    GridIndependent D X Y ∧
    GridCost n k (spanDim (Set.range X)) (spanDim (Set.range Y)) R S e t ∧
    1 / (2 : ℝ) ^ e <
      (∑ i, ∑ j, bitSign (eval f (X i + Y j) + (g (X i) (Y j) + U i ⬝ᵥ W j) +
        L (X i) (Y j) + r i + s j)) /
        ((R : ℝ) * S)

/-- One probability bound covers all lengths, ranks, signs and bilinear forms. -/
@[expose] def GridCount : Prop :=
  ∀ n D k e t : ℕ, 1 ≤ n → ∀ g : V n → V n → F,
    Rare (GridBad (D := D) k e t g) t

/-- One-sided signed means on two uniform sets of exactly 2^k points each. -/
@[expose] def GridFlatTest {n D : ℕ} (k e : ℕ) (g : V n → V n → F) (f : Coeff n D) : Prop :=
  ∀ A B : Finset (V n), A.card = 2 ^ k → B.card = 2 ^ k →
    ∀ (L : V n →ₗ[F] V n →ₗ[F] F) (r s : V n → F),
      (∑ x ∈ A, ∑ y ∈ B, bitSign (eval f (x + y) + g x y + L x y + r x + s y)) /
        ((A.card : ℝ) * B.card) ≤ 8 / (2 : ℝ) ^ e

/-- Four real components suffice to pass from the signed test to complex weights. -/
@[expose] def GridFlatTransfer : Prop :=
  ∀ n D k b : ℕ, k ≤ n → ∀ (g : V n → V n → F) (f : Coeff n D),
    GridFlatTest k (b + 5) g f → WeightedSumTest k b g f

end PolynomialSums
