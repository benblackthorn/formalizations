module

public import PSGridCountData

/-! Signed rectangle averages and the two steps at each grid scale. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {n : ℕ}

/-- Uniform signed mean on two finite sets, zero if either is empty. -/
@[expose] def gridPairMean (T : V n → V n → ℝ) (A B : Finset (V n)) : ℝ :=
  (∑ x ∈ A, ∑ y ∈ B, T x y) / ((A.card : ℝ) * B.card)

/-- One-hot labels use `i` row blocks and `j` column blocks of width `m`.
The spread cutoffs cover the forbidden spans. The loss exponent pays for the projection
and all row labels. Even for `b = n`, the column list spans at most `S` dimensions. -/
@[expose] def GridFits (d n k e t a b u v L : ℕ) : Prop :=
  ∃ m i j r s : ℕ, 0 < m ∧ i + j = d ∧ 0 < r ∧ 0 < s ∧ r ≤ u ∧ r + s ≤ v ∧
    (m ^ i + 1) * 2 ^ (2 * d * m + 2 * e + 12) ≤ 2 ^ L ∧
    let S := s * m ^ j
    GridCost n k a (min b S) (r * m ^ i) S e t

/-- The sampling and counting bound for one orientation of a table. -/
@[expose] def GridTerminal (d k e t : ℕ) (T : V n → V n → ℝ) : Prop :=
  ∀ a b u v L : ℕ, a ≤ n → b ≤ n → GridFits d n k e t a b u v L →
    ∀ A B : Finset (V n), spanDim (A : Set (V n)) ≤ a → spanDim (B : Set (V n)) ≤ b →
      GridSpread u L A → GridSpread v L B → gridPairMean T A B ≤ 4 / (2 : ℝ) ^ e

/-- The signed bound on the initial large sets, before any restriction. -/
@[expose] def GridLarge (k e : ℕ) (T : V n → V n → ℝ) : Prop :=
  ∀ A B : Finset (V n), 2 ^ k ≤ A.card → 2 ^ k ≤ B.card → gridPairMean T A B ≤ 8 / (2 : ℝ) ^ e

/-- Maximize total excess over `τ`. Each side retains at least a `1 / p` fraction.
Restricting either side alone to any nonempty subset preserves the lower bound. -/
@[expose] def GridSelection : Prop :=
  ∀ (n p : ℕ) (T : V n → V n → ℝ) (A₀ B₀ : Finset (V n)) (τ : ℝ),
    0 < p → 0 ≤ τ → (∀ x y, |T x y| ≤ 1) → τ + 1 / (p : ℝ) ≤ gridPairMean T A₀ B₀ →
    ∃ A ⊆ A₀, ∃ B ⊆ B₀, A₀.card ≤ A.card * p ∧ B₀.card ≤ B.card * p ∧
      (∀ U ⊆ A, U.Nonempty → τ ≤ gridPairMean T U B) ∧
      (∀ W ⊆ B, W.Nonempty → τ ≤ gridPairMean T A W)

/-- The first side has dimension at most `w`. The intermediate cap `v` separates the
balanced test from the test with unrestricted second side. At `v = n` only the first is needed. -/
@[expose] def GridLevel (d n k e t u w L : ℕ) : Prop :=
  let a := min n w
  ∃ v ≤ n, GridFits d n k e t a v u u L ∧ (v < n → GridFits d n k e t a n u v L)

/-- At level `z` the first dimension can drop from `u (z + 1)` to `u z`, possibly after
exchanging sides. The `4 * L` bits cover selection and up to two restrictions per side.
The rank budget is `r`. The minimum log size `K 0` rules out a drop past the bottom level. -/
@[expose] def GridScales (d n k r e t : ℕ) : Prop :=
  ∃ (top : ℕ) (u K : ℕ → ℕ), top < n ∧ n ≤ u (top + 1) ∧
    u 0 ≤ k / 2 ∧ k / 2 < K 0 ∧ K (top + 1) ≤ k ∧
    ∀ z ≤ top, ∃ L : ℕ, 4 * n * 2 ^ e ≤ 2 ^ L ∧ K z + 4 * L ≤ K (z + 1) ∧
      GridLevel d n r e t (u z) (u (z + 1)) L

/-- Local cost estimate for both choices of block counts. In addition to
the area conditions, the shorter balanced list must pay for the rank budget. -/
@[expose] def GridSizeCost : Prop :=
  ∀ d n r e t u m s : ℕ, 2 ≤ d → 8 ≤ u → u ≤ n → 1 ≤ s → r ≤ 16 * s * u →
    1 ≤ m → e ≤ 4 * d * m →
    2 ^ (60 * d) * 2 ^ (6 * e) * (s * n) ≤ u * m ^ d →
    2 ^ (2 * e + 13) * r ≤ u * m ^ (d / 2) →
    2 ^ (60 * d) * 2 ^ (2 * e) * t ≤ u * (u * m ^ d) →
      GridLevel d n r e t u (2 ^ (2 * d) * u) (16 * (d + 2) * m)

/-- The scale index determines the block width and the allowed loss at this level. -/
@[expose] def GridWidth : Prop :=
  ∀ d n e t w q u : ℕ, 2 ≤ d → 1 ≤ w → 1 ≤ q → u ≤ n → w * (q ^ 2) ^ d ≤ u →
    2 ^ (6 * e) * n ≤ w ^ (d + 1) → 2 ^ (2 * e) * t ≤ w ^ (d + 2) →
    let m := 2 ^ 64 * (w / q)
    1 ≤ m ∧ e ≤ 4 * d * m ∧ 4 * n * 2 ^ e ≤ 2 ^ (16 * (d + 2) * m) ∧
      2 ^ (60 * d) * 2 ^ (6 * e) * n ≤ u * m ^ d ∧
      2 ^ (60 * d) * 2 ^ (2 * e) * t ≤ u * (u * m ^ d) ∧ 2 ^ 63 * w ≤ q ^ 2 * m

/-- A single constant supplies the scales in every interpolation degree. -/
@[expose] def GridArithmetic : Prop :=
  ∃ C : ℕ, 0 < C ∧ ∀ d n k e t w s : ℕ, 2 ≤ d → 1 ≤ k → k ≤ n → 1 ≤ w → 1 ≤ s →
    C * (d + 2) * w ≤ k → 2 ^ (6 * e) * (s * n) ≤ w ^ (d + 1) →
    2 ^ (2 * e) * s ≤ w ^ (d / 2) → 2 ^ (2 * e) * t ≤ w ^ (d + 2) →
      GridScales d n k (2 * s * k) e t

/-- Descent through the levels transfers both orientations of the terminal test to large sets.
The table need not be symmetric. -/
@[expose] def GridPropagation : Prop :=
  ∀ d n k r e t : ℕ, GridScales d n k r e t →
    ∀ T : V n → V n → ℝ, (∀ x y, |T x y| ≤ 1) →
      GridTerminal d r e t T → GridTerminal d r e t (flip T) → GridLarge k e T

/-- Exclusion of bad grids with rank budget r gives the flat-source test at entropy k. -/
@[expose] def GridReduction : Prop :=
  ∀ d D n k r e t : ℕ, d + 2 ≤ D → GridScales d n k r e t →
    ∀ (g : V n → V n → F) (f : Coeff n D), ¬ GridBad r e t g f →
    ∀ U W : V n → V r, GridFlatTest k e (fun x y => g x y + U x ⬝ᵥ W y) f

end PolynomialSums
