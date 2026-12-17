module

public import PolynomialSums

/-! A coordinate flat and its translates in the extra directions. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {n D : ℕ}

/-- The coordinate space supported on the first k positions. -/
@[expose] def initialFlat (n k : ℕ) : Finset (V n) :=
  Finset.univ.filter fun x => ∀ i, k ≤ i.val → x i = 0

/-- Add a unit vector for each position from k through r - 1. -/
@[expose] def extendedFlat (n k r : ℕ) : Finset (V n) :=
  initialFlat n k ∪
    (Finset.univ.filter fun i : Fin n => k ≤ i.val ∧ i.val < r).image (fun i => Pi.single i 1)

/-- Terms of degree at least j supported on the first r coordinates,
with at most one index outside the first k. -/
@[expose] def activeTerms (n D k r j : ℕ) : Finset (Term n D) :=
  Finset.univ.filter fun s => j ≤ s.val.card ∧ (∀ i ∈ s.val, i.val < r) ∧
    (s.val.filter fun i => k ≤ i.val).card ≤ 1

/-- The coordinate sets realize the size and dimension thresholds simultaneously. -/
@[expose] def FlatGeometry : Prop :=
  ∀ n k r : ℕ, k ≤ r → r ≤ n →
    (initialFlat n k).card = 2 ^ k ∧ 2 ^ k ≤ (extendedFlat n k r).card ∧
    SumSpan r (initialFlat n k) (extendedFlat n k r)

/-- Among monomials of degree at least `j`, those outside `activeTerms` vanish on the sumset.
The remaining monomials use the first k coordinates and at most one extra direction. -/
@[expose] def ActiveSupport : Prop :=
  ∀ n d k r j : ℕ, k ≤ r → r ≤ n →
    (activeTerms n (d + 1) k r j).card ≤
      (∑ i ∈ Finset.Icc j (d + 1), k.choose i) +
      (r - k) * ∑ i ∈ Finset.Icc (j - 1) d, k.choose i ∧
    ∀ s : Term n (d + 1), j ≤ s.val.card → s ∉ activeTerms n (d + 1) k r j →
      ∀ x ∈ initialFlat n k, ∀ y ∈ extendedFlat n k r, mon (x + y) s.val = 0

/-- Vanishing on the sum of the coordinate set and its extension. -/
@[expose] def ZeroOnFlat (k r : ℕ) (f : Coeff n D) : Prop :=
  ∀ x ∈ initialFlat n k, ∀ y ∈ extendedFlat n k r, eval f (x + y) = 0

/-- Cost of making all relevant coefficients zero. -/
@[expose] def ZeroOnFlatBound : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∃ C : ℕ, 0 < C ∧ ∀ n k r : ℕ, 1 ≤ k → k ≤ r → r ≤ n →
    Fintype.card (Coeff n (d + 1)) ≤
      Nat.card {f : Coeff n (d + 1) // ZeroOnFlat k r f} * 2 ^ (C * r * k ^ d)

end PolynomialSums
