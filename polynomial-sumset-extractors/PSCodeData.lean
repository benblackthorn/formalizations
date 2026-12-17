module

public import PolynomialSums

/-! Projected moments and the growth of quadratic evaluation rank. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

/-- Sum of the original vectors in T weighted by the projected monomial S. -/
@[expose] def codeMoment (a m : ℕ) (P : V a →ₗ[F] V m) (T : Finset (V a))
    (S : Finset (Fin m)) : V a :=
  ∑ x ∈ T, mon (P x) S • x

/-- All distinct sets obtained by deleting one element from a member of B. -/
@[expose] def codeFaces (m : ℕ) (B : Finset (Finset (Fin m))) : Finset (Finset (Fin m)) :=
  B.biUnion fun S => S.image S.erase

/-- Degree 3t leaves room for a dependence. At most k^d sets cannot sustain d + 1
successive swaps with t choices of an original element to remove at each step,
always inserting an element outside the original set. -/
@[expose] def CodeScale (d : ℕ) : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ k : ℕ, K ≤ k →
    let t := k / 300
    let l := d + 1
    l ≤ t ∧ 2 * (k ^ d * Fintype.card (Term k (3 * t)) + 1) ^ 2 < 2 ^ k ∧
    k ^ d * l ^ l < t ^ l

/-- One binary dependence gives a subset of positive rank with zero moments
through degree s. The projection separates the points of this subset. -/
@[expose] def CodeMoments : Prop :=
  ∀ a k s : ℕ, 2 * (a * Fintype.card (Term k s) + 1) ^ 2 < 2 ^ k →
    ∀ A : Finset (V a), 2 ^ k ≤ A.card →
    ∃ (T : Finset (V a)) (P : V a →ₗ[F] V k), T ⊆ A ∧ 1 ≤ spanDim (T : Set (V a)) ∧
      Set.InjOn P (T : Set (V a)) ∧ ∀ S : Term k s, codeMoment a k P T S.val = 0

/-- A family of index sets larger than s, one per basis vector of the span of T,
has at most as many distinct one-element deletions as the quadratic evaluation rank. -/
@[expose] def CodePivots : Prop :=
  ∀ a m s : ℕ, ∀ (T : Finset (V a)) (P : V a →ₗ[F] V m),
    Set.InjOn P (T : Set (V a)) → (∀ S : Term m s, codeMoment a m P T S.val = 0) →
    ∃ B : Finset (Finset (Fin m)), B.card = spanDim (T : Set (V a)) ∧
      (∀ S ∈ B, s < S.card) ∧
      (codeFaces m B).card ≤ spanDim (values 2 '' (T : Set (V a)))

/-- A small family of sets larger than 3t has many distinct one-element deletions.
The sets can have different sizes. -/
@[expose] def CodeShadow : Prop :=
  ∀ m t l : ℕ, 1 ≤ l → l ≤ t → ∀ B : Finset (Finset (Fin m)),
    B.card * l ^ l < t ^ l → (∀ S ∈ B, 3 * t < S.card) →
    B.card * t ≤ l * (codeFaces m B).card

end PolynomialSums
