module

public import PolynomialSums

/-! Coordinate projections, linear forms and ranks of products over the binary field. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

/-- For fixed `d ≥ 2`, disjoint coordinate groups retain at least `k / B` bits of
min-entropy each under the uniform law on the same set of at least half the words. -/
@[expose] def GroupSampling (d : ℕ) : Prop :=
  ∃ K B : ℕ, 0 < K ∧ 0 < B ∧ 100 * (d - 2) ≤ B ∧
    ∀ a k : ℕ, K ≤ k → k ≤ a → a ≤ k ^ d → ∀ S : Finset (V a), S.card = 2 ^ k →
      ∃ (S₀ : Finset (V a)) (G : Fin (d - 2) → Finset (Fin a)),
        S₀ ⊆ S ∧ 2 ^ (k - 1) ≤ S₀.card ∧
        (Pairwise fun i j => Disjoint (G i) (G j)) ∧
        300 * (Finset.univ.biUnion G).card ≤ a ∧
        ∀ i, ∀ y : V a,
          (S₀.filter fun x => ∀ p ∈ G i, x p = y p).card * 2 ^ (k / B) ≤ S₀.card

/-- The simultaneous values of the `h` linear forms in one block. -/
@[expose] def blockValues {a h : ℕ} (f : Fin h → V a) (x : V a) : V h :=
  fun b => ∑ p, f b p * x p

/-- Suppose each pattern of `v` on `A` occurs on at most a `1 / R` fraction of `S`.
Some list of `h` forms on `A` has every squared relative frequency at most
`1 / R + 1 / 2^h`. For `R = 16` and `h = 1`, each side contains at least a quarter of `S`. -/
@[expose] def LinearHash : Prop :=
  ∀ (a b h R : ℕ) (S : Finset (V a)) (v : V a → V b) (A : Finset (Fin b)), 0 < R →
    (∀ y : V b, (S.filter fun x => ∀ p ∈ A, v x p = y p).card * R ≤ S.card) →
    ∃ f : Fin h → V b, (∀ i, ∀ p ∉ A, f i p = 0) ∧
      ∀ z : V h, (S.filter fun x => blockValues f (v x) = z).card ^ 2 * R * 2 ^ h ≤
        S.card ^ 2 * (R + 2 ^ h)

/-- If each block has small enough fibers for `r * n` successive quarter cuts,
the products have rank at least `n ^ r`. The blocks need not have disjoint supports. -/
@[expose] def BlockCuts : Prop :=
  ∀ (a r h n : ℕ) (u : Forms a r h) (T : Finset (V a)), T.Nonempty →
    (∀ i, ∀ z : V h,
      (T.filter fun x => blockValues (u i) x = z).card * 2 ^ (2 * (r * n) + 2) ≤ T.card) →
    n ^ r ≤ spanDim (products u '' (T : Set (V a)))

/-- Assume `T` has at least `2 ^ (2 * (j * n) + 2)` points. If every subset of
relative size at least `1 / 4^(j * n)` has rank at least `b` in degree `e`,
then `T` has rank at least `n ^ j * b` in degree `e + j`. -/
@[expose] def EvaluationCuts : Prop :=
  ∀ (a e j n b : ℕ) (T : Finset (V a)), 2 ^ (2 * (j * n) + 2) ≤ T.card →
    (∀ U ⊆ T, T.card ≤ 2 ^ (2 * (j * n)) * U.card →
      b ≤ spanDim (values e '' (U : Set (V a)))) →
    n ^ j * b ≤ spanDim (values (e + j) '' (T : Set (V a)))

end PolynomialSums
