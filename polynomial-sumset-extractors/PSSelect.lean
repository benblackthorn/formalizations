module

public import PolynomialSums

/-! Selection of ordered lists before restriction to the initial coordinates. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

/-- An ordered list in S with independent degree d evaluations on all coordinates.
The products of the prescribed blocks satisfy the small-rank condition on every sublist. -/
@[expose] def FullList {a h L : ℕ} (d k q : ℕ) (S : Finset (V a))
    (u : Forms a (d - 2) h) (X : Fin L → V a) : Prop :=
  (∀ i, X i ∈ S) ∧ LinearIndependent F (fun i => values d (X i)) ∧
    Thin k q (fun i => products u (X i))

/-- Suppose S has at least 2B points and every B points have evaluation rank at least L.
Suppose also that every R points have product rank above the cutoff in `Thin`.
For positive L and R with 3 L² R ≤ B, at least B^L / 2 ordered lists qualify. -/
@[expose] def FullListCount (d : ℕ) : Prop :=
  ∀ a k q h L B R : ℕ, 1 ≤ L → 1 ≤ R → 3 * L ^ 2 * R ≤ B →
    ∀ (S : Finset (V a)) (u : Forms a (d - 2) h), 2 * B ≤ S.card →
    (∀ T ⊆ S, B ≤ T.card → L ≤ spanDim (values d '' (T : Set (V a)))) →
    (∀ T ⊆ S, R ≤ T.card → 400 * q < k * spanDim (products u '' (T : Set (V a)))) →
    B ^ L ≤ 2 * Nat.card {X : Fin L → V a // FullList d k q S u X}

/-- For degree d at least two, the length can be any fixed positive multiple of a × q.
The constants M and K may depend on that multiple and d. One choice of forms and
support works for all the counted lists in each spread set. -/
@[expose] def LongSelection (d : ℕ) : Prop :=
  ∀ c : ℕ, 0 < c → ∃ M K : ℕ, 0 < M ∧ 2 ≤ K ∧
    ∀ a k q : ℕ, K ≤ k → k ≤ a → a ≤ k ^ d → 1 ≤ q → M * q ≤ k ^ (d - 1) →
    ∀ S : Finset (V a), S.card = 2 ^ k → Spread k S →
    ∃ (h : ℕ) (u : Forms a (d - 2) h) (A : Finset (Fin a)),
      100 * ((d - 2) * h) ≤ k ∧ DisjointBlocks u ∧ 300 * A.card ≤ a ∧
      (∀ i b p, p ∉ A → u i b p = 0) ∧
      2 ^ ((k - 2) * (c * (a * q))) ≤
        2 * Nat.card {X : Fin (c * (a * q)) → V a // FullList d k q S u X}

end PolynomialSums
