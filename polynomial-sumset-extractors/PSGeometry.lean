module

public import PolynomialSums

/-! Sumset decompositions of large input sets at a stopping edge. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

/-- For `1 ≤ k` and `2 * k ≤ n`, the tests in `U` determine membership in `M`,
and the tests in `W` determine the output `h` on `M`. The two spans are disjoint
and have dimensions at most `n - k` and `k`, respectively.
If `M` has at least `2 ^ (2 * k)` words, addition maps `A ×ˢ B` bijectively onto `M`
for some sets of at least `2 ^ k` words each. The output depends only on the second summand. -/
@[expose] def LargePartDecomposition : Prop :=
  ∀ n k : ℕ, 1 ≤ k → 2 * k ≤ n →
    ∀ U W : Submodule F (V n →ₗ[F] F), Disjoint U W →
    Module.finrank F U ≤ n - k → Module.finrank F W ≤ k →
    ∀ (M : Finset (V n)) (h : V n → F), 2 ^ (2 * k) ≤ M.card →
    (∀ x ∈ M, ∀ x' : V n, (∀ u ∈ U, u x = u x') → x' ∈ M) →
    (∀ x ∈ M, ∀ x' ∈ M, (∀ w ∈ W, w x = w x') → h x = h x') →
    ∃ (A B : Finset (V n)) (s : V n → F),
      2 ^ k ≤ A.card ∧ 2 ^ k ≤ B.card ∧
      M = (A ×ˢ B).image (fun p => p.1 + p.2) ∧ M.card = A.card * B.card ∧
      ∀ x ∈ A, ∀ y ∈ B, h (x + y) = s y

end PolynomialSums
