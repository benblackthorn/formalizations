module

public import PolynomialSums

/-! A finite concentration bound for independent signs. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

/-- Independent signs. The threshold uses the full budget N even after discards. -/
@[expose] def SignTail : Prop :=
  ∀ (I : Type) [Fintype I] (N b q : ℕ), Fintype.card I ≤ N →
    (q + 1) * 2 ^ (2 * b + 4) ≤ N → ∀ σ : I → F,
      Rare (fun x : I → F => (N : ℝ) / 2 ^ b < |∑ i, bitSign (σ i + x i)|) q

end PolynomialSums
