module

public import WalshRank

/-! # Reindexing the predictor at selected rows and columns preserves its rank bound -/

public section
noncomputable section
open Classical

namespace WalshRank.Product

private theorem prank_reindex {n r : ℕ} {ε : ℝ} {U V : Type} [Finite V]
    {F : U → V → ℝ} (hf : PRankOn F r ε) (s : Word n → U) (t : Word n → V) :
    PRank (fun z w => F (s z) (t w)) r ε := by
  obtain ⟨Ω, inst, q, M, hq, hsum, hrank, herr⟩ := hf
  exact ⟨Ω, inst, q, fun ω => (M ω).submatrix s t, hq, hsum,
    fun ω => ((M ω).rank_submatrix_le s t).trans (hrank ω), fun z w => herr (s z) (t w)⟩

/-- A grid of selected entries keeps the product's sign and pointwise rank bound. -/
theorem grid_lift {n p r : ℕ} {U V : Type} [Finite V]
    (F : U → V → ℝ) (hsg : ∀ x y, F x y = 1 ∨ F x y = -1)
    (hr : 1 ≤ r) (hf : PRankOn F r (1/3)) (h : ProductRank)
    (s : Word n → Fin p → U) (t : Word n → Fin p → V) :
    IsSign (fun z w => ∏ i, ∏ j, F (s z i) (t w j)) ∧
    ∀ k : ℕ, PRank (fun z w => ∏ i, ∏ j, F (s z i) (t w j))
      ((2 * r) ^ (66 * (2 * p^2 + k))) ((2 : ℝ)^k)⁻¹ := by
  let f (a : Fin p × Fin p) : Table n := fun z w => F (s z a.1) (t w a.2)
  have hsign (a : Fin p × Fin p) : IsSign (f a) := fun z w => hsg (s z a.1) (t w a.2)
  have hfactor (a : Fin p × Fin p) : PRank (f a) r (1/3) :=
    prank_reindex hf (fun z => s z a.1) (fun w => t w a.2)
  have habs (x : U) (y : V) : |F x y| = 1 := by
    rcases hsg x y with hs | hs <;> simp [hs]
  constructor
  · intro z w
    apply eq_or_eq_neg_of_abs_eq
    simp only [Finset.abs_prod, habs, Finset.prod_const_one]
  · intro k
    have hcard : Fintype.card (Fin p × Fin p) = p ^ 2 := by simp [pow_two]
    simpa only [Fintype.prod_prod_type, f, hcard] using
      h n r k (Fin p × Fin p) f hr hsign hfactor

end WalshRank.Product
