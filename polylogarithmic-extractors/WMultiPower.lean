module

public import WalshRank

import WMultiFold
import WMultiJensen
import WWord

/-! # Two powers and a Walsh matrix on the sums -/

public section
noncomputable section
open Classical

namespace WalshRank.Product

private theorem prod_le {U : Type} {p : ℕ} (u : U → ℝ) (hu : ∀ x, |u x| ≤ 1)
    (X : Fin p → U) : |∏ i, u (X i) ^ p| ≤ 1 := by
  rw [Finset.abs_prod]
  refine Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun i _ => ?_
  rw [abs_pow]
  exact pow_le_one₀ (abs_nonneg _) (hu _)

private theorem prod_grid {n p : ℕ} (a b : Fin p → Word n) (u v : Fin p → ℝ)
    (F : Fin p → Fin p → ℝ) :
    (∏ i, ∏ j, u i * v j * F i j * walsh (a i) (b j)) =
      (∏ i, u i ^ p) * (∏ j, v j ^ p) * (∏ i, ∏ j, F i j) * walsh (∑ i, a i) (∑ j, b j) := by
  simp only [Finset.prod_mul_distrib, walsh_grid, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, Finset.prod_pow]

/-- Two convexity steps followed by selection of representatives in each variable. -/
theorem grid_compress {n p : ℕ} {U V : Type} [Fintype U] [Fintype V]
    (μ : U → ℝ) (ν : V → ℝ) (a : U → Word n) (b : V → Word n)
    (D E : ℝ) (F : U → V → ℝ) (u : U → ℝ) (v : V → ℝ)
    (hp : 1 ≤ p) (hev : Even p)
    (hμ : ∀ x, 0 ≤ μ x) (hm : (∑ x, μ x) = 1) (hν : ∀ y, 0 ≤ ν y) (hn : (∑ y, ν y) = 1)
    (hd : 0 < D) (he : 0 < E) (ha : SumBound p μ a D) (hb : SumBound p ν b E)
    (hu : ∀ x, |u x| ≤ 1) (hv : ∀ y, |v y| ≤ 1) :
    ∃ (s : Word n → Fin p → U) (t : Word n → Fin p → V) (c d : Word n → ℝ),
      (∀ z, |c z| ≤ 1) ∧ (∀ w, |d w| ≤ 1) ∧
      |∑ x, ∑ y, μ x * ν y * u x * v y * F x y * walsh (a x) (b y)| ^ (p^2) ≤
        D * E * corr (fun z w => c z * d w * ∏ i, ∏ j, F (s z i) (t w j)) := by
  have : Nonempty U := by
    by_contra! h
    simp at hm
  have : Nonempty V := by
    by_contra! h
    simp at hn
  obtain ⟨s, t, c, d, hc, ht, hf⟩ := fold_labels
    (fun X : Fin p → U => ∏ i, μ (X i)) (fun Y : Fin p → V => ∏ j, ν (Y j))
    (fun X => ∑ i, a (X i)) (fun Y => ∑ j, b (Y j)) D E
    (fun X Y => ∏ i, ∏ j, F (X i) (Y j))
    (fun X => ∏ i, u (X i) ^ p) (fun Y => ∏ j, v (Y j) ^ p)
    (fun _ => Finset.prod_nonneg fun _ _ => hμ _) (fun _ => Finset.prod_nonneg fun _ _ => hν _)
    hd he ha hb (prod_le u hu) (prod_le v hv)
  refine ⟨s, t, c, d, hc, ht, ?_⟩
  rw [← hf]
  have hpw := grid_power hp hev μ ν hμ hm hν hn
    (fun x y => u x * v y * F x y * walsh (a x) (b y))
  refine le_trans (le_of_eq ?_) (hpw.trans (le_of_eq ?_))
  · simp only [mul_assoc]
  · refine Finset.sum_congr rfl fun X _ => Finset.sum_congr rfl fun Y _ => ?_
    rw [prod_grid (fun i => a (X i)) (fun j => b (Y j))
      (fun i => u (X i)) (fun j => v (Y j)) (fun i j => F (X i) (Y j))]

end WalshRank.Product
