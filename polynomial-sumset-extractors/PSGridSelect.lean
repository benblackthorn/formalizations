module

public import PSGridSampleData
import Mathlib.Algebra.Order.BigOperators.Expect

/-! Selection of independent groups in translated fibers of a regular projection. -/

public section
noncomputable section
open Classical
open scoped BigOperators
namespace PolynomialSums

variable {n i j m p L e : ℕ}

private theorem greedy_budget {K q : ℕ} (hK : 0 < K)
    (h : K * 2 ^ (2 * q + 2 * e + 12) ≤ 2 ^ L) :
    q + 1 ≤ L ∧ K * 2 ^ (e + 3) ≤ 2 ^ (L - (q + 1)) := by
  have hL : 2 * q + 2 * e + 12 ≤ L :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      ((Nat.le_mul_of_pos_left _ hK).trans h)
  refine ⟨by omega, ?_⟩
  apply Nat.le_of_mul_le_mul_right (c := 2 ^ (q + 1)) _ (Nat.pow_pos Nat.two_pos)
  rw [Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right Nat.two_pos (by omega))).trans h

variable {A : Finset (V n)} {π : V n →ₗ[F] GridLabel i j m}

private theorem fiber_size (hreg : GridRegular e A π) (z : GridLabel i j m) :
    A.card ≤ (A.filter fun x => π x = z).card * 2 ^ ((i + j) * m + 1) := by
  have hden : (2 : ℝ) ≤ 8 * 2 ^ e := by
    linarith only [one_le_pow₀ (show (1 : ℝ) ≤ 2 from one_le_two) (n := e)]
  have hsmall := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) A.card)
    zero_lt_two hden
  have h := (abs_le.mp (hreg z)).1
  suffices (A.card : ℝ) ≤ ((A.filter fun x => π x = z).card : ℝ) *
      2 ^ ((i + j) * m + 1) by exact_mod_cast this
  rw [pow_succ]
  linarith only [hsmall, h]

private theorem fiber_spread (hL : (i + j) * m + 1 ≤ L) (hA : GridSpread p L A)
    (hreg : GridRegular e A π) (z : GridLabel i j m) :
    GridSpread p (L - ((i + j) * m + 1)) (A.filter fun x => π x = z) := by
  intro U hU hdim
  have h := hA U (hU.trans (Finset.filter_subset _ _)) hdim
  apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ ((i + j) * m + 1))
  rw [Nat.mul_assoc, ← Nat.pow_add, Nat.sub_add_cancel hL]
  exact h.trans_le (fiber_size hreg z)

private theorem fiber_score {S : Finset (V n)} {g : V n → ℝ} {M N δ : ℝ}
    (hg : ∀ x ∈ S, |g x| ≤ 1) (h : |M * S.card - N| ≤ δ) :
    M * (∑ x ∈ S, g x) ≤ N * gridMean S g + δ := by
  have hmean : |𝔼 x ∈ S, g x| ≤ 1 := by
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simp
    · exact (Finset.abs_expect_le _ _).trans (Finset.expect_le hs hg)
  rw [gridMean, ← Finset.expect_eq_sum_div_card, ← Finset.card_mul_expect, ← mul_assoc,
    ← sub_le_iff_le_add', ← sub_mul]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hmean).trans h

/-- Giving each label equal weight loses at most the relative error in the fiber sizes. -/
private theorem mean_fibers (hA : 0 < A.card) (hreg : GridRegular e A π)
    {g : V n → ℝ} (hg : ∀ x ∈ A, |g x| ≤ 1) :
    gridMean A g - 1 / (8 * (2 : ℝ) ^ e) ≤
      𝔼 z, gridMean (A.filter fun x => π x = z) g := by
  let fiber := fun z => A.filter fun x => π x = z
  have hcard : (Fintype.card (GridLabel i j m) : ℝ) = 2 ^ ((i + j) * m) := by
    rw [Nat.mul_comm, pow_mul, pow_add]
    simp [GridLabel, V, F, ZMod.card]
  rw [sub_le_iff_le_add]
  apply (mul_le_mul_iff_of_pos_left (Nat.cast_pos.mpr hA : (0 : ℝ) < A.card)).mp
  calc
    _ = 𝔼 z, (2 : ℝ) ^ ((i + j) * m) * ∑ x ∈ fiber z, g x := by
      rw [gridMean, ← Finset.expect_eq_sum_div_card, Finset.card_mul_expect,
        ← Finset.mul_expect, ← hcard, Fintype.card_mul_expect]
      exact (Finset.sum_fiberwise A π g).symm
    _ ≤ 𝔼 z, ((A.card : ℝ) * gridMean (fiber z) g + A.card / (8 * (2 : ℝ) ^ e)) := by
      refine Finset.expect_le_expect fun z _ => fiber_score ?_ (hreg z)
      exact fun x hx => hg x (Finset.mem_filter.mp hx).1
    _ = _ := by
      rw [Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect,
        mul_add, ← mul_div_assoc, mul_one]

private theorem good_translation {ι G : Type} [Fintype ι] [Nonempty ι] [AddGroup G] [Fintype G]
    (f : G → ℝ) (offset : ι → G) :
    ∃ α : G, (𝔼 z, f z) ≤ 𝔼 u, f (α + offset u) := by
  have hshift (u : ι) : (𝔼 α, f (α + offset u)) = 𝔼 z, f z :=
    Fintype.expect_equiv (Equiv.addRight (offset u)) _ f fun _ => rfl
  have h : (𝔼 α, 𝔼 u, f (α + offset u)) = 𝔼 z, f z := by
    rw [Finset.expect_comm]
    simp only [hshift, Fintype.expect_const]
  obtain ⟨α, -, hα⟩ := Finset.exists_le_of_le_expect Finset.univ_nonempty h.ge
  exact ⟨α, hα⟩

private theorem list_score {ι : Type} [Fintype ι] [Nonempty ι] {r : ℕ}
    (hr : 1 ≤ r) {f : ι → ℝ} {s : ι × Fin r → ℝ} {μ : ℝ}
    (hmean : μ - 1 / (8 * (2 : ℝ) ^ e) ≤ 𝔼 u, f u)
    (h : ∀ u k, f u - 1 / (4 * (2 : ℝ) ^ e) ≤ s (u, k)) :
    μ - 1 / (2 : ℝ) ^ e ≤ gridMean Finset.univ s := by
  let : NeZero r := ⟨Nat.ne_of_gt hr⟩
  rw [gridMean, ← Finset.expect_eq_sum_div_card, ← Finset.univ_product_univ,
    Finset.expect_product]
  calc
    _ ≤ (𝔼 u, f u) - 1 / (4 * (2 : ℝ) ^ e) := by
      rw [div_mul_eq_div_div_swap] at hmean ⊢
      linarith only [hmean, one_div_nonneg.mpr (pow_nonneg (zero_le_two (α := ℝ)) e)]
    _ = 𝔼 u, (f u - 1 / (4 * (2 : ℝ) ^ e)) := by
      rw [Finset.expect_sub_distrib, Fintype.expect_const]
    _ ≤ _ := Finset.expect_le_expect fun u _ =>
      Finset.le_expect Finset.univ_nonempty fun k _ => h u k

/-- One common translation preserves the mean score up to the regularity error.
Greedy selection in its fibers gives the required independent groups. -/
theorem grid_select : GridGreedy → GridSelect := by
  intro greedy ι κ _ _ _ _ n i j m a r p L e hr hap hbudget A π offset U g hA hreg hU hg
  obtain ⟨hL, hcost⟩ := greedy_budget (Fintype.card_pos (α := κ)) hbudget
  have hpos : 0 < A.card := by
    simpa using hA ∅ (Finset.empty_subset _) (by
      rw [spanDim, Finset.coe_empty, Submodule.span_empty, finrank_bot]
      exact Nat.zero_le _)
  obtain ⟨α, hα⟩ := good_translation (fun z => gridMean (A.filter fun x => π x = z) g) offset
  choose X hX hlin hscore using fun u =>
    greedy n a r p _ e hap hcost _ U g (fiber_spread hL hA hreg (α + offset u)) hU
      (fun x hx => hg x (Finset.mem_filter.mp hx).1)
  refine ⟨α, X, fun u k => (Finset.mem_filter.mp (hX u k)).1,
    fun u k => (Finset.mem_filter.mp (hX u k)).2, hlin, ?_⟩
  exact list_score hr ((mean_fibers hpos hreg hg).trans hα) hscore

end PolynomialSums
