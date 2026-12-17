module

public import PSGridScales
import PSPrefixIndependent

/-! Propagation of signed rectangle bounds through the grid scales. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {n : ℕ}

private theorem grid_span_le (A : Finset (V n)) : spanDim (A : Set (V n)) ≤ n := by
  have h := (Submodule.span F (A : Set (V n))).finrank_le
  rwa [Module.finrank_pi, Fintype.card_fin] at h

private theorem grid_span_gt {u r : ℕ} (A : Finset (V n))
    (hur : u < r) (hA : 2 ^ r ≤ A.card) : u < spanDim (A : Set (V n)) := by
  have hsize : 2 ^ u < A.card :=
    (Nat.pow_lt_pow_right (by decide : 1 < 2) hur).trans_le hA
  obtain ⟨X, hX, hind⟩ := exists_independent_of_card_gt_pow (h := u + 1) A hsize
  have hsub : Set.range X ⊆ (A : Set (V n)) := Set.range_subset_iff.mpr hX
  calc
    u < u + 1 := Nat.lt_succ_self _
    _ = spanDim (Set.range X) := by rw [spanDim, finrank_span_eq_card hind, Fintype.card_fin]
    _ ≤ spanDim (A : Set (V n)) := Submodule.finrank_mono (Submodule.span_mono hsub)

private theorem size_after_loss {r s L p a b : ℕ} (hrs : r + L ≤ s) (hp : p ≤ 2 ^ L)
    (ha : 2 ^ s ≤ a) (hb : a ≤ b * p) : 2 ^ r ≤ b := by
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2 ^ L)
  rw [← pow_add]
  exact (Nat.pow_le_pow_right (by decide) hrs).trans (ha.trans
    (hb.trans (Nat.mul_le_mul_left _ hp)))

private theorem subset_of_not_spread {u L r : ℕ} {A : Finset (V n)}
    (hA : 2 ^ (r + L) ≤ A.card) (h : ¬ GridSpread u L A) :
    ∃ U ⊆ A, spanDim (U : Set (V n)) ≤ u ∧ 2 ^ r ≤ U.card := by
  unfold GridSpread at h
  push Not at h
  obtain ⟨U, hU, hdim, hsize⟩ := h
  exact ⟨U, hU, hdim, size_after_loss (L := L) le_rfl le_rfl hA hsize⟩

private theorem grid_nonempty {r : ℕ} {A : Finset (V n)} (h : 2 ^ r ≤ A.card) :
    A.Nonempty :=
  Finset.card_pos.mp (lt_of_lt_of_le (by positivity) h)

/-- If the rows are spread and every column restriction has large mean, the two
terminal tests force a large column subset of span dimension at most `u`. -/
private theorem column_restriction {d k e t u w L r : ℕ} {T : V n → V n → ℝ}
    (level : GridLevel d n k e t u w L) (terminal : GridTerminal d k e t T)
    {A B : Finset (V n)} (hdim : spanDim (A : Set (V n)) ≤ w) (hs : GridSpread u L A)
    (hB : 2 ^ (r + L + L) ≤ B.card)
    (high : ∀ W ⊆ B, W.Nonempty → 4 / (2 : ℝ) ^ e < gridPairMean T A W) :
    ∃ W ⊆ B, spanDim (W : Set (V n)) ≤ u ∧ 2 ^ r ≤ W.card := by
  obtain ⟨v, hv, balanced, unbalanced⟩ := level
  have hA := le_min (grid_span_le A) hdim
  have hcap : ¬ GridSpread v L B := by
    intro spread
    have hvn : v < n := lt_of_not_ge fun hnv =>
      (spread B (Finset.Subset.refl _) ((grid_span_le B).trans hnv)).not_ge
        (Nat.le_mul_of_pos_right _ (by positivity))
    exact (high B (Finset.Subset.refl _) (grid_nonempty hB)).not_ge
      (terminal _ _ _ _ _ (min_le_left _ _) le_rfl (unbalanced hvn) A B hA
        (grid_span_le B) hs spread)
  obtain ⟨W, hWB, hdimW, hW⟩ := subset_of_not_spread hB hcap
  have hdrop : ¬ GridSpread u L W := fun spread =>
    (high W hWB (grid_nonempty hW)).not_ge
      (terminal _ _ _ _ _ (min_le_left _ _) hv balanced A W hA hdimW hs spread)
  obtain ⟨U, hUW, hdimU, hU⟩ := subset_of_not_spread hW hdrop
  exact ⟨U, hUW.trans hWB, hdimU, hU⟩

private theorem grid_mean_flip (T : V n → V n → ℝ) (A B : Finset (V n)) :
    gridPairMean (flip T) B A = gridPairMean T A B := by
  rw [gridPairMean, gridPairMean, Finset.sum_comm, mul_comm]
  rfl

private theorem top_bound {top : ℕ} (htop : top < n) (e : ℕ) :
    5 / (2 : ℝ) ^ e + 2 * ((top + 1 : ℕ) : ℝ) / (↑(4 * n * 2 ^ e : ℕ) : ℝ) ≤
      8 / (2 : ℝ) ^ e := by
  have hn : 0 < n := Nat.zero_lt_of_lt htop
  have hz : ((top + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show top + 1 ≤ n from htop)
  have h : 2 * ((top + 1 : ℕ) : ℝ) / (4 * n) ≤ 1 :=
    (div_le_one (by positivity)).mpr (mul_le_mul (by norm_num) hz (by positivity) (by positivity))
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat,
    div_mul_eq_div_div, ← add_div]
  exact div_le_div_of_nonneg_right ((add_le_add le_rfl h).trans (by norm_num)) (by positivity)

/-- Terminal bounds in both orientations control every large rectangle by descent
on the dimension cutoff of its first side. -/
theorem grid_propagation : GridSelection → GridPropagation := by
  intro select d n k r e t scales
  obtain ⟨top, u, K, htop, hu, hu₀, hK₀, hK, levels⟩ := scales
  have hn : 0 < n := Nat.zero_lt_of_lt htop
  let p := 4 * n * 2 ^ e
  have hp : 0 < p := by unfold p; positivity
  let bound (z : ℕ) := 5 / (2 : ℝ) ^ e + 2 * (z : ℝ) / p
  have propagate (z : ℕ) (hz : z ≤ top + 1) :
      ∀ T : V n → V n → ℝ, (∀ x y, |T x y| ≤ 1) →
        GridTerminal d r e t T → GridTerminal d r e t (flip T) →
        ∀ A B : Finset (V n), spanDim (A : Set (V n)) ≤ u z →
          2 ^ K z ≤ A.card → 2 ^ K z ≤ B.card → gridPairMean T A B ≤ bound z := by
    induction z with
    | zero =>
      intro T _ _ _ A B hdim hA _
      exact ((grid_span_gt A (hu₀.trans_lt hK₀) hA).not_ge hdim).elim
    | succ z ih =>
      intro T hT terminal flipped A₀ B₀ hdim hA₀ hB₀
      have hzt := Nat.le_of_succ_le_succ hz
      specialize ih (hzt.trans (Nat.le_succ _))
      obtain ⟨L, hpL, hstep, level⟩ := levels z hzt
      let τ := bound z + 1 / (p : ℝ)
      have hτ : bound z < τ := lt_add_of_pos_right _ (by positivity)
      have hgap : τ + 1 / (p : ℝ) = bound (z + 1) := by
        dsimp only [τ, bound]
        rw [add_assoc, ← add_div, one_add_one_eq_two, add_assoc, ← add_div,
          Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      have hterminal : 4 / (2 : ℝ) ^ e < τ := by
        apply lt_of_le_of_lt _ hτ
        exact (div_le_div_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 5) (by positivity)).trans
          (le_add_of_nonneg_right (by positivity))
      by_contra! hlarge
      obtain ⟨A, hsub, B, _, ha, hb, rows, cols⟩ :=
        select n p T A₀ B₀ τ hp (le_trans (by positivity) hterminal.le) hT
          (hgap.le.trans hlarge.le)
      by_cases hs : GridSpread (u z) L A
      case neg =>
        have hA : 2 ^ (K z + L) ≤ A.card := size_after_loss (by omega) hpL hA₀ ha
        have hB : 2 ^ K z ≤ B.card := size_after_loss (by omega) hpL hB₀ hb
        obtain ⟨U, hUA, hdimU, hU⟩ := subset_of_not_spread hA hs
        exact (hτ.trans_le (rows U hUA (grid_nonempty hU))).not_ge
          (ih T hT terminal flipped U B hdimU hU hB)
      have hA : 2 ^ K z ≤ A.card := size_after_loss (by omega) hpL hA₀ ha
      have hB : 2 ^ (K z + L + L) ≤ B.card := size_after_loss (by omega) hpL hB₀ hb
      have hdimA : spanDim (A : Set (V n)) ≤ u (z + 1) :=
        (Submodule.finrank_mono (Submodule.span_mono (Finset.coe_subset.mpr hsub))).trans hdim
      obtain ⟨W, hWB, hdimW, hW⟩ := column_restriction level terminal hdimA hs hB
        (fun W hWB hW => hterminal.trans_le (cols W hWB hW))
      have hrec := ih (flip T) (fun x y => hT y x) flipped terminal W A hdimW hW hA
      rw [grid_mean_flip] at hrec
      exact (hτ.trans_le (cols W hWB (grid_nonempty hW))).not_ge hrec
  intro T hT terminal flipped A B hA hB
  have hsize := Nat.pow_le_pow_right (by decide : 0 < 2) hK
  exact (propagate (top + 1) le_rfl T hT terminal flipped A B ((grid_span_le A).trans hu)
    (hsize.trans hA) (hsize.trans hB)).trans (top_bound htop e)

end PolynomialSums
