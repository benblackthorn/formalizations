module

public import PSGridScales
import PSEvalProofs
import PSGridFlat
import PSRare
import Mathlib.Algebra.BigOperators.Field

/-! From signed means on independent grids to extraction for arbitrary sources. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

variable {n d D k e t R S : ℕ}

private theorem independent_of_degree_le {X : Fin R → V n} {Y : Fin S → V n}
    (hD : d ≤ D) (h : GridIndependent d X Y) : GridIndependent D X Y := by
  intro table
  obtain ⟨f, hf⟩ := h table
  let term (s : Term n d) : Coeff n D := Pi.single ⟨s.val, s.property.trans hD⟩ 1
  refine ⟨∑ s, f s • term s, ?_⟩
  funext z
  refine Eq.trans ?_ (congrFun hf z)
  change eval _ (X z.1 + Y z.2) = eval f (X z.1 + Y z.2)
  rw [eval_sum_smul Finset.univ f term]
  simp [term, eval, Pi.single_apply]

private theorem independent_swap {X : Fin R → V n} {Y : Fin S → V n}
    (h : GridIndependent D X Y) : GridIndependent D Y X := by
  intro table
  obtain ⟨f, hf⟩ := h (fun z => table z.swap)
  refine ⟨f, ?_⟩
  funext z
  change eval f (Y z.1 + X z.2) = table z
  rw [add_comm]
  exact congrFun hf z.swap

private theorem cost_of_smaller_ranks {a b a' b' : ℕ}
    (h : GridCost n k a b R S e t) (ha : a' ≤ a) (hb : b' ≤ b) :
    GridCost n k a' b' R S e t := by
  refine le_trans (Nat.mul_le_mul_right _ ?_) h
  unfold gridBits
  gcongr

private theorem cost_swap {a b : ℕ} (h : GridCost n k a b R S e t) :
    GridCost n k b a S R e t := by
  have bits : gridBits n k b a S R = gridBits n k a b R S := by
    unfold gridBits
    ac_rfl
  unfold GridCost
  rw [bits, Nat.mul_comm S R]
  exact h

private def GridListBound (D k e t : ℕ) (T : V n → V n → ℝ) : Prop :=
  ∀ {R S : ℕ} (X : Fin R → V n) (Y : Fin S → V n), GridIndependent D X Y →
    GridCost n k (spanDim (Set.range X)) (spanDim (Set.range Y)) R S e t →
    (∑ i, ∑ j, T (X i) (Y j)) / ((R : ℝ) * S) ≤ 1 / (2 : ℝ) ^ e

private theorem list_bound_swap {T : V n → V n → ℝ} (h : GridListBound D k e t T) :
    GridListBound D k e t (flip T) := by
  intro R S X Y hind hcost
  rw [Finset.sum_comm, mul_comm (R : ℝ)]
  exact h Y X (independent_swap hind) (cost_swap hcost)

private theorem list_rank_le {A : Finset (V n)} {a : ℕ} {X : Fin R → V n}
    (hX : ∀ i, X i ∈ A) (hA : spanDim (A : Set (V n)) ≤ a) :
    spanDim (Set.range X) ≤ a := by
  have subset : Set.range X ⊆ (A : Set (V n)) := Set.range_subset_iff.mpr hX
  exact (Submodule.finrank_mono (Submodule.span_mono subset)).trans hA

private theorem terminal_of_list_bound (sample : GridSample) (hD : d + 2 ≤ D)
    {T : V n → V n → ℝ} (hT : ∀ x y, |T x y| ≤ 1) (bound : GridListBound D k e t T) :
    GridTerminal d k e t T := by
  intro a b u v L _ _ fits A B hA hB spreadA spreadB
  obtain ⟨m, i, j, r, s, hm, hij, hr, hs, hu, hv, hL, cost⟩ := fits
  apply le_of_not_gt
  intro large
  have nested : 4 / (2 : ℝ) ^ e < gridMean A (fun x => gridMean B (T x)) := by
    unfold gridMean
    rw [← Finset.sum_div, ← div_mul_eq_div_div_swap]
    exact large
  obtain ⟨X, Y, hX, hY, hind, score⟩ :=
    sample n d i j m r s u v L e hij hm hr hs hu hv hL A B T spreadA spreadB
      (fun x _ y _ => hT x y) nested
  have cap : spanDim (Set.range Y) ≤ s * m ^ j :=
    (finrank_range_le_card (R := F) Y).trans (Fintype.card_fin _).le
  have actual := cost_of_smaller_ranks cost (list_rank_le hX hA)
    (le_min (list_rank_le hY hB) cap)
  rw [gridMean, Fintype.sum_prod_type, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Nat.cast_mul] at score
  exact not_lt_of_ge (bound X Y (independent_of_degree_le hD hind) actual) score

/-- Excluding large signed means on independent grids gives the flat-source bound
for every choice of the bilinear form, the two vector maps and the separate signs. -/
theorem grid_reduction : GridPropagation → GridSample → GridReduction := by
  intro propagate sample d D n k r e t hD scales g f good U W A B hA hB L row col
  let T (x y : V n) :=
    bitSign (eval f (x + y) + (g x y + U x ⬝ᵥ W y) + L x y + row x + col y)
  have hT (x y : V n) : |T x y| ≤ 1 := by
    unfold T bitSign
    split <;> simp
  have bound : GridListBound D r e t T := by
    intro R S X Y hind cost
    apply le_of_not_gt
    intro large
    exact good ⟨R, S, X, Y, L, U ∘ X, W ∘ Y, row ∘ X, col ∘ Y, hind, cost, large⟩
  have rows := terminal_of_list_bound sample hD hT bound
  have cols := terminal_of_list_bound sample hD (fun x y => hT y x) (list_bound_swap bound)
  exact propagate d n k r e t scales T hT rows cols A B hA.ge hB.ge

private theorem scale_budget {c b x w p : ℕ} (hc : c ≤ 6) (hp : 1 ≤ p)
    (h : 2 ^ (c * b) * x ≤ w ^ p) :
    2 ^ (c * (b + 5)) * x ≤ (2 ^ 30 * w) ^ p := by
  rw [Nat.mul_add, pow_add, Nat.mul_comm (2 ^ (c * b)), Nat.mul_assoc, mul_pow, ← pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) h

/-- A single enlargement of the width pays for the five extra bits of accuracy
in all three size estimates, uniformly in the interpolation degree. -/
theorem grid_extraction_of_tests :
    GridArithmetic → GridReduction → GridFlatTransfer → GridCount → GridExtraction := by
  rintro ⟨C, hC, arithmetic⟩ reduce transfer count
  refine ⟨C * 2 ^ 30, Nat.mul_pos hC (by decide), ?_⟩
  intro j D n k b t w s hj hD hk hkn _ hw hs size ambient rank tail g
  have degree : j - 2 + 2 = j := by omega
  have scales : GridScales (j - 2) n k (2 * s * k) (b + 5) t := by
    apply arithmetic (j - 2) n k (b + 5) t (2 ^ 30 * w) s (by omega) hk hkn
      (Nat.mul_pos (by decide) hw) hs
    · rw [degree, ← Nat.mul_assoc, Nat.mul_right_comm C j]
      exact size
    · rw [show j - 2 + 1 = j - 1 by omega]
      exact scale_budget (by decide) (by omega) ambient
    · exact scale_budget (by decide) (by omega) rank
    · rw [degree]
      exact scale_budget (by decide) (by omega) tail
  refine rare_of_imp (count n D (2 * s * k) (b + 5) t (hk.trans hkn) g) ?_ le_rfl
  intro f fail
  by_contra good
  apply fail
  intro U W
  have bias := transfer n D k b hkn _ f
    (reduce (j - 2) D n k (2 * s * k) (b + 5) t (degree.le.trans hD) scales g f good U W)
  exact ⟨bias, grid_agreement_of_bias bias⟩

end PolynomialSums
