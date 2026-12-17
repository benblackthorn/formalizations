module

public import PSGridSampleData
import Mathlib.Algebra.BigOperators.Field

/-! Selection of rows and columns of an independent grid with large signed mean. -/

public section
noncomputable section
open Classical
namespace PolynomialSums

private theorem spread_card {n p L : ℕ} {A : Finset (V n)}
    (hA : GridSpread p L A) (hp : 1 ≤ p) : 2 ^ L < A.card := by
  have small (U : Finset (V n)) (hU : U.card ≤ 1) : spanDim (U : Set (V n)) ≤ p :=
    (finrank_span_finset_le_card (R := F) U).trans (hU.trans hp)
  have pos : 0 < A.card := by
    simpa using hA ∅ (Finset.empty_subset A) (small ∅ (by simp))
  obtain ⟨x, hx⟩ := Finset.card_pos.mp pos
  simpa using hA {x} (Finset.singleton_subset_iff.mpr hx) (small {x} (by simp))

private theorem abs_gridMean_le_one {ι : Type} {S : Finset ι} {g : ι → ℝ}
    (hg : ∀ x ∈ S, |g x| ≤ 1) : |gridMean S g| ≤ 1 := by
  have hcard : 0 ≤ (S.card : ℝ) := Nat.cast_nonneg _
  rw [gridMean, abs_div, abs_of_nonneg hcard]
  apply div_le_one_of_le₀ _ hcard
  simpa using (Finset.abs_sum_le_sum_abs g S).trans (Finset.sum_le_sum hg)

private theorem gridMean_comm {ι κ : Type} (S : Finset ι) (T : Finset κ) (g : ι → κ → ℝ) :
    gridMean S (fun x => gridMean T (g x)) =
      gridMean T (fun y => gridMean S (fun x => g x y)) := by
  simp only [gridMean, ← Finset.sum_div, div_div]
  rw [Finset.sum_comm, mul_comm]

private theorem gridMean_cells {ι κ : Type} [Fintype ι] [Fintype κ] (g : ι × κ → ℝ) :
    gridMean Finset.univ g =
      gridMean Finset.univ (fun y : κ => gridMean Finset.univ (fun x : ι => g (x, y))) := by
  simp only [gridMean, ← Finset.sum_div, div_div, Finset.card_univ, Fintype.card_prod,
    Nat.cast_mul, Fintype.sum_prod_type_right]

private def listIndex (i m r : ℕ) : Fin (r * m ^ i) ≃ ((Fin i → Fin m) × Fin r) :=
  (Fintype.equivFinOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_fin, mul_comm])).symm

private theorem gridMean_reindex {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (g : κ → ℝ) : gridMean Finset.univ (g ∘ e) = gridMean Finset.univ g := by
  simp only [gridMean, Function.comp_apply, e.sum_comp, Finset.card_univ, Fintype.card_congr e]

private theorem gridIndependent_reindex {n D : ℕ} {ι κ ι' κ' : Type}
    {X : ι → V n} {Y : κ → V n} (e : ι' ≃ ι) (f : κ' ≃ κ) (h : GridIndependent D X Y) :
    GridIndependent D (X ∘ e) (Y ∘ f) := by
  intro g
  obtain ⟨P, hP⟩ := h (fun z => g (e.symm z.1, f.symm z.2))
  refine ⟨P, ?_⟩
  funext z
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using congrFun hP (e z.1, f z.2)

private theorem score_after_selection {e : ℕ} {a b c : ℝ}
    (hlarge : 4 / (2 : ℝ) ^ e < a) (hrow : a - 1 / (2 : ℝ) ^ e ≤ b)
    (hcol : b - 1 / (2 : ℝ) ^ e ≤ c) : 1 / (2 : ℝ) ^ e < c := by
  apply lt_of_lt_of_le _ hcol
  rw [lt_sub_iff_add_lt]
  apply lt_of_lt_of_le _ hrow
  rw [lt_sub_iff_add_lt, ← add_div, ← add_div]
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (by norm_num) (pow_nonneg zero_le_two _))
    hlarge

/-- Select rows against the whole second set, then columns against the selected rows.
Each selection costs at most 2⁻ᵉ in the signed mean. -/
theorem grid_sample : GridProjection → GridSelect → GridInterpolate → GridSample := by
  intro projectLabels selectGroups interpolate n d i j m r s p q L e
    hij hm hr hs hrp hrsq budget A B T hA hB hT hlarge
  let : NeZero m := ⟨Nat.ne_of_gt hm⟩
  rw [← hij, Nat.mul_assoc 2 (i + j) m] at budget
  have base : 2 ^ (2 * ((i + j) * m) + 2 * e + 12) ≤ 2 ^ L :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans budget
  have groups : Fintype.card (Fin i → Fin m) * 2 ^ (2 * ((i + j) * m) + 2 * e + 12) ≤
      2 ^ L := by
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans budget
  have hq : 1 ≤ q := hr.trans ((Nat.le_add_right r s).trans hrsq)
  obtain ⟨π, regularA, regularB⟩ := projectLabels n i j m e A B
    (base.trans (spread_card hA (hr.trans hrp)).le) (base.trans (spread_card hB hq).le)
  obtain ⟨α, X, hXA, hπX, hX, rowBound⟩ :=
    selectGroups (ι := Fin i → Fin m) (κ := Unit) n i j m 0 r p L e hr
      (by simpa using hrp) (by simpa only [Fintype.card_unit, one_mul] using base)
      A π (fun u => (gridOneHot u, 0)) (fun _ => Fin.elim0) (fun x => gridMean B (T x))
      hA regularA (fun _ => linearIndependent_empty_type)
      (fun x hx => abs_gridMean_le_one (hT x hx))
  have independentRows (u : Fin i → Fin m) : LinearIndependent F (X u) :=
    (hX u ()).comp Sum.inr Sum.inr_injective
  let rows := Function.uncurry X
  let columnScore (y : V n) := gridMean Finset.univ (fun z => T (rows z) y)
  have frozen : gridMean A (fun x => gridMean B (T x)) - 1 / (2 : ℝ) ^ e ≤
      gridMean B columnScore :=
    rowBound.trans_eq (gridMean_comm Finset.univ B (fun z => T (rows z)))
  obtain ⟨β, Y, hYB, hπY, hXY, columnBound⟩ :=
    selectGroups (ι := Fin j → Fin m) n i j m r s q L e hs hrsq groups
      B π (fun v => (0, gridOneHot v)) X columnScore hB regularB independentRows
      (fun y hy => abs_gridMean_le_one fun z _ => hT _ (hXA z.1 z.2) y hy)
  have independent := interpolate n d i j m r s hij π α β X Y hπX hπY (fun u v => hXY v u)
  let columns := Function.uncurry Y
  let rowIndex := listIndex i m r
  let columnIndex := listIndex j m s
  refine ⟨rows ∘ rowIndex, columns ∘ columnIndex,
    fun k => hXA (rowIndex k).1 (rowIndex k).2,
    fun l => hYB (columnIndex l).1 (columnIndex l).2,
    gridIndependent_reindex rowIndex columnIndex independent, ?_⟩
  let cell := Function.uncurry fun x y => T (rows x) (columns y)
  change 1 / (2 : ℝ) ^ e < gridMean Finset.univ (cell ∘ Equiv.prodCongr rowIndex columnIndex)
  rw [gridMean_reindex, gridMean_cells]
  exact score_after_selection hlarge frozen columnBound

end PolynomialSums
