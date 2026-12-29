module

public import Cyc22ZeroRepeatCenteredLeadingRatios
public import Cyc22ZeroRepeatSortedImages
public import Cyc22ZeroRepeatActualSelectedMinor

public section

set_option autoImplicit false

namespace RF.CyclicRootRoles.At22.ZeroRepeat

open Matrix Polynomial
open scoped BigOperators

private noncomputable def subsetTerm (z L : Fin 5 → F) (s : Finset (Fin 9)) : F :=
  if h : s.card = 5 then centeredTupleValue z L (fun i => (s.orderEmbOfFin h i).val) else 0

private theorem selected_coeff (z L : Fin 5 → F) (d : ℕ) (s : ↥exponentImages) :
    (((rowPowers z).submatrix id (sortedImageEmbedding s)).det *
      ((columnPowers L).submatrix (sortedImageEmbedding s) id).det).coeff d =
      if subsetDegree s.val = d then subsetTerm z L s.val else 0 := by
  classical
  have hc := exponentImage_card s
  rw [actual_selected_minor_term, sortedImageEmbedding_eq s hc]
  change (X^(∑ i, (s.val.orderEmbOfFin hc i).val) *
    C ((selectedNodeMinor z (s.val.orderEmbOfFin hc).toEmbedding).det *
      (exponentFactorialWeight (s.val.orderEmbOfFin hc).toEmbedding *
        (selectedNodeMinor L (s.val.orderEmbOfFin hc).toEmbedding).det))).coeff d = _
  rw [sorted_tuple_degree, mul_comm, coeff_C_mul, coeff_X_pow, subsetTerm, dite_eq_left hc]
  by_cases hd : subsetDegree s.val = d
  · rw [ite_eq_left hd, ite_eq_left hd.symm, mul_one]
    rw [mul_comm (exponentFactorialWeight _), ← mul_assoc]
    rfl
  · rw [ite_eq_right hd, ite_eq_right (Ne.symm hd), mul_zero]

private theorem det_coeff_subsets (z L : Fin 5 → F) (d : ℕ) :
    ((exp8 z L).det).coeff d =
      ∑ s ∈ (((Finset.univ : Finset (Fin 9)).powersetCard 5).filter
        fun s => subsetDegree s = d), subsetTerm z L s := by
  classical
  rw [exp8_factor, rectangular_det_by_sorted_images, finsetSum_coeff]
  calc
    _ = ∑ s : ↥exponentImages, if subsetDegree s.val = d then subsetTerm z L s.val else 0 :=
      Finset.sum_congr rfl (fun s _ => selected_coeff z L d s)
    _ = ∑ s ∈ exponentImages, if subsetDegree s = d then subsetTerm z L s else 0 :=
      Finset.sum_coe_sort exponentImages
        (fun s => if subsetDegree s = d then subsetTerm z L s else 0)
    _ = _ := by rw [exponentImages, Finset.sum_filter]

private theorem restrict_through14 (d : ℕ) (hd : d ≤ 14) :
    (((Finset.univ : Finset (Fin 9)).powersetCard 5).filter fun s => subsetDegree s = d) =
      exponentSubsetsThrough14.filter (fun s => subsetDegree s = d) := by
  rw [← exponent_subsets_through14]
  ext s
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hs,e⟩
    exact ⟨⟨hs, by rw [e]; exact hd⟩,e⟩
  · rintro ⟨⟨hs,_⟩,e⟩
    exact ⟨hs,e⟩

/-- Only the four literal tuples from the fixed twelve-subset gate can reach
degrees 10–12. This is coefficient extraction on the real determinant,
not an assumed expansion. -/
theorem centered_actual_coeff_10_11_12 (z L : Fin 5 → F)
    (hz : ∑ j, z j = 0) (hL : ∑ j, L j = 0) :
    ((exp8 z L).det).coeff 10 = centeredLeading z L ∧
    ((exp8 z L).det).coeff 11 = 0 ∧
    ((exp8 z L).det).coeff 12 = centeredLeading z L * centeredE2 z * centeredE2 L := by
  let s₀ : Finset (Fin 9) := {0,1,2,3,4}
  let s₁ : Finset (Fin 9) := {0,1,2,3,5}
  let s₂ : Finset (Fin 9) := {0,1,2,3,6}
  let s₃ : Finset (Fin 9) := {0,1,2,4,5}
  have cs₀ : s₀.card = 5 := by decide
  have cs₁ : s₁.card = 5 := by decide
  have cs₂ : s₂.card = 5 := by decide
  have cs₃ : s₃.card = 5 := by decide
  have e₀ : (fun i => (s₀.orderEmbOfFin cs₀ i).val) = (![0,1,2,3,4] : Fin 5 → ℕ) := by
    let g : Fin 5 → Fin 9 := ![0,1,2,3,4]
    have hg : g = s₀.orderEmbOfFin cs₀ :=
      Finset.orderEmbOfFin_unique cs₀ (by intro j; fin_cases j <;> decide +kernel)
        (by intro a b; fin_cases a <;> fin_cases b <;> decide +kernel)
    funext i
    rw [← congrFun hg i]
    fin_cases i <;> rfl
  have e₁ : (fun i => (s₁.orderEmbOfFin cs₁ i).val) = (![0,1,2,3,5] : Fin 5 → ℕ) := by
    let g : Fin 5 → Fin 9 := ![0,1,2,3,5]
    have hg : g = s₁.orderEmbOfFin cs₁ :=
      Finset.orderEmbOfFin_unique cs₁ (by intro j; fin_cases j <;> decide +kernel)
        (by intro a b; fin_cases a <;> fin_cases b <;> decide +kernel)
    funext i
    rw [← congrFun hg i]
    fin_cases i <;> rfl
  have e₂ : (fun i => (s₂.orderEmbOfFin cs₂ i).val) = (![0,1,2,3,6] : Fin 5 → ℕ) := by
    let g : Fin 5 → Fin 9 := ![0,1,2,3,6]
    have hg : g = s₂.orderEmbOfFin cs₂ :=
      Finset.orderEmbOfFin_unique cs₂ (by intro j; fin_cases j <;> decide +kernel)
        (by intro a b; fin_cases a <;> fin_cases b <;> decide +kernel)
    funext i
    rw [← congrFun hg i]
    fin_cases i <;> rfl
  have e₃ : (fun i => (s₃.orderEmbOfFin cs₃ i).val) = (![0,1,2,4,5] : Fin 5 → ℕ) := by
    let g : Fin 5 → Fin 9 := ![0,1,2,4,5]
    have hg : g = s₃.orderEmbOfFin cs₃ :=
      Finset.orderEmbOfFin_unique cs₃ (by intro j; fin_cases j <;> decide +kernel)
        (by intro a b; fin_cases a <;> fin_cases b <;> decide +kernel)
    funext i
    rw [← congrFun hg i]
    fin_cases i <;> rfl
  have gate₀ : exponentSubsetsThrough14.filter (fun s => subsetDegree s = 10) = {s₀} := by decide
  have gate₁ : exponentSubsetsThrough14.filter (fun s => subsetDegree s = 11) = {s₁} := by decide
  have gate₂ : exponentSubsetsThrough14.filter (fun s => subsetDegree s = 12) = {s₂,s₃} := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [det_coeff_subsets, restrict_through14 _ (by decide), gate₀, Finset.sum_singleton,
      subsetTerm, dite_eq_left cs₀, e₀]
    exact centeredTuple_degree10 z L
  · rw [det_coeff_subsets, restrict_through14 _ (by decide), gate₁, Finset.sum_singleton,
      subsetTerm, dite_eq_left cs₁, e₁]
    exact centeredTuple_degree11 z L hz
  · have distinct : s₂ ∉ ({s₃} : Finset (Finset (Fin 9))) := by decide
    rw [det_coeff_subsets, restrict_through14 _ (by decide), gate₂, Finset.sum_insert distinct,
      Finset.sum_singleton, subsetTerm, dite_eq_left cs₂, subsetTerm, dite_eq_left cs₃, e₂, e₃]
    exact centeredTuple_degree12 z L hz hL

/-- The three degree-thirteen exponent sets contribute the same pair of
third elementary functions. The sign on the middle minor occurs twice. -/
theorem centered_actual_coeff13 (z L : Fin 5 → F) (hz : ∑ j, z j = 0)
    (hL : ∑ j, L j = 0) :
    (exp8 z L).det.coeff 13 = centeredLeading z L * (-2) * centeredE3 z * centeredE3 L := by
  let s₀ : Finset (Fin 9) := {0,1,2,3,7}
  have cs₀ : s₀.card = 5 := by decide
  have e₀ : (fun i => (s₀.orderEmbOfFin cs₀ i).val) = (![0,1,2,3,7] : Fin 5 → ℕ) := by
    let g : Fin 5 → Fin 9 := ![0,1,2,3,7]
    have hg : g = s₀.orderEmbOfFin cs₀ :=
      Finset.orderEmbOfFin_unique cs₀ (by intro j; fin_cases j <;> decide +kernel)
        (by intro a b; fin_cases a <;> fin_cases b <;> decide +kernel)
    funext i
    rw [← congrFun hg i]
    fin_cases i <;> rfl
  let s₁ : Finset (Fin 9) := {0,1,2,4,6}
  have cs₁ : s₁.card = 5 := by decide
  have e₁ : (fun i => (s₁.orderEmbOfFin cs₁ i).val) = (![0,1,2,4,6] : Fin 5 → ℕ) := by
    let g : Fin 5 → Fin 9 := ![0,1,2,4,6]
    have hg : g = s₁.orderEmbOfFin cs₁ :=
      Finset.orderEmbOfFin_unique cs₁ (by intro j; fin_cases j <;> decide +kernel)
        (by intro a b; fin_cases a <;> fin_cases b <;> decide +kernel)
    funext i
    rw [← congrFun hg i]
    fin_cases i <;> rfl
  let s₂ : Finset (Fin 9) := {0,1,3,4,5}
  have cs₂ : s₂.card = 5 := by decide
  have e₂ : (fun i => (s₂.orderEmbOfFin cs₂ i).val) = (![0,1,3,4,5] : Fin 5 → ℕ) := by
    let g : Fin 5 → Fin 9 := ![0,1,3,4,5]
    have hg : g = s₂.orderEmbOfFin cs₂ :=
      Finset.orderEmbOfFin_unique cs₂ (by intro j; fin_cases j <;> decide +kernel)
        (by intro a b; fin_cases a <;> fin_cases b <;> decide +kernel)
    funext i
    rw [← congrFun hg i]
    fin_cases i <;> rfl
  have gate : exponentSubsetsThrough14.filter (fun s => subsetDegree s = 13) =
      {s₀,s₁,s₂} := by decide
  have d₀ : s₀ ∉ ({s₁,s₂} : Finset (Finset (Fin 9))) := by decide
  have d₁ : s₁ ∉ ({s₂} : Finset (Finset (Fin 9))) := by decide
  have hw :
      (∏ j : Fin 5, ((![0,1,2,3,7] j).factorial : F)⁻¹) +
      (∏ j : Fin 5, ((![0,1,2,4,6] j).factorial : F)⁻¹) +
      (∏ j : Fin 5, ((![0,1,3,4,5] j).factorial : F)⁻¹) =
      (∏ j : Fin 5, ((j.val).factorial : F)⁻¹) * (-2) := by decide +kernel
  rw [det_coeff_subsets, restrict_through14 _ (by decide), gate, Finset.sum_insert d₀,
    Finset.sum_insert d₁, Finset.sum_singleton, subsetTerm, dite_eq_left cs₀,
    subsetTerm, dite_eq_left cs₁, subsetTerm, dite_eq_left cs₂, e₀, e₁, e₂]
  unfold centeredTupleValue centeredLeading
  have u := center_monic_at z hz
  have v := center_monic_at L hL
  rw [ratio01237 z _ _ _ _ u, ratio01237 L _ _ _ _ v, ratio01246 z _ _ _ _ u,
    ratio01246 L _ _ _ _ v, ratio01345 z _ _ _ _ u, ratio01345 L _ _ _ _ v,
    mul_assoc _ (∏ j : Fin 5, ((j.val).factorial : F)⁻¹) (-2), ← hw]
  ring

end RF.CyclicRootRoles.At22.ZeroRepeat
