module

public import Cyclic22SelectedShoreRelations
public import Cyc22ActualRelationSurvivesTwoLabelCuts
public import Cyc22ActualCyclicFlatRelationBothShoreParities
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Sum

public section

/-! Extend arbitrary coefficients on the original selected C22 tags by zero. Preserve the actual
projective-form equation at the same q, not just a sum of tagged columns. No full-support
assumption is made, so both prescribed zero coefficients survive. For one cut on each shore, the
resulting relation is mixed on the same original cyclic flat and its support lies in the
respective erased masks. This does not count those supports, choose a smaller parity cut, prove
M10, or bound rank. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

theorem c22Actual_zeroExtend22_apply_selected (E : Finset FourierTag22) (c : ↥E → ℂ)
    (i : ↥E) : zeroExtend22 E c i.val = c i := by
  simp only [zeroExtend22, dite_eq_left i.property]

theorem c22Actual_zeroExtend22_support_subset (E : Finset FourierTag22) (c : ↥E → ℂ)
    (i : FourierTag22) (hi : zeroExtend22 E c i ≠ 0) : i ∈ E := by
  by_contra hOut
  exact hi (by simp only [zeroExtend22, dite_eq_right hOut])

theorem c22Actual_zeroExtend22_ne_zero (E : Finset FourierTag22) (c : ↥E → ℂ)
    (hc : c ≠ 0) : zeroExtend22 E c ≠ 0 := by
  intro h
  apply hc
  funext i
  change c i = 0
  exact (c22Actual_zeroExtend22_apply_selected E c i).symm.trans (congrFun h i.val)

theorem c22Actual_zeroExtend22_form_sum (q : C22ProjectiveRoot)
    (E : Finset FourierTag22) (c : ↥E → ℂ) :
    (∑ i : FourierTag22, zeroExtend22 E c i • (c22PhysicalProjectiveDecone q).form i) =
      (∑ i : ↥E, c i • (c22PhysicalProjectiveDecone q).form i.val) := by
  classical
  let D := c22PhysicalProjectiveDecone q
  let f (i : FourierTag22) : C22ProjectiveForm := zeroExtend22 E c i • D.form i
  calc
    _ = ∑ i ∈ E, f i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ E)
      intro i _ hi
      simp only [f, zeroExtend22, dite_eq_right hi, zero_smul]
    _ = ∑ i : ↥E, f i.val := (Finset.sum_coe_sort E f).symm
    _ = _ := by
      refine Finset.sum_congr rfl ?_
      intro i _
      exact congrArg (fun z : ℂ => z • D.form i.val)
        (c22Actual_zeroExtend22_apply_selected E c i)

/-- The two literal cuts are on opposite shores. The width hypotheses
are those of the original cyclic flat, not new flatness assumptions on
the erased masks. Each nonzero coefficient still lies in its original
shore with the chosen label erased. -/
theorem c22Actual_exists_mixed_fullTagRelation_at_two_opposite_cuts
    (q : C22ProjectiveRoot) (E : Finset FourierTag22)
    (hCyc : C22ActualProperBalancedCyclicFlat q E)
    (hLeft : E.toLeft.card ≤ 11) (hRight : E.toRight.card ≤ 11)
    (a j : Fin 22) (ha : Sum.inl a ∈ E) (hj : Sum.inr j ∈ E)
    (hGap : (c22PhysicalProjectiveDecone q).centralRank E + 2 < E.card) :
    ∃ d : FourierTag22 → ℂ, d ≠ 0 ∧ d (Sum.inl a) = 0 ∧ d (Sum.inr j) = 0 ∧
      (∑ i : FourierTag22, d i • (c22PhysicalProjectiveDecone q).form i) = 0 ∧
      (∀ b : Fin 22, d (Sum.inl b) ≠ 0 → b ∈ E.toLeft.erase a) ∧
      (∀ k : Fin 22, d (Sum.inr k) ≠ 0 → k ∈ E.toRight.erase j) ∧
      ∀ t : Fin 2,
        (∃ b : Fin 22, Sum.inl b ∈ E ∧ b.val % 2 = t.val ∧ d (Sum.inl b) ≠ 0) ∧
        (∃ k : Fin 22, Sum.inr k ∈ E ∧ k.val % 2 = t.val ∧ d (Sum.inr k) ≠ 0) := by
  let l : ↥E := ⟨Sum.inl a, ha⟩
  let r : ↥E := ⟨Sum.inr j, hj⟩
  obtain ⟨c, hc, hL, hR, hRel⟩ := c22Actual_exists_relation_zero_on_two_labels_of_rank_gap
    q E l r hGap
  let d := zeroExtend22 E c
  have hd : d ≠ 0 := c22Actual_zeroExtend22_ne_zero E c hc
  have hLa : d (Sum.inl a) = 0 := (c22Actual_zeroExtend22_apply_selected E c l).trans hL
  have hRj : d (Sum.inr j) = 0 := (c22Actual_zeroExtend22_apply_selected E c r).trans hR
  have hActual : (∑ i : FourierTag22, d i • (c22PhysicalProjectiveDecone q).form i) = 0 :=
    (c22Actual_zeroExtend22_form_sum q E c).trans hRel
  have hSel : ∀ i : FourierTag22, d i ≠ 0 → i ∈ E := c22Actual_zeroExtend22_support_subset E c
  refine ⟨d, hd, hLa, hRj, hActual, ?_, ?_, ?_⟩
  · intro b hb
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_toLeft.mpr (hSel (Sum.inl b) hb)⟩
    intro h
    exact hb (by simpa only [h] using hLa)
  · intro k hk
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_toRight.mpr (hSel (Sum.inr k) hk)⟩
    intro h
    exact hk (by simpa only [h] using hRj)
  · exact c22Actual_nonzeroRelation_live_each_shore_parity_of_width_le_eleven
      q E hCyc hLeft hRight d hd hActual hSel

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
