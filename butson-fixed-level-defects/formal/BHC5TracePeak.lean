module

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Group.Prod

import Mathlib.Algebra.Order.BigOperators.Group.Finset

public section

/-! Absolute peak of the actual normalized matrix trace on the projected
lift. Unitarity, a nonzero common fixed vector and detection of the identity
are separate inputs. In particular, unitarity alone does not exclude phases. -/

noncomputable section
open scoped ComplexConjugate
namespace Butson.SheetMeasure

variable {ι : Type*} [Fintype ι]

/-- Trace divided by the matrix dimension. -/
@[expose] def meanTrace (U : Matrix ι ι ℂ) : ℂ := U.trace / (Fintype.card ι : ℂ)

private theorem real_sum (f : ι → ℂ) : (∑ i, f i).re = ∑ i, (f i).re :=
  map_sum Complex.reAddGroupHom f Finset.univ

variable [DecidableEq ι]

theorem unitary_rows {U : Matrix ι ι ℂ} (hu : U * U.conjTranspose = 1) (i : ι) :
    ∑ j, ‖U i j‖ ^ 2 = (1 : ℝ) := by
  have h : (∑ j, U i j * conj (U i j)) = 1 := by
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
      Matrix.one_apply_eq] using congrArg (fun M : Matrix ι ι ℂ => M i i) hu
  simpa only [real_sum, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
    Complex.one_re] using congrArg Complex.re h

private theorem row_gap (U : Matrix ι ι ℂ) (a : ℂ) (i : ι)
    (row : ∑ j, ‖U i j‖ ^ 2 = (1 : ℝ)) :
    (∑ j, ‖U i j - (a • (1 : Matrix ι ι ℂ)) i j‖ ^ 2) =
      (1 + ‖a‖ ^ 2) - 2 * (U i i * conj a).re := by
  let b := ‖a‖ ^ 2 - 2 * (U i i * conj a).re
  calc
    _ = ∑ j, (‖U i j‖ ^ 2 + if j = i then b else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : j = i
      · subst j
        simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_eq, mul_one,
          b, Complex.sq_norm, Complex.normSq_sub, ite_true]
        ring
      · simp only [Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne (Ne.symm h),
          mul_zero, sub_zero, ite_eq_right h, add_zero]
    _ = 1 + b := by rw [Finset.sum_add_distrib, row]; simp
    _ = _ := by unfold b; ring

variable [Nonempty ι]

omit [DecidableEq ι] in
private theorem dim_ne : (Fintype.card ι : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.ne_of_gt Fintype.card_pos)

/-- Exact squared-distance identity including all off-diagonal entries. -/
theorem trace_balance (U : Matrix ι ι ℂ)
    (rows : ∀ i, ∑ j, ‖U i j‖ ^ 2 = (1 : ℝ)) :
    (∑ i, ∑ j, ‖U i j - (meanTrace U • (1 : Matrix ι ι ℂ)) i j‖ ^ 2) +
      (Fintype.card ι : ℝ) * ‖meanTrace U‖ ^ 2 = (Fintype.card ι : ℝ) := by
  have ht : (∑ i, U i i) = (Fintype.card ι : ℂ) * meanTrace U := by
    unfold meanTrace
    rw [mul_comm, div_mul_cancel₀ _ (dim_ne (ι := ι))]
    simp only [Matrix.trace, Matrix.diag_apply]
  have cross : (∑ i, (U i i * conj (meanTrace U)).re) =
      (Fintype.card ι : ℝ) * ‖meanTrace U‖ ^ 2 := by
    rw [← real_sum (fun i => U i i * conj (meanTrace U)), ← Finset.sum_mul,
      ht, mul_assoc, Complex.mul_conj,
      ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.normSq_eq_norm_sq]
  simp only [fun i => row_gap U (meanTrace U) i (rows i)]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, cross, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  ring

theorem scalar_at_peak (U : Matrix ι ι ℂ)
    (rows : ∀ i, ∑ j, ‖U i j‖ ^ 2 = (1 : ℝ)) (large : 1 ≤ ‖meanTrace U‖) :
    U = meanTrace U • (1 : Matrix ι ι ℂ) := by
  let f (i j : ι) := ‖U i j - (meanTrace U • (1 : Matrix ι ι ℂ)) i j‖ ^ 2
  have nn (i j : ι) : 0 ≤ f i j := sq_nonneg _
  have ns (i : ι) : 0 ≤ ∑ j, f i j := Finset.sum_nonneg (fun j _ => nn i j)
  have le : (Fintype.card ι : ℝ) ≤ (Fintype.card ι : ℝ) * ‖meanTrace U‖ ^ 2 := by
    have sq : (1 : ℝ) ≤ ‖meanTrace U‖ ^ 2 := by
      nlinarith [sq_nonneg (‖meanTrace U‖ - 1)]
    simpa only [mul_one] using mul_le_mul_of_nonneg_left sq
      (show 0 ≤ (Fintype.card ι : ℝ) from Nat.cast_nonneg _)
  have balance : (∑ i, ∑ j, f i j) + (Fintype.card ι : ℝ) * ‖meanTrace U‖ ^ 2 =
      (Fintype.card ι : ℝ) := trace_balance U rows
  have zero : (∑ i, ∑ j, f i j) = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg (fun i _ => ns i))
  apply Matrix.ext
  intro i j
  have zi : ∑ k, f i k = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => ns k)).mp zero i (Finset.mem_univ i)
  have zij : f i j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => nn i k)).mp zi j (Finset.mem_univ j)
  unfold f at zij
  rw [pow_two] at zij
  exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp zij).elim id id))

theorem identity_at_peak (U : Matrix ι ι ℂ) (hu : U * U.conjTranspose = 1)
    {v : ι → ℂ} (nz : ∃ i, v i ≠ 0) (fixed : U.mulVec v = v)
    (large : 1 ≤ ‖meanTrace U‖) : U = 1 := by
  have sc := scalar_at_peak U (unitary_rows hu) large
  have fv : meanTrace U • v = v := by
    calc
      _ = (meanTrace U • (1 : Matrix ι ι ℂ)).mulVec v := by
        rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = v := by rw [← sc]; exact fixed
  obtain ⟨i, hi⟩ := nz
  have e : meanTrace U * v i = v i := congrFun fv i
  have one : meanTrace U = 1 := mul_right_cancel₀ hi (e.trans (one_mul _).symm)
  exact sc.trans (by rw [one, one_smul])

/-- These are precisely the pointwise peak inputs for Sheets.ordinary_of_peak.
The source of the representation and its action on the gauge remain explicit. -/
theorem projected_peak {D P : Type*} [Group D] [Group P] (L : Subgroup (D × P))
    (ρ : D →* Matrix ι ι ℂ) {v : ι → ℂ} (nz : ∃ i, v i ≠ 0)
    (unitary : ∀ x : L, ρ x.1.1 * (ρ x.1.1).conjTranspose = 1)
    (fixed : ∀ x : L, (ρ x.1.1).mulVec v = v)
    (detect : ∀ x : L, ρ x.1.1 = 1 → x.1.1 = 1) :
    meanTrace (ρ 1) = 1 ∧ ∀ x : L, x.1.1 ≠ 1 → ‖meanTrace (ρ x.1.1)‖ < 1 := by
  constructor
  · rw [map_one, meanTrace, Matrix.trace_one, div_self (dim_ne (ι := ι))]
  · intro x ne
    exact lt_of_not_ge (fun h => ne (detect x
      (identity_at_peak _ (unitary x) nz (fixed x) h)))

end Butson.SheetMeasure
end
