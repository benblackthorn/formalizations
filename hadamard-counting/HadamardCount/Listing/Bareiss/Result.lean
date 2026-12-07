/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Listing.Bareiss.Cramer
public import HadamardCount.Listing.Bareiss.BareissWidth
public import HadamardCount.Listing.Bareiss.FromRows
public import HadamardCount.Listing.Program.EliminationFuel
import HadamardCount.Listing.Bareiss.Certifier

/-!
# Certification at the quota

`ideal_run_certified`: pivot rows that form a basis, with the determinant of the pivot Gram
matrix as denominator and the Cramer numerators as coefficients, give a certified pivot plan
for `A Aᵀ`. In `public_at_quota_of_actual_cramer`, a successful elimination run
(`GoodRun`) supplies a result with those rows, denominator and coefficients.
`certifiedPlan` returns its certified plan at the quota. The bounds on the entries and
minors of `G` (`cramer_fits_exact`) give the word margin the certificate check needs.
-/

public section

noncomputable section
namespace HadamardCount.Listing.Bareiss
open Matrix Elimination
variable {s : Type*} [Fintype s] [DecidableEq s] {m n : ℕ}

theorem cramer_fits_exact (G : ZMat m m) (I : s → Fin m) (i : Fin m) (a : s)
    (hr : Fintype.card s ≤ m+2) :
    (cramerCoeff G I i a).natAbs ≤ 2^(minorBits m (gramBits G)) := by
  rw [cramerCoeff,Matrix.cramer_apply]
  apply determinant_fits_exact _ hr
  intro x y
  by_cases h : y=a
  · subst y; rw [Matrix.updateCol_self]; exact input_entry_fits G (I x) i
  · rw [Matrix.updateCol_ne h]; exact input_entry_fits G (I x) (I y)

/-- If the pivot rows satisfy `PivotBasis`, the determinant of the pivot Gram matrix and the
Cramer numerators give a certified pivot plan for `A Aᵀ`. -/
theorem ideal_run_certified {b : ℕ} (A : ZMat m n) (R : BareissRun m b)
    (hR : PivotBasis A R.rows)
    (hd : R.den.val=((rowGram A).submatrix (pivotRow R.rows) (pivotRow R.rows)).det)
    (hc : ∀ i a, R.plan.coeff i a=cramerCoeff (rowGram A) (pivotRow R.rows) i a) :
    R.plan.Certified n (rowGram A) := by
  refine ⟨?_,hR.2.1,hR.2.2.1,?_⟩
  · change 0<R.den.val
    rw [hd]
    exact lt_of_le_of_ne (principal_nonnegative A _)
      (Ne.symm ((principal_ne_iff A _).mpr hR.2.2.2.1))
  · intro i j
    change R.den.val*rowGram A i j=∑ a, R.plan.coeff i a*rowGram A (pivotRow R.rows a) j
    rw [hd]
    simp only [hc]
    exact cramer_residual A (pivotRow R.rows) hR.2.2.2.2 i j
/-- If Bareiss elimination returns, with enough fuel, pivot rows that form a basis, the
determinant of the pivot Gram matrix and the Cramer numerators, then `certifiedPlan`
returns this certified plan with the quota. The bounds on the minors give the word margin
of the certificate check. -/
theorem public_at_quota_of_actual_cramer (A : ZMat m n)
    (R : BareissRun m (coeffBits m n (gramBits (rowGram A))))
    (hrun : GoodRun (propose (coeffBits m n (gramBits (rowGram A))) n (rowGram A)) R)
    (hR : PivotBasis A R.rows)
    (hd : R.den.val=((rowGram A).submatrix (pivotRow R.rows) (pivotRow R.rows)).det)
    (hc : ∀ i a, R.plan.coeff i a=cramerCoeff (rowGram A) (pivotRow R.rows) i a) :
    (certifiedPlan n (rowGram A)).plan=some R.plan ∧ R.plan.Certified n (rowGram A) := by
  let G := rowGram A
  let b := gramBits G
  have hl : Fintype.card (Fin R.rows.size) ≤ m+2 := by
    simp only [Fintype.card_fin]; have := R.short; omega
  have hC := ideal_run_certified A R hR hd hc
  refine ⟨?_,hC⟩
  apply certifiedPlan_at_bits_of_small_run n b G R hrun hC (2^(minorBits m b)) (2^b)
  · rw [hd]
    exact determinant_fits_exact _ hl (fun i j => input_entry_fits G _ _)
  · intro i a; rw [hc]; exact cramer_fits_exact G _ i a hl
  · exact input_entry_fits G
  · exact certification_margin m n b

end HadamardCount.Listing.Bareiss
