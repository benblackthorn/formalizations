/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

import HadamardCount.Listing.Bareiss.Select
import HadamardCount.Listing.Bareiss.GaussJordanFromRows
public import HadamardCount.Listing.Bareiss.Result
public import HadamardCount.Listing.Bareiss.Rank

/-!
# Bareiss elimination on a realizable Gram matrix

`realizable_pivot_search`: on the Gram matrix `A Aᵀ` of an integer matrix `A`, Bareiss
elimination with the certificate check returns a certified pivot plan with the quota. Its
pivot rows form a basis of the row span of `A` (`PivotBasis`), their number is the rank of
`A Aᵀ`, its denominator is the determinant of the pivot Gram matrix, and its coefficients are
the Cramer numerators.
-/

public section


noncomputable section
namespace HadamardCount.Listing.Bareiss
open Elimination Matrix
variable {m n : ℕ}

theorem realizable_pivot_search (A : ZMat m n) :
    ∃ R : BareissRun m (coeffBits m n (gramBits (rowGram A))),
      (certifiedPlan n (rowGram A)).plan=some R.plan ∧ R.plan.Certified n (rowGram A) ∧
      PivotBasis A R.rows ∧ R.plan.r=((Int.castRingHom ℝ).mapMatrix (rowGram A)).rank ∧
      R.den.val=((rowGram A).submatrix (pivotRow R.rows) (pivotRow R.rows)).det ∧
      ∀ i a, R.plan.coeff i a=cramerCoeff (rowGram A) (pivotRow R.rows) i a := by
  let G := rowGram A
  obtain ⟨rows,hs,hrows⟩ := select_pivots A
  obtain ⟨R,hr,er,ed,ec⟩ := proposeFromRows_returns A rows hrows
  have hb : PivotBasis A R.rows := er ▸ hrows
  have hd : R.den.val=(G.submatrix (pivotRow R.rows) (pivotRow R.rows)).det := by
    change R.den.val=((rowGram A).submatrix (pivotRow R.rows) (pivotRow R.rows)).det
    rw [er]; exact ed
  have hprop : Returns (propose (cellBits A) n G) R := by
    rw [propose_eq_bind_fromRows]; exact hs.bind hr
  obtain ⟨hp,hc⟩ := public_at_quota_of_actual_cramer A R hprop.good hb hd ec
  exact ⟨R,hp,hc,hb,hb.rankGram.symm,hd,ec⟩

end HadamardCount.Listing.Bareiss
