/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Statements.Applications
public import HadamardCount.Counting.SingleScale.RowsFromSquare
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Binary matrices with a prescribed two-value row Gram

The `v × v` incidence matrices of Section 3.3 are `0`/`1` matrices `N` with
`N Nᵀ = (k - λ) I_v + λ J_v` for some `k, λ ∈ {0, …, v}`; repeated or degenerate
columns are allowed. Each is a realization of one of `(v + 1)²` Gram matrices, so the
second bound of Theorem 3.1 bounds their number (`incidence_matrix_count_of_perRow`).
-/

public section

namespace HadamardCount.Counting

private theorem incidence_subset (v : ℕ) :
    designIncidenceMatrices v ⊆ ⋃ a : Fin (v+1) × Fin (v+1),
      realizations v v (incidenceGram v a.1 a.2) := by
  rintro N ⟨_,k,l,h⟩
  exact Set.mem_iUnion.mpr ⟨(k,l),h⟩

/-- The second bound of Theorem 3.1 gives `log₂ max(1, count) ≤ C v² / log v` for the
incidence matrices of order `v ≥ 2`. -/
theorem incidence_matrix_count_of_perRow (H : MultiscalePerRowBound) :
    ∃ C : ℝ, 0<C ∧ ∀ v : ℕ, 2≤v →
      logCount (designIncidenceMatrices v).ncard / Real.log 2 ≤ C*(v:ℝ)^2/Real.log (v:ℝ) :=
        by
  classical
  obtain ⟨C,hC,H⟩ := H 1 (by norm_num)
  have L2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(C+2)/Real.log 2,div_pos (by linarith) L2,?_⟩
  intro v hv
  let S (a : Fin (v+1) × Fin (v+1)) := realizations v v (incidenceGram v a.1 a.2)
  let h := C*(v:ℝ)^2/Real.log (3*(v:ℝ))
  have hsum : (designIncidenceMatrices v).ncard ≤ ∑ a, (S a).ncard :=
    (Set.ncard_le_ncard (incidence_subset v) (Set.finite_iUnion (fun a => realizations_finite v v
      (incidenceGram v a.1 a.2)))).trans (Set.ncard_iUnion_le_of_fintype S)
  have hb (a : Fin (v+1) × Fin (v+1)) : ((S a).ncard:ℝ) ≤ Real.exp h := by
    have sym : (incidenceGram v a.1 a.2).IsSymm := Matrix.IsSymm.ext (fun i j => by
      by_cases e:i=j <;> simp [incidenceGram,e,Ne.symm])
    have cap : PerRowCap v (incidenceGram v a.1 a.2) 1 := by
      intro i
      have hk : a.1.val≤v := by have := a.1.isLt; omega
      simpa [incidenceGram] using (show (a.1.val:ℝ)≤v by exact_mod_cast hk)
    have p := Real.exp_le_exp.mpr (H v v (by omega) (by omega) le_rfl _ sym cap)
    rw [logCount,Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))] at p
    exact (le_max_right _ _).trans p
  exact logCount_div_log_two_le_of_sum hC.le hv (fun a => (S a).ncard) hsum hb

end HadamardCount.Counting
