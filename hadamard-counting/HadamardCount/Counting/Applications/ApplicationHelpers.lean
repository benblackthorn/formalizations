/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Statements.Applications
public import HadamardCount.Counting.SingleScale.TraceCap

/-!
# Weighing matrices and conference matrices

Weighing matrices of order `n` and weight `k`, and conference matrices of order `n`,
are ternary realizations of `k I_n` and of `(n - 1) I_n`. For `n ≥ 1` there is no
weighing matrix of weight `k > n`. The second bound of Theorem 3.1 with `K = 1` bounds
both counts (`weighing_and_conference_of_perRow`).
-/

public section

namespace HadamardCount.Counting

/-- The second bound of Theorem 3.1 gives `log max(1, count) ≤ C n² / log(3n)`, for `n ≥ 1`,
for the weighing matrices of every weight and for the conference matrices. -/
theorem weighing_and_conference_of_perRow (H : MultiscalePerRowBound) :
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, 1≤n →
      (∀ k : ℕ, logCount (weighingMatrices n k).ncard ≤ C*(n:ℝ)^2/Real.log (3*(n:ℝ))) ∧
      logCount (conferenceMatrices n).ncard ≤ C*(n:ℝ)^2/Real.log (3*(n:ℝ)) := by
  obtain ⟨C,hC,H⟩ := H 1 (by norm_num)
  refine ⟨C,hC,?_⟩
  intro n hn
  have hnR : (1:ℝ)≤n := by exact_mod_cast hn
  have hlog : 0<Real.log (3*(n:ℝ)) := Real.log_pos (by linarith)
  have hnon : 0≤C*(n:ℝ)^2/Real.log (3*(n:ℝ)) := by positivity
  have diag (k : ℕ) (hk : k≤n) (S : Set (ZMat n n)) (hs :
    S ⊆ realizations n n ((k:ℤ) • (1 : ZMat n n))) :
      logCount S.ncard ≤ C*(n:ℝ)^2/Real.log (3*(n:ℝ)) := by
    apply (logCount_mono (Set.ncard_le_ncard hs (realizations_finite ..))).trans
    apply H n n hn hn le_rfl _ (Matrix.isSymm_one.smul (k:ℤ))
    intro i
    simpa [Matrix.smul_apply] using (show (k:ℝ)≤n by exact_mod_cast hk)
  constructor
  · intro k
    by_cases hk : k≤n
    · exact diag k hk _ (fun _ h => h.1)
    · have hem : weighingMatrices n k=∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro A h
        let i : Fin n := ⟨0, by omega⟩
        have hle := Finset.card_le_card (Finset.filter_subset (fun j => A i j≠0) Finset.univ)
        simp only [Finset.card_univ,Fintype.card_fin,h.2.2 i] at hle
        exact hk hle
      simpa [hem,logCount] using hnon
  · exact diag (n-1) (by omega) _ (fun _ h => h.1)

end HadamardCount.Counting
