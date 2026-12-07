/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Counting.SingleScale.RowsFromSquare
public import HadamardCount.Counting.Applications.ApplicationHelpers
import Mathlib.Algebra.BigOperators.Fin

/-!
# Conference matrices from square sign realizations

For a conference matrix `C` of order `n ≥ 1`, the `n × 2n` matrix `[C + I | C - I]` is a
sign matrix with Gram matrix `2n I_n`, and it determines `C`. A bound on square sign
realizations therefore bounds the conference matrices
(`conference_matrix_count_of_square`).
-/

public section

namespace HadamardCount.Counting

private def confCode {n : ℕ} (A : ZMat n n) : ZMat n (n+n) :=
  fun i => Fin.addCases (fun j => A i j+(1:ZMat n n) i j) (fun j => A i j-(1:ZMat n n) i j)

private theorem confCode_injective (n : ℕ) : Function.Injective (confCode (n:=n)) := by
  intro A B h; ext i j
  have H := congrArg (fun U : ZMat n (n+n) => U i (Fin.castAdd n j)) h
  simpa [confCode] using H

private theorem confCode_gram {n : ℕ} (A : ZMat n n) :
    rowGram (confCode A) = 2 • (rowGram A + (1:ZMat n n)) := by
  ext i j
  change (∑ k : Fin (n+n), confCode A i k * confCode A j k) = _
  rw [Fin.sum_univ_add]
  simp only [confCode,Fin.addCases_left,Fin.addCases_right]
  rw [← Finset.sum_add_distrib]
  have H (k : Fin n) : (A i k+(1:ZMat n n) i k)*(A j k+(1:ZMat n n) j k) +
      (A i k-(1:ZMat n n) i k)*(A j k-(1:ZMat n n) j k) =
      2*(A i k*A j k)+2*((1:ZMat n n) i k*(1:ZMat n n) j k) := by ring
  simp_rw [H]
  simp only [Finset.sum_add_distrib,←Finset.mul_sum]
  have ho : (∑ k, (1:ZMat n n) i k*(1:ZMat n n) j k)=(1:ZMat n n) i j := by
    change rowGram (1:ZMat n n) i j = _; simp [rowGram]
  rw [ho]
  change 2*rowGram A i j+2*(1:ZMat n n) i j = 2 • (rowGram A i j+(1:ZMat n n) i j)
  simp; ring

private theorem conf_offdiag {n : ℕ} (hn : 1≤n) {A : ZMat n n} (hA : A ∈ conferenceMatrices n)
    (i j : Fin n) (hij : i≠j) : A i j = 1 ∨ A i j = -1 := by
  have hle (a : Fin n) : 0 ≤ 1-(A i a)^2 := by
    rcases hA.2.1 i a with h | h | h <;> rw [h] <;> norm_num
  have hs : ∑ a, (1-(A i a)^2) = 1 := by
    rw [Finset.sum_sub_distrib,←rowGram_diag,hA.1]
    simp [Matrix.smul_apply,Int.ofNat_sub hn]
  have he := Finset.sum_erase_add Finset.univ (fun a => 1-(A i a)^2) (Finset.mem_univ i)
  rw [hs,hA.2.2 i] at he
  have hj := Finset.single_le_sum (fun a _ => hle a)
    (Finset.mem_erase.mpr ⟨hij.symm,Finset.mem_univ j⟩ : j ∈ Finset.univ.erase i)
  rcases hA.2.1 i j with h | h | h
  · exact Or.inr h
  · rw [h] at hj; norm_num at he hj; omega
  · exact Or.inl h

private theorem confCode_sign {n : ℕ} (hn : 1≤n) {A : ZMat n n} (hA :
    A∈conferenceMatrices n) :
    ∀ i j, confCode A i j=1 ∨ confCode A i j= -1 := by
  intro i j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · by_cases h : i=k
    · subst k; simp [confCode,hA.2.2]
    · simpa [confCode,Matrix.one_apply,h] using conf_offdiag hn hA i k h
  · simp only [confCode,Fin.addCases_right]
    by_cases h : i=k
    · subst k; simp [hA.2.2]
    · simpa [Matrix.one_apply,h] using conf_offdiag hn hA i k h

/-- A bound on square sign realizations gives `log max(1, count) ≤ C n² / log(3n)` for the
conference matrices of order `n ≥ 1`, through the injective map `C ↦ [C + I | C - I]`. -/
theorem conference_matrix_count_of_square (Q : SquareSignRealizationBound) :
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, 1≤n →
      logCount (conferenceMatrices n).ncard ≤ C*(n:ℝ)^2/Real.log (3*(n:ℝ)) := by
  obtain ⟨C,hC,H⟩ := sign_count_of_square Q
  refine ⟨4*C,by positivity,?_⟩
  intro n hn
  let J : ZMat n n := 2 • (((n-1:ℕ):ℤ) • (1:ZMat n n)+(1:ZMat n n))
  have hs : confCode '' conferenceMatrices n ⊆ signRealizations n (n+n) J := by
    rintro _ ⟨A,hA,rfl⟩
    exact ⟨by rw [confCode_gram,hA.1],confCode_sign hn hA⟩
  have hle : (conferenceMatrices n).ncard ≤ (signRealizations n (n+n) J).ncard := by
    rw [←(confCode_injective n).injOn.ncard_image]
    exact Set.ncard_le_ncard hs ((realizations_finite ..).subset (fun _ hx => hx.1))
  have hnr : (1:ℝ)≤n := by exact_mod_cast hn
  have hlog : Real.log (3*(n:ℝ)) ≤ Real.log (3*((n+n:ℕ):ℝ)) := by
    apply Real.log_le_log (by linarith); push_cast; linarith
  calc
    _ ≤ _ := logCount_mono hle
    _ ≤ _ := H (n+n) n (by omega) hn (by omega) J
    _ ≤ C*((n+n:ℕ):ℝ)^2 / Real.log (3*(n:ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (Real.log_pos (by linarith)) hlog
    _ = _ := by push_cast; ring

end HadamardCount.Counting
