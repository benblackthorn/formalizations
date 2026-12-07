/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Statements.Applications
public import HadamardCount.Counting.SingleScale.RowsFromSquare
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Point-labelled symmetric designs

For the incidence matrix `N` of a point-labelled symmetric design on `v` points, with the
blocks as columns in a chosen order, `2N - J` is a sign realization of a Gram matrix
fixed by `v`, `k` and `λ`, and its columns give back the set of blocks. A bound on
square sign realizations therefore bounds the designs
(`symmetric_design_count_of_square`).
-/

public section

namespace HadamardCount.Counting

private def signOfIncidence {v : ℕ} (N : ZMat v v) : ZMat v v := fun i j => 2*N i j-1

private def readBlocks {v : ℕ} (S : ZMat v v) : Finset (Finset (Fin v)) :=
  Finset.univ.image fun j => Finset.univ.filter fun i => S i j=1

private def designGram (v k l : ℕ) : ZMat v v :=
  fun i j => 4*(if i=j then (k:ℤ) else (l:ℤ))-4*(k:ℤ)+(v:ℤ)

private theorem signedGram {v : ℕ} (N : ZMat v v) (i j : Fin v) :
    rowGram (signOfIncidence N) i j =
      4*rowGram N i j-2*(∑ a, N i a)-2*(∑ a, N j a)+(v:ℤ) := by
  simp only [rowGram,Matrix.mul_apply,Matrix.transpose_apply,signOfIncidence]
  have h (a : Fin v) : (2*N i a-1)*(2*N j a-1) =
      4*(N i a*N j a)-2*N i a-2*N j a+1 := by ring
  simp_rw [h]
  simp [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]

private theorem sign_equations {v k l : ℕ} (hv : 2≤v) (hk : 2≤k) (N : ZMat v v)
    (hbit : ∀ i j, N i j=0 ∨ N i j=1) (hcol : ∀ j, ∑ i, N i j=(k:ℤ))
    (hoff : ∀ i j, i≠j → rowGram N i j=(l:ℤ)) :
    signOfIncidence N ∈ signRealizations v v (designGram v k l) := by
  let r (i : Fin v) := ∑ j, N i j
  have diag (i : Fin v) : rowGram N i i = r i := by
    rw [rowGram_diag]
    apply Finset.sum_congr rfl
    intro j _; rcases hbit i j with h|h <;> rw [h] <;> norm_num
  have rep (i : Fin v) : (k:ℤ)*r i = (v-1:ℕ)*(l:ℤ)+r i := by
    calc
      _ = ∑ j, N i j * ∑ u, N u j := by simp_rw [hcol]; rw [←Finset.sum_mul]; ring
      _ = ∑ u, rowGram N i u := by
        simp only [rowGram,Matrix.mul_apply,Matrix.transpose_apply,Finset.mul_sum];
          rw [Finset.sum_comm]
      _ = _ := by
        rw [←Finset.sum_erase_add Finset.univ (fun u => rowGram N i u) (Finset.mem_univ i),diag]
        congr 1
        calc
          _ = ∑ _u ∈ Finset.univ.erase i, (l:ℤ) :=
            Finset.sum_congr rfl (fun u hu => hoff i u (Finset.mem_erase.mp hu).1.symm)
          _ = _ := by simp
  let i0 : Fin v := ⟨0,by omega⟩
  have eqr (i : Fin v) : r i=r i0 := by
    apply mul_left_cancel₀ (a := (k:ℤ)-1) (by omega)
    linarith only [rep i,rep i0]
  have rk : r i0=(k:ℤ) := by
    apply mul_left_cancel₀ (a := (v:ℤ)) (by omega)
    calc
      _ = ∑ i, r i := by simp only [eqr,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul]
      _ = ∑ j, ∑ i, N i j := Finset.sum_comm
      _ = _ := by simp [hcol]
  have H (i : Fin v) : r i=(k:ℤ) := (eqr i).trans rk
  refine ⟨?_,?_⟩
  · ext i j; rw [signedGram]
    change 4*rowGram N i j-2*r i-2*r j+(v:ℤ) = _
    rw [H,H]
    by_cases h : i=j
    · subst j; rw [diag,H]; simp [designGram]; ring
    · rw [hoff i j h]; simp [designGram,h]; ring
  · intro i j; rcases hbit i j with h | h <;> simp [signOfIncidence,h]

private theorem design_code {v : ℕ} (hv : 2≤v) (B : Finset (Finset (Fin v)))
    (hB : B ∈ pointLabelledSymmetricDesigns v) :
    ∃ a : Fin (v+1) × Fin (v+1), B ∈ readBlocks '' signRealizations v v (designGram v a.1 a.2) := by
  classical
  obtain ⟨hb,k,l,hk,_hl,hsize,hpair⟩ := hB
  let e : Fin v ≃ ↥B := (Finset.equivFinOfCardEq hb).symm
  let N : ZMat v v := fun i j => if i∈(e j).val then 1 else 0
  have sumB (P : Finset (Fin v) → Prop) [DecidablePred P] :
      (∑ j : Fin v, if P (e j).val then (1:ℤ) else 0) = ((B.filter P).card:ℤ) := by
    calc
      _ = ∑ b : ↥B, if P b.val then (1:ℤ) else 0 := e.sum_comp _
      _ = ∑ b ∈ B, if P b then (1:ℤ) else 0 := by
        rw [Finset.univ_eq_attach]
        exact Finset.sum_attach B (fun b => if P b then (1:ℤ) else 0)
      _ = _ := Finset.sum_boole _ _
  have hcol (j : Fin v) : ∑ i, N i j=(k:ℤ) := by
    simp only [N,Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter,
      hsize _ (e j).property]
  have hbit (i j) : N i j=0 ∨ N i j=1 := by dsimp [N]; split <;> simp
  have hoff (i j : Fin v) (hij : i≠j) : rowGram N i j = (l:ℤ) := by
    have hterm (a : Fin v) : N i a*N j a = if i∈(e a).val ∧ j∈(e a).val then 1 else 0 := by
      by_cases hi : i∈(e a).val <;> by_cases hj : j∈(e a).val <;> simp [N,hi,hj]
    change (∑ a, N i a*N j a)=_
    simp_rw [hterm]
    exact (sumB (fun b => i∈b ∧ j∈b)).trans (congrArg (fun a : ℕ => (a:ℤ))
      (hpair i j hij))
  let i0 : Fin v := ⟨0,by omega⟩
  let i1 : Fin v := ⟨1,by omega⟩
  have hk' : k ≤ v := by
    rw [←hsize _ (e i0).property]
    simpa using Finset.card_le_univ (e i0).val
  have hl' : l ≤ v := by
    rw [←hpair i0 i1 (by intro h; have := congrArg Fin.val h; simp [i0,i1] at this)]
    exact (Finset.card_filter_le _ _).trans_eq hb
  refine ⟨(⟨k,by omega⟩,⟨l,by omega⟩),signOfIncidence N,
    sign_equations hv hk N hbit hcol hoff,?_⟩
  have hbcol (j : Fin v) : (Finset.univ.filter fun i => signOfIncidence N i j=1) = (e j).val := by
    ext i; by_cases h : i∈(e j).val <;> simp [signOfIncidence,N,h]
  ext b
  simp only [readBlocks,Finset.mem_image,Finset.mem_univ,true_and,hbcol]
  constructor
  · rintro ⟨j,rfl⟩; exact (e j).property
  · intro hb'; exact ⟨e.symm ⟨b,hb'⟩, by simp⟩

/-- A bound on square sign realizations gives `log₂ max(1, count) ≤ C v² / log v` for the
point-labelled symmetric designs on `v ≥ 2` points. -/
theorem symmetric_design_count_of_square (H : SquareSignRealizationBound) :
    ∃ C : ℝ, 0<C ∧ ∀ v : ℕ, 2≤v →
      logCount (pointLabelledSymmetricDesigns v).ncard / Real.log 2 ≤ C*(v:ℝ)^2/Real.log (v:ℝ) :=
        by
  classical
  obtain ⟨C,hC,H⟩ := H
  have L2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨(C+2)/Real.log 2,div_pos (by linarith) L2,?_⟩
  intro v hv
  let S (a : Fin (v+1) × Fin (v+1)) := readBlocks '' signRealizations v v (designGram v a.1 a.2)
  let h := C*(v:ℝ)^2/Real.log (3*(v:ℝ))
  have hf (a : Fin (v+1) × Fin (v+1)) : (signRealizations v v (designGram v a.1 a.2)).Finite :=
    (realizations_finite ..).subset (fun _ hA => hA.1)
  have hsum : (pointLabelledSymmetricDesigns v).ncard ≤ ∑ a, (S a).ncard :=
    (Set.ncard_le_ncard (show pointLabelledSymmetricDesigns v ⊆ ⋃ a, S a by
      intro B hB; obtain ⟨a,ha⟩:=design_code hv B hB; exact Set.mem_iUnion.mpr ⟨a,ha⟩)
      (Set.finite_iUnion (fun a => (hf a).image _))).trans (Set.ncard_iUnion_le_of_fintype S)
  have hb (a : Fin (v+1) × Fin (v+1)) : ((S a).ncard:ℝ) ≤ Real.exp h := by
    have h1 := Set.ncard_image_le (f:=readBlocks) (hf a)
    have hh := H v (by omega) (designGram v a.1 a.2)
    have he := Real.exp_le_exp.mpr hh
    rw [logCount,Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))] at he
    exact (show ((S a).ncard:ℝ) ≤ (signRealizations v v (designGram v a.1 a.2)).ncard by
      exact_mod_cast h1).trans
      ((le_max_right _ _).trans he)
  exact logCount_div_log_two_le_of_sum hC.le hv (fun a => (S a).ncard) hsum hb

end HadamardCount.Counting
