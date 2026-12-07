/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Statements.Basic
public import Mathlib.LinearAlgebra.Matrix.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.Order.Group.Unbundled.Int

/-!
# Realizations of a prescribed Gram matrix

Facts about the realizations of a Gram matrix `G` (`realizations`, in
`HadamardCount.Statements.Basic`): `(A Aᵀ) i i` is the squared norm of row `i`, every
entry of a realization of `G` lies in `[-G i i, G i i]`, so the set of realizations is
finite, and `logCount` is monotone. `logCount_div_log_two_le_of_sum` turns a bound by
`(v + 1)²` Gram matrices into the rate `v² / log v` of Section 3.3. `MultiscalePerRowBound`
states the second bound of Theorem 3.1.
-/

public section

namespace HadamardCount.Counting

theorem logCount_mono {a b : ℕ} (h : a ≤ b) : logCount a ≤ logCount b :=
  Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
    (max_le_max_left _ (Nat.cast_le.mpr h))

/-- Let `v ≥ 2`, `C ≥ 0` and `h = C v² / log(3v)`. If `x` is at most a sum of `(v + 1)²` numbers,
each at most `e^h`, then `log₂ max(1, x) ≤ ((C + 2) / log 2) v² / log v`. -/
theorem logCount_div_log_two_le_of_sum {v x : ℕ} {C : ℝ} (hC : 0 ≤ C) (hv : 2 ≤ v)
    (y : Fin (v+1) × Fin (v+1) → ℕ) (hsum : x ≤ ∑ a, y a)
    (hy : ∀ a, (y a : ℝ) ≤ Real.exp (C*(v:ℝ)^2/Real.log (3*(v:ℝ)))) :
    logCount x / Real.log 2 ≤ (C+2)/Real.log 2*(v:ℝ)^2/Real.log (v:ℝ) := by
  have L2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  let h := C*(v:ℝ)^2/Real.log (3*(v:ℝ))
  have hvR : (2:ℝ)≤v := by exact_mod_cast hv
  have hln : 0<Real.log (v:ℝ) := Real.log_pos (by linarith)
  have hl3 : Real.log (v:ℝ) ≤ Real.log (3*(v:ℝ)) :=
    Real.log_le_log (by linarith) (by linarith)
  have hc : (x:ℝ) ≤ ((v:ℝ)+1)^2*Real.exp h := by
    calc
      (x:ℝ) ≤ ∑ a, (y a:ℝ) := by exact_mod_cast hsum
      _ ≤ ∑ _a : Fin (v+1) × Fin (v+1), Real.exp h := Finset.sum_le_sum (fun a _ => hy a)
      _ = _ := by simp [nsmul_eq_mul,pow_two]
  have h0 : 0≤h := div_nonneg (mul_nonneg hC (sq_nonneg _)) (hln.le.trans hl3)
  have hp : (1:ℝ)≤((v:ℝ)+1)^2*Real.exp h :=
    one_le_mul_of_one_le_of_one_le (by nlinarith [sq_nonneg (v:ℝ)]) (Real.one_le_exp h0)
  have hl : logCount x ≤ 2*Real.log ((v:ℝ)+1)+h := by
    calc
      _ ≤ Real.log (((v:ℝ)+1)^2*Real.exp h) :=
        Real.log_le_log (zero_lt_one.trans_le (le_max_left _ _)) (max_le hp hc)
      _ = _ := by rw [Real.log_mul (by positivity) (Real.exp_pos _).ne',Real.log_exp,
        Real.log_pow]; norm_num
  have hpoly : Real.log ((v:ℝ)+1)*Real.log (v:ℝ) ≤ (v:ℝ)^2 := by
    have ha := Real.log_le_sub_one_of_pos (by linarith : 0<(v:ℝ)+1)
    have hb' := Real.log_le_sub_one_of_pos (by linarith : 0<(v:ℝ))
    exact (mul_le_mul (by linarith : Real.log ((v:ℝ)+1)≤v) (by linarith : Real.log (v:ℝ)≤v)
      hln.le (Nat.cast_nonneg _)).trans_eq (sq (v:ℝ)).symm
  have ht : h ≤ C*(v:ℝ)^2/Real.log (v:ℝ) :=
    div_le_div_of_nonneg_left (mul_nonneg hC (sq_nonneg _)) hln hl3
  have hx : 2*Real.log ((v:ℝ)+1) ≤ 2*(v:ℝ)^2/Real.log (v:ℝ) := by
    apply (le_div_iff₀ hln).mpr; linarith
  calc
    _ ≤ (2*(v:ℝ)^2/Real.log (v:ℝ)+C*(v:ℝ)^2/Real.log (v:ℝ))/Real.log 2 :=
      div_le_div_of_nonneg_right (hl.trans (add_le_add hx ht)) L2.le
    _ = _ := by ring

theorem log_three_gt_one : 1 < Real.log 3 := by
  have h := Real.lt_log_one_add_of_pos (x := 2) (by norm_num)
  norm_num at h
  exact h

theorem loglog_positive (n : ℕ) : 0 < Real.log (Real.log (3 + (n : ℝ))) :=
  Real.log_pos (log_three_gt_one.trans_le
    (Real.log_le_log (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])))

theorem rowGram_diag {m n : ℕ} (A : ZMat m n) (i : Fin m) :
    rowGram A i i = ∑ j, A i j ^ 2 := by
  simp [rowGram, Matrix.mul_apply, Matrix.transpose_apply, pow_two]

theorem entry_sq_le_diag {m n : ℕ} (A : ZMat m n) (i : Fin m) (j : Fin n) :
    A i j ^ 2 ≤ rowGram A i i := by
  rw [rowGram_diag]
  exact Finset.single_le_sum (fun k _ => sq_nonneg (A i k)) (Finset.mem_univ j)

theorem entry_mem_diag_interval {m n : ℕ} {G : ZMat m m} {A : ZMat m n}
    (h : A ∈ realizations m n G) (i : Fin m) (j : Fin n) :
    -G i i ≤ A i j ∧ A i j ≤ G i i := by
  change rowGram A = G at h
  have hd := entry_sq_le_diag A i j
  rw [h] at hd
  have ha := (Int.natAbs_le_self_sq (A i j)).trans hd
  have hn : -(A i j) ≤ ((A i j).natAbs : ℤ) := by
    simpa using (Int.le_natAbs (a := -(A i j)))
  exact ⟨by linarith, Int.le_natAbs.trans ha⟩

theorem realizations_finite (t n : ℕ) (G : ZMat t t) : (realizations t n G).Finite := by
  classical
  let M (i : Fin t) : ℤ := (G i i).natAbs
  let f : ((i : Fin t) → Fin n → ↥(Finset.Icc (-M i) (M i))) → ZMat t n :=
    fun X i j => (X i j).val
  apply (Set.finite_range f).subset
  intro A h
  change rowGram A = G at h
  have hb (i : Fin t) (j : Fin n) : (A i j).natAbs ≤ (G i i).natAbs := by
    have h₁ := entry_sq_le_diag A i j
    rw [h] at h₁
    exact_mod_cast ((Int.natAbs_le_self_sq (A i j)).trans h₁).trans Int.le_natAbs
  have hi (i : Fin t) (j : Fin n) : A i j ∈ Finset.Icc (-M i) (M i) := by
    apply Finset.mem_Icc.mpr
    have hd : ((A i j).natAbs : ℤ) ≤ M i := by exact Int.ofNat_le.mpr (hb i j)
    have hl : -(A i j) ≤ ((A i j).natAbs : ℤ) := by
      simpa using (Int.le_natAbs (a := -(A i j)))
    exact ⟨by linarith, Int.le_natAbs.trans hd⟩
  exact ⟨fun i j => ⟨A i j, hi i j⟩, rfl⟩

/-- The second bound of Theorem 3.1: for every `K ≥ 1` there is `C₂ > 0` with
`log max(1, |𝒜(G; t, n)|) ≤ C₂ n² / log(3n)` for all `1 ≤ t ≤ n` and every symmetric `G`
under the per-row cap. -/
@[expose]
def MultiscalePerRowBound : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ n t : ℕ, 1 ≤ n → 1 ≤ t → t ≤ n →
    ∀ G : ZMat t t, G.IsSymm → PerRowCap n G K →
      logCount (realizationCount t n G) ≤ C₂*(n : ℝ)^2 / Real.log (3*(n : ℝ))
end HadamardCount.Counting
