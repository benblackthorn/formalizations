/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

import HadamardCount.Statements.PartialHadamard
public import HadamardCount.PartialHadamard.Survival.PhaseStep
import HadamardCount.PartialHadamard.Core

/-!
# The row process

The row process of Section 4.2 (`rowProcess`) starts with the empty sequence of mass one
and appends `1_n` with probability one. At positive height, every sequence of positive
mass forms a partial Hadamard matrix with first row `1_n`.

Under `ProcessExtensionHypotheses`, the conclusions of Lemma 4.2 apply along the process.
The sets of choices are nonempty where it continues, so it is a valid stopped process
(`rowProcess_valid`). At positive height the process continues only from a good partial
Hadamard matrix of height at most `t` with first row `1_n`. It takes the next row uniformly
from the extensions of that matrix. Lemma 4.2 bounds the exponential moment of that row.
At a stopped sequence, every jump weight is zero, so every longer sequence with that
prefix has zero mass.
Its incoming mass contributes to `lost` at that height. The article freezes the matrix
at the first failure for the supermartingale argument in Step 1 of Lemma 4.3.
-/

public section

namespace HadamardCount.PartialHadamard

open Matrix
open scoped BigOperators

/-- The conclusions of Lemma 4.2 for the good matrices that the process reaches at heights
`1 ≤ k ≤ t`: `L_k > 0`, `ext(A) ≥ L_k`, `E[e^(x·v)] ≤ 3 e^(‖v‖²)` for `‖v‖_∞ ≤ 1`, and
`E[e^(β(x·v)²)] ≤ 2.2` for `‖v‖ ≤ 1`, where `x` is uniform among the sign vectors orthogonal
to every row of `A`. -/
structure ProcessExtensionHypotheses {n t : ℕ} (nets : SupportedNets n t)
    (L : ℕ → ℝ) : Prop where
  positive : ∀ k : ℕ, 1 ≤ k → k ≤ t → 0 < L k
  lower : ∀ k (p : Path (Row n) k), 1 ≤ k → k ≤ t → processValid k p →
    IsGood nets (matrixOfWords p) → L k ≤ (extensionCount (matrixOfWords p) : ℝ)
  mgf : ∀ k (p : Path (Row n) k), 1 ≤ k → k ≤ t → processValid k p →
    IsGood nets (matrixOfWords p) → ∀ v : Fin n → ℝ, (∀ j, |v j| ≤ 1) →
    extensionAverage (matrixOfWords p) (fun x => Real.exp (extensionDot x v)) ≤
      3 * Real.exp (squaredNorm v)
  square : ∀ k (p : Path (Row n) k), 1 ≤ k → k ≤ t → processValid k p →
    IsGood nets (matrixOfWords p) → ∀ v : Fin n → ℝ, squaredNorm v ≤ 1 →
    extensionAverage (matrixOfWords p) (fun x => Real.exp (beta * (extensionDot x v)^2)) ≤
      netSumGrowth

/-- Given Lemma 4.2 along the row process, its sets of choices are nonempty where it
continues: at height `0` the choice is `1_n`, and a good matrix of height `1 ≤ k ≤ t` has
`ext(A) ≥ L_k > 0`. -/
theorem rowProcess_nonempty {n t : ℕ} (nets : SupportedNets n t) (L : ℕ → ℝ)
    (hL : ProcessExtensionHypotheses nets L) (k : ℕ) (p : Path (Row n) k)
    (h : (rowProcess nets).alive k p) : ((rowProcess nets).choices k p).Nonempty := by
  by_cases hk : k = 0
  · simp [rowProcess, processChoices, hk]
  · obtain ⟨ht, hp, hg⟩ := h.resolve_left hk
    have hk1 : 1 ≤ k := by omega
    have h0 : (0 : ℝ) < (extensionCount (matrixOfWords p) : ℝ) :=
      (hL.positive k hk1 ht).trans_le (hL.lower k p hk1 ht hp hg)
    change (processChoices k p).Nonempty
    rw [processChoices, ite_eq_right hk]
    apply Finset.card_pos.mp
    exact_mod_cast h0

/-- Given Lemma 4.2 along it, the row process is a valid stopped process. -/
theorem rowProcess_valid {n t : ℕ} (nets : SupportedNets n t) (L : ℕ → ℝ)
    (hL : ProcessExtensionHypotheses nets L) : (rowProcess nets).stopped.Valid :=
  (rowProcess nets).stopped_valid (rowProcess_nonempty nets L hL)

theorem matrixOfWords_snoc_castSucc {k n : ℕ} (p : Path (Row n) k) (x : Row n)
    (i : Fin k) (j : Fin n) :
    matrixOfWords (Fin.snoc p x) i.castSucc j = matrixOfWords p i j := by simp

theorem matrixOfWords_snoc_isPartialHadamard {k n : ℕ} {p : Path (Row n) k} {x : Row n}
    (hp : IsPartialHadamard k n (matrixOfWords p)) (hx : x ∈ extensionWords (matrixOfWords p)) :
    IsPartialHadamard (k + 1) n (matrixOfWords (Fin.snoc p x)) := by
  constructor
  · exact matrixOfWords_sign _
  · have hx' : ∀ i, ∑ j, matrixOfWords p i j * extensionSign (x j) = 0 := by
      exact (Finset.mem_filter.mp hx).2
    ext i j
    revert i j
    intro i
    refine Fin.lastCases ?_ (fun a => ?_) i
    · intro j
      refine Fin.lastCases ?_ (fun b => ?_) j
      · simp [Matrix.mul_apply]
      · have hb : (Fin.last k) ≠ b.castSucc := by
          intro h
          have he : k = b.val := congrArg Fin.val h
          exact (Nat.ne_of_lt b.isLt) he.symm
        simpa [Matrix.mul_apply, Matrix.one_apply, hb, mul_comm] using hx' b
    · intro j
      refine Fin.lastCases ?_ (fun b => ?_) j
      · simpa [Matrix.mul_apply] using hx' a
      · have h := congrArg (fun M : Matrix (Fin k) (Fin k) ℤ => M a b) hp.2
        simpa [Matrix.mul_apply, Matrix.one_apply] using h

theorem matrixOfWords_snoc_firstRow {k n : ℕ} {p : Path (Row n) k} (x : Row n)
    (hk : 0 < k) (hf : firstRowOnes hk (matrixOfWords p)) :
    firstRowOnes (show 0 < k + 1 by omega) (matrixOfWords (Fin.snoc p x)) := by
  intro j
  have hz : (⟨0, hk⟩ : Fin k).castSucc = (⟨0, by omega⟩ : Fin (k + 1)) := by
    apply Fin.ext
    rfl
  change matrixOfWords (Fin.snoc p x) (⟨0, by omega⟩ : Fin (k + 1)) j = 1
  rw [← hz, matrixOfWords_snoc_castSucc]
  exact hf j

private theorem one_path_isPartialHadamard {n : ℕ} (p : Path (Row n) 1)
    (hp : p (Fin.last 0) = onesRow n) :
    IsPartialHadamard 1 n (matrixOfWords p) ∧ firstRowOnes (by decide) (matrixOfWords p) := by
  have hall (i : Fin 1) (j : Fin n) : matrixOfWords p i j = 1 := by
    have hi : i = Fin.last 0 := Subsingleton.elim _ _
    change extensionSign (p i j) = 1
    rw [hi, hp]
    rfl
  refine ⟨⟨matrixOfWords_sign p, ?_⟩, fun j => hall _ j⟩
  ext i j
  have h : i = j := Subsingleton.elim _ _
  subst j
  simp [Matrix.mul_apply]

theorem process_valid_of_positive_mass {n t : ℕ} (nets : SupportedNets n t)
    {k : ℕ} (hk : 0 < k) (p : Path (Row n) k)
    (hp : 0 < mass (rowProcess nets).stopped k p) :
    processValid k p := by
  cases k with
  | zero => omega
  | succ k =>
    let U := rowProcess nets
    let q := Fin.init p
    let x := p (Fin.last k)
    have htransition : U.alive k q ∧ x ∈ U.choices k q := by
      by_contra hh
      have hj : uniformJump U k q x = 0 := restrict_of_false hh _
      change 0 < mass U.stopped k q * uniformJump U k q x at hp
      simp [hj] at hp
    have hsnoc : Fin.snoc q x = p := Fin.snoc_init_self _
    by_cases he : k = 0
    · subst k
      have hx : p (Fin.last 0) = onesRow n := by
        simpa [U, rowProcess, processChoices, x] using htransition.2
      obtain ⟨hR, hF⟩ := one_path_isPartialHadamard p hx
      exact ⟨hR, fun _ => hF⟩
    · have ht : processContinues nets k q := htransition.1
      obtain ⟨_, hq, _⟩ := ht.resolve_left he
      have hx : x ∈ extensionWords (matrixOfWords q) := by
        simpa [U, rowProcess, processChoices, he] using htransition.2
      rw [← hsnoc]
      refine ⟨matrixOfWords_snoc_isPartialHadamard hq.1 hx, fun _ => ?_⟩
      exact matrixOfWords_snoc_firstRow x (by omega) (hq.2 (by omega))

/-- At positive height, the jump-weighted sum from a continuing matrix `A` equals the
extension average over the sign vectors orthogonal to every row of `A`. -/
theorem process_step_average {n t : ℕ} (nets : SupportedNets n t) {k : ℕ} (hk : 0 < k)
    (p : Path (Row n) k) (hp : processContinues nets k p) (f : Row n → ℝ) :
    (∑ x, (rowProcess nets).stopped.jump k p x * f x) =
      extensionAverage (matrixOfWords p) f := by
  classical
  have hz : ¬ k = 0 := by omega
  change (∑ x, uniformJump (rowProcess nets) k p x * f x) = _
  simp only [uniformJump, rowProcess, processChoices, hz, ite_false, restrict, hp, true_and]
  simp_rw [ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  simp [extensionAverage, uniformAverage, div_eq_mul_inv, mul_comm]
  rw [Finset.sum_mul]

theorem process_step_mgf {n t : ℕ} (nets : SupportedNets n t) (L : ℕ → ℝ)
    (hL : ProcessExtensionHypotheses nets L) {k : ℕ} (hk : 0 < k)
    (p : Path (Row n) k) (hp : (rowProcess nets).stopped.alive k p)
    (v : Fin n → ℝ) (hv : ∀ j, |v j| ≤ 1) :
    (∑ x, (rowProcess nets).stopped.jump k p x * Real.exp (extensionDot x v)) ≤
      3 * Real.exp (squaredNorm v) := by
  have hp' : processContinues nets k p := hp
  obtain ⟨ht, hvalid, hgood⟩ := hp'.resolve_left (by omega)
  rw [process_step_average nets hk p hp' (fun x => Real.exp (extensionDot x v))]
  exact hL.mgf k p hk ht hvalid hgood v hv

end HadamardCount.PartialHadamard
