/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Counting.PaddedRows
import HadamardCount.Counting.PaddedPerRowArithmetic

/-!
# The second bound of Theorem 3.1 from the count for coded rows

`CodedSquareBound` is the bound `2^{C n² / log(n + 2)}` on the realizations of `G`
with coded rows, for every `n` and `G`. It gives the second bound of Theorem 3.1 by
padding (`multiscalePerRowBound_of_coded`), and the second bound of Theorem 3.1 bounds
every set of realizations of `n I_n` (`diagonal_families_of_multiscalePerRowBound`).
-/

public section

namespace HadamardCount.Counting

open Real Matrix
open scoped Real

/-- The bound `2^{C n² / log(n + 2)}` on the realizations of `G` with coded rows, for every
`n` and every `G`. -/
@[expose]
def CodedSquareBound : Prop := ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ G : ZMat n n,
    (codedCount n G : ℝ) ≤ (2:ℝ) ^ (C*(n:ℝ)^2 / Real.log ((n:ℝ)+2))

/-- The count for coded rows gives the second bound of Theorem 3.1. Let `K ≥ 1` and
`1 ≤ t ≤ n`. Suppose that `G` is symmetric and every diagonal entry is at most `K²n`.
Each `t × n` realization pads to a matrix of order `(⌈K²⌉ + 5) n` with coded rows.
The bound uses `C₂(K) = log 2 · C (⌈K²⌉ + 5)²`. -/
theorem multiscalePerRowBound_of_coded (hcoded : CodedSquareBound) : MultiscalePerRowBound := by
  obtain ⟨C, hC, hambient⟩ := hcoded
  intro K hK
  let c := Nat.ceil (K^2) + 5
  have hc5 : 5 ≤ c := by dsimp [c]; omega
  refine ⟨Real.log 2 * C * (c:ℝ)^2, by positivity, ?_⟩
  intro n t hn _ht1 ht G _hs hcap
  let N := n + (Nat.ceil (K^2)+4)*n
  have hN : N=c*n := by dsimp [N,c]; ring
  have him : realizationCount t n G ≤ codedCount N (Sharpness.padGram (n := N) G) :=
    paddedCount_le hn ht hcap
  exact logCount_coded_linear_padding hn hc5 hN hC.le
    ((Nat.cast_le.mpr him).trans (hambient N (Sharpness.padGram (n := N) G)))

/-- Under the second bound of Theorem 3.1, every set `S` of realizations of `n I_n` has
`log max(1, |S|) ≤ C n² / log(3n)` for `n ≥ 2`. -/
theorem diagonal_families_of_multiscalePerRowBound (hperRow : MultiscalePerRowBound) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2 ≤ n → ∀ S : Set (ZMat n n),
      S ⊆ realizations n n ((n : ℤ) • (1 : ZMat n n)) →
      logCount S.ncard ≤ C * (n : ℝ)^2 / Real.log (3 * (n : ℝ)) := by
  obtain ⟨C, hC, h⟩ := hperRow 1 le_rfl
  refine ⟨C, hC, ?_⟩
  intro n hn S hS
  let G : ZMat n n := (n : ℤ) • (1 : ZMat n n)
  have hs : G.IsSymm := Matrix.isSymm_one.smul (n : ℤ)
  have hc : PerRowCap n G 1 := by
    intro i
    change (((n : ℤ) • ((1 : ZMat n n) i i) : ℤ) : ℝ) ≤ (1 : ℝ)^2 * n
    simp
  have hcount : S.ncard ≤ realizationCount n n G :=
    Set.ncard_le_ncard hS (realizations_finite _ _ _)
  calc
    logCount S.ncard ≤ logCount (realizationCount n n G) :=
      Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
        (max_le_max_left _ (Nat.cast_le.mpr hcount))
    _ ≤ _ := h n n (by omega) (by omega) le_rfl G hs hc

end HadamardCount.Counting
