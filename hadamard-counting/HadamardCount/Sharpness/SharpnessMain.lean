/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Statements.Counting
import HadamardCount.Sharpness.BlockFamilies
import HadamardCount.Sharpness.SharpnessRealizations
import HadamardCount.Sharpness.IntegerPigeonhole
import HadamardCount.Sharpness.SignParameters
import HadamardCount.Sharpness.SignPigeonhole
import HadamardCount.Sharpness.TraceCapParameters
import Mathlib.LinearAlgebra.Matrix.Symmetric

/-!
# Proposition 4.1

This file proves both parts of Proposition 4.1, which `HadamardCount.Statements.Counting`
states. `singular_gram_lower_bound` proves Part (1), `SingularGramLowerBound`: for every
large `n` there is a singular Gram matrix `G = FFᵀ + PG₀Pᵀ` of rank at most
`n / (c₀ log n)` with at least `2^(c₀ n² / log n)` sign realizations `[F | PA]`.
`trace_cap_lower_bound` proves Part (2), `TraceCapLowerBound`: a Gram matrix
`G = diag(G₀, 0)` of rank `s < n` with `tr G ≤ n²` and at least
`exp(n² (log log n)² / (80 log n))` realizations.
-/

public section

namespace HadamardCount.Sharpness

open Filter Real Matrix
open scoped Topology BigOperators

/-- Proposition 4.1(1). There are `c₀ > 0` and `n₀` such that for every `n ≥ n₀`, with
`b = ⌈log₂ n⌉`, `m = n - b` and `r = ⌊2m / log₂ m⌋`, there are an `n × b` sign matrix `F`
with distinct rows, a surjective row selection `p : [n] → [r]` and `G₀ = A₀A₀ᵀ` for an
`r × m` sign matrix `A₀` such that `G = FFᵀ + PG₀Pᵀ` is symmetric, has rank less than `n` and
at most `n / (c₀ log n)`, and has at least `2^(c₀ n² / log n)` sign realizations `[F | PA]`.
Each of them has distinct rows. -/
theorem singular_gram_lower_bound : SingularGramLowerBound := by
  let c := Real.log 2 / 48
  have hc : 0 < c := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have hlog2 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hconstant : (1 + 4 * Real.log 2) * c ≤ 1 := by
    calc
      _ ≤ 5 * c := mul_le_mul_of_nonneg_right (by linarith) hc.le
      _ ≤ 1 := by dsimp [c]; linarith
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp eventually_signEstimates
  refine ⟨c, hc, n₀, ?_⟩
  intro n hn
  let h := hn₀ n hn
  let m := singularM n
  have hm : (0 : ℝ) < m := by exact_mod_cast (by have := h.cols_pos; omega : 0 < m)
  let u := (m : ℝ) ^ ((1 : ℝ) / 3)
  have hu : 0 < u := Real.rpow_pos_of_pos hm _
  have hu3 : u^3 = (m : ℝ) := by
    dsimp [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm.le]
    norm_num
  obtain ⟨Q, S, hS0, hS, hf⟩ := exists_sign_gram_realizations
    (r := singularR n) h.cols_pos hu hu3
  have hrn : singularR n ≤ n := by have := h.rows_lt; omega
  obtain ⟨F,p,G,T,hF,hFi,hp,hG,hrG,hcard,hT⟩ :=
    exists_sign_block_family h.cols h.indices h.rows_pos hrn hS
  have hcardS := Finset.card_pos.mpr hS0
  obtain ⟨A₀, hA₀⟩ := hS0
  have hGsymm : G.IsSymm := by
    have hAG : rowGram (signBlock h.cols F p A₀) = G := by
      rw [signBlock_gram, (hS A₀ hA₀).2, ← hG]
    rw [← hAG]
    exact Matrix.isSymm_mul_transpose_self (signBlock h.cols F p A₀)
  refine ⟨h.cols, F, p, Q, G, hF, hFi, hp, ⟨A₀, hS A₀ hA₀⟩, hG, hGsymm,
    ⟨hrG.trans_lt h.rows_lt, ?_⟩, ?_, ?_⟩
  · apply (le_div_iff₀ (mul_pos hc h.log_pos)).mpr
    have hrank : (intRank G : ℝ) * Real.log (n : ℝ) ≤
        (1 + 4 * Real.log 2) * (n : ℝ) :=
      (le_div_iff₀ h.log_pos).mp (le_trans (by exact_mod_cast hrG) h.rank_bound)
    calc
      _ = ((intRank G : ℝ) * Real.log (n : ℝ)) * c := by ring
      _ ≤ ((1 + 4 * Real.log 2) * (n : ℝ)) * c := mul_le_mul_of_nonneg_right hrank hc.le
      _ = ((1 + 4 * Real.log 2) * c) * (n : ℝ) := by ring
      _ ≤ _ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hconstant (Nat.cast_nonneg n)
  · have hs := sign_rate_from_realizations h hu hu3 hcardS hf
    refine hs.trans ?_
    rw [← hcard]
    exact_mod_cast card_le_signBlockRealizations_ncard h.cols F p G T hT
  · rintro H ⟨_, A, _, rfl⟩
    exact signBlock_distinct h.cols hFi p A

/-- Proposition 4.1(2). For every large `n`, with `s = ⌊n log log n / (4 log n)⌋`, there is
an `s × s` integer matrix `G₀` such that
`G = diag(G₀, 0)` is symmetric of rank exactly `s < n`, has `tr G ≤ n²`, and has at
least `exp(n² (log log n)² / (80 log n))` realizations as an `n × n` integer matrix. -/
theorem trace_cap_lower_bound : TraceCapLowerBound := by
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.mp eventually_traceCapEstimates
  refine ⟨n₀, ?_⟩
  intro n hn
  let h := hn₀ n hn
  obtain ⟨b,hb,hlarge,hlogb⟩ := trace_cap_lower_count_from_shell h
  obtain ⟨e,he,Q,S,hS0,hS,hf⟩ := exists_shell_realizations h.box_normSq hb hlarge
  have hrn := h.rows_lt.le
  obtain ⟨G,T,hG,hrG,htr,hcard,hT⟩ := exists_integer_padded_family hrn hS0 hS
  have htrace : G.trace ≤ (n : ℤ)^2 := by
    rw [htr]
    exact_mod_cast (Nat.mul_le_mul_left (traceCapS n) he |>.trans h.trace_normSq)
  have hcardS := Finset.card_pos.mpr hS0
  obtain ⟨A₀, hA₀⟩ := hS0
  have hGsymm : G.IsSymm := by
    have hAG : rowGram (padZeroRows A₀) = G := by
      rw [rowGram_padZeroRows, (hS A₀ hA₀).2.2, ← hG]
    rw [← hAG]
    exact Matrix.isSymm_mul_transpose_self (padZeroRows A₀)
  refine ⟨Q,G,hG,hGsymm,hrG,hrG.trans_lt h.rows_lt,htrace, ?_⟩
  have hs := rate_from_integer_shell h hb hcardS hlogb hf
  refine hs.trans ?_
  rw [← hcard]
  exact_mod_cast card_le_realizations_ncard G T (fun H hH => (hT H hH).1)

end HadamardCount.Sharpness
