/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Counting.SingleScale.TraceCap
public import HadamardCount.Counting.CodedRows
import HadamardCount.Counting.PaddedRows

/-!
# The per-row bound of Theorem 3.3 from the count for coded rows

A `t × n` realization under the per-row cap pads to a square matrix of order
`(⌈K²⌉ + 5) n` with coded rows, so a bound for coded rows at every order gives the
per-row bound of Theorem 3.3.
-/

public section

namespace HadamardCount.Counting

/-- If for some `C > 0` every `G` of order `n ≥ 2` has
`log max(1, codedCount n G) ≤ C n² log log(3 + n) / log(3 + n)`, the per-row bound of
Theorem 3.3 holds. -/
theorem singleScalePerRowBound_of_coded (H : ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, 2≤n →
    ∀ G : ZMat n n, logCount (codedCount n G) ≤ C*singleScaleRate n) : SingleScalePerRowBound := by
  obtain ⟨C,hC,H⟩ := H
  intro K hK
  let q := Nat.ceil (K^2)+4
  let c := q+1
  have hc : 1≤c := by dsimp [c]; omega
  obtain ⟨D,hD,hd⟩ := dilation_loglog c hc
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro n t hn _ht ht G _hg hcap
  let N := n+q*n
  have he : N=c*n := by change n+q*n=(q+1)*n; ring
  have hpad : realizationCount t n G ≤ codedCount N (Sharpness.padGram (n := N) G) :=
    paddedCount_le (by omega) ht hcap
  calc
    logCount (realizationCount t n G) ≤ _ := logCount_mono hpad
    _ ≤ C*singleScaleRate N := H N (by dsimp [N]; omega) _
    _ ≤ C*(D*singleScaleRate n) := mul_le_mul_of_nonneg_left (he ▸ (hd n hn).1) hC.le
    _ = _ := by ring

end HadamardCount.Counting
