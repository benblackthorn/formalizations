/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Counting.SingleScale.SingleScaleBounds
import HadamardCount.Counting.SingleScale.AnchorCodeBound

/-!
# The single-scale bound of Theorem 3.3

`single_scale_bound` is Theorem 3.3, the single-scale bound. Under the trace cap the
Lean proof records the large entries of the anchors in a sparse table; under the
per-row cap it pads to a square matrix and uses binary codes for rows of bounded
squared norm. A sign realization of `G` has `G i i = n`, so the per-row bound, with
its constant, also gives the sign bound.
-/

public section

namespace HadamardCount.Counting

/-- The first bound of Theorem 3.3, under the trace cap. -/
theorem single_scale_trace_cap_bound : SingleScaleTraceCapBound :=
  singleScaleTraceCapBound_of_estimate SingleScale.anchorCodeEstimate

/-- Theorem 3.3. For every `K ≥ 1` there is `C₁ > 0` such that for `n ≥ 2`,
`1 ≤ t ≤ n` and symmetric `G` with `0 ≤ tr G ≤ K² n²`:
`log max(1, |𝒜(G; t, n)|) ≤ C₁ n² (log log(3 + n))² / log(3 + n)`; the sign
realizations of `G` obey the bound `C₁ n² log log(3 + n) / log(3 + n)`; and under the
per-row cap so does `log max(1, |𝒜(G; t, n)|)`. -/
theorem single_scale_bound : SingleScaleBound :=
  singleScaleBound_of_estimate SingleScale.anchorCodeEstimate

end HadamardCount.Counting
