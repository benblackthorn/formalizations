/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Statements.Counting
public import HadamardCount.Counting.SingleScale.SquareSingleScale
import HadamardCount.Counting.SingleScale.TraceCap
import HadamardCount.Counting.SingleScale.PerRow
import HadamardCount.Counting.SingleScale.SignedClause

/-!
# Theorem 3.3 from the single-scale estimate

`AnchorCodeEstimate` gives the trace-cap bound, the per-row bound and Theorem 3.3
(`singleScaleBound_of_estimate`), whose constant is the maximum of the trace-cap and per-row
constants. The sign bound follows from the per-row bound, since a sign realization of `G`
has `G i i = n`.
-/

public section

namespace HadamardCount.Counting

/-- `AnchorCodeEstimate` gives the first bound of Theorem 3.3. -/
theorem singleScaleTraceCapBound_of_estimate
    (H : SingleScale.AnchorCodeEstimate) : SingleScaleTraceCapBound :=
  full_trace_of_square (SingleScale.squareTraceCap_of_estimate H)
/-- `AnchorCodeEstimate` gives the per-row bound of Theorem 3.3. -/
theorem singleScalePerRowBound_of_estimate
    (H : SingleScale.AnchorCodeEstimate) : SingleScalePerRowBound :=
  singleScalePerRowBound_of_coded (SingleScale.coded_single H)

/-- `AnchorCodeEstimate` gives Theorem 3.3 with the maximum of the trace-cap and per-row
constants. -/
theorem singleScaleBound_of_estimate (H : SingleScale.AnchorCodeEstimate) : SingleScaleBound := by
  intro K hK
  obtain ⟨T,hT,htot⟩ := singleScaleTraceCapBound_of_estimate H K hK
  obtain ⟨F,hF,hrow⟩ := singleScalePerRowBound_of_estimate H K hK
  refine ⟨max T F, lt_of_lt_of_le hT (le_max_left _ _), ?_⟩
  intro n t hn ht htn G hs hcap
  have hrate : 0 ≤ singleScaleTraceCapRate n :=
    div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  have hrow' := hrow n t hn ht htn G hs
  have trace := (htot n t hn ht htn G hs hcap.1 hcap.2).trans
    (mul_le_mul_of_nonneg_right (le_max_left T F) hrate)
  have sign := (signLog_of_rowBound hK hF.le G hrow').trans
    (mul_le_mul_of_nonneg_right (le_max_right T F) (singleScaleRate_nonneg n))
  have perRow := fun hr : PerRowCap n G K => (hrow' hr).trans
    (mul_le_mul_of_nonneg_right (le_max_right T F) (singleScaleRate_nonneg n))
  simpa only [singleScaleTraceCapRate,singleScaleRate,mul_assoc,
    mul_div_assoc] using And.intro trace (And.intro sign perRow)

end HadamardCount.Counting
