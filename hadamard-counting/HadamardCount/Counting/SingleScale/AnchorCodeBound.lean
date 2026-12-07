/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Counting.SingleScale.AnchorCodeCount

/-!
# The single-scale estimate

`anchorCodeEstimate` proves `AnchorCodeEstimate` with `anchorCode`. The squared
Frobenius norm of a realization of `G` is `tr G`, so a realization with squared
Frobenius norm at most `n²` has rows of total squared norm at most `n²`, and the
count for one anchor code applies.
-/

public section

namespace HadamardCount.SingleScale
open Counting

/-- `AnchorCodeEstimate` holds: `anchorCode` records the anchor rows, and each anchor code has
at most `anchorCodeFactor n b₀ R w` realizations of `G` with squared Frobenius norm at
most `n²`. -/
theorem anchorCodeEstimate : AnchorCodeEstimate := by
  intro n b R w hR hw hb
  let f := anchorCode (n := n) R w b hR hw hb
  refine ⟨f, fun _ _ _ => rfl, ?_⟩
  intro G τ
  let T : Set (ZMat n n) := {X | TraceCapNorm X ∧ X * X.transpose = G ∧ f X = τ}
  have hgeom := anchorCode_realizations_ncard_le hR hw hb G τ
  have hfin : T.Finite := hgeom.1
  have hbound : (T.ncard : ℝ) ≤ anchorCodeFactor n b R w := hgeom.2
  have hsub : anchorCodeRealizations f G τ ⊆ T := by
    intro X hX
    change natNormSq X ≤ n^2 ∧ rowGram X = G ∧ f X = τ at hX
    refine ⟨?_, hX.2.1, hX.2.2⟩
    apply traceCapNorm_of_trace (show X ∈ realizations n n G from hX.2.1)
    rw [← hX.2.1, ← natNormSq_cast]
    exact_mod_cast hX.1
  exact (Nat.cast_le.mpr (Set.ncard_le_ncard hsub hfin)).trans hbound

end HadamardCount.SingleScale
