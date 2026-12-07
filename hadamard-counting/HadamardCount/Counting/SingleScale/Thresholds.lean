/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

import HadamardCount.Counting.SingleScale.CodeScalar
public import HadamardCount.Counting.SingleScale.AnchorCodes

/-!
# The scale and thresholds of the single-scale proof at large orders

For large `n` (`LargeOrder n`), the choices `L = log(n + 3)`, `ℓ = log L`, `R = L²`,
`w = L / 10` and `b₀ = ⌊L / (10ℓ)⌋` of Step 1 of the proof of Theorem 3.3 give `R > 1`,
`w > 0`, `b₀ ≥ 1`, at most `40 n ℓ / L` anchors (`anchor_bound`), and the bound
`2^{1000 n² ℓ / L}` on the number of anchor codes times `anchorCodeFactor`
(`scale_costs`).
-/

public section

namespace HadamardCount.SingleScale
open Real CodeCountArithmetic
open scoped Real BigOperators

/-- For large `n`, the choices of Step 1 of the proof of Theorem 3.3 satisfy `R > 1`, `w > 0`,
`b₀ ≥ 1` and `S ≤ 40 n ℓ / L`, and `(S + 1) (n 2ⁿ)^S · anchorCodeFactor n b₀ R w` is at most
`2^{1000 n² ℓ / L}`. -/
theorem scale_costs {n : ℕ} (hn : LargeOrder n) :
    let L := Real.log ((n:ℝ)+3)
    let ℓ := Real.log L
    let R := L^2
    let w := L/10
    let b₀ := Nat.floor (L/(10*ℓ))
    let S := n/b₀+Nat.floor ((n:ℝ)*Real.log R/w)
    1<R ∧ 0<w ∧ 1≤b₀ ∧ (S:ℝ) ≤ 40*(n:ℝ)*ℓ/L ∧
      ((S:ℝ)+1)*((n:ℝ)*(2:ℝ)^n)^S*anchorCodeFactor n b₀ R w ≤
        (2:ℝ)^(1000*(n:ℝ)^2*ℓ/L) := by
  obtain ⟨h0,h1,h2,h3,h4⟩ := hn
  dsimp only
  refine ⟨by nlinarith,by linarith,?_,anchor_bound h1 h2 h3 rfl rfl,?_⟩
  · apply Nat.le_floor; rw [le_div_iff₀ (by positivity)]; push_cast; linarith
  · exact code_scalar_bound h0 h1 h2 h3 h4 rfl rfl

end HadamardCount.SingleScale
