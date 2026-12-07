/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Counting.CountingRealizations
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The rates of Theorem 3.3 and the bounds of its proof

The two rates of Theorem 3.3, and the statements of the trace-cap bound, of the per-row
bound, and of the trace-cap bound for square matrices with `tr G ≤ n²`, which the
proof of Theorem 3.3 combines.
-/

public section

namespace HadamardCount.Counting

/-- The rate `n² (log log(3 + n))² / log(3 + n)` of Theorem 3.3 under the trace cap. -/
@[expose]
noncomputable def singleScaleTraceCapRate (n : ℕ) : ℝ :=
  (n:ℝ)^2*(Real.log (Real.log (3+(n:ℝ))))^2/Real.log (3+(n:ℝ))
/-- The rate `n² log log(3 + n) / log(3 + n)` of Theorem 3.3 under the per-row cap and for
sign realizations. -/
@[expose]
noncomputable def singleScaleRate (n : ℕ) : ℝ :=
  (n:ℝ)^2*Real.log (Real.log (3+(n:ℝ)))/Real.log (3+(n:ℝ))

/-- The first bound of Theorem 3.3: for every `K ≥ 1` there is `C > 0` with
`log max(1, |𝒜(G; t, n)|) ≤ C n² (log log(3 + n))² / log(3 + n)` for `n ≥ 2`,
`1 ≤ t ≤ n` and every symmetric `G` with `0 ≤ tr G ≤ K² n²`. -/
@[expose]
def SingleScaleTraceCapBound : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, 0<C ∧ ∀ n t : ℕ, 2≤n → 1≤t → t≤n →
    ∀ G : ZMat t t, G.IsSymm → 0≤Matrix.trace G →
      ((Matrix.trace G : ℤ):ℝ)≤K^2*(n:ℝ)^2 →
      logCount (realizationCount t n G) ≤ C*singleScaleTraceCapRate n
/-- The per-row bound of Theorem 3.3: for every `K ≥ 1` there is `C > 0` with
`log max(1, |𝒜(G; t, n)|) ≤ C n² log log(3 + n) / log(3 + n)` for `n ≥ 2`, `1 ≤ t ≤ n`
and every symmetric `G` under the per-row cap. -/
@[expose]
def SingleScalePerRowBound : Prop :=
  ∀ K : ℝ, 1 ≤ K → ∃ C : ℝ, 0<C ∧ ∀ n t : ℕ, 2≤n → 1≤t → t≤n →
    ∀ G : ZMat t t, G.IsSymm → PerRowCap n G K →
      logCount (realizationCount t n G) ≤ C * singleScaleRate n
/-- The trace-cap bound for square matrices: `log max(1, |𝒜(G; n, n)|) ≤
C n² (log log(3 + n))² / log(3 + n)` for `n ≥ 2` and every `G` with `0 ≤ tr G ≤ n²`. -/
@[expose]
def SquareTraceCap : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, 2≤n → ∀ G : ZMat n n,
    0≤Matrix.trace G → ((Matrix.trace G : ℤ):ℝ)≤(n:ℝ)^2 →
    logCount (realizationCount n n G) ≤ C*singleScaleTraceCapRate n

end HadamardCount.Counting
