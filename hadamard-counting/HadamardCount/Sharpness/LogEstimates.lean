/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Growth of `log n`

`log n → ∞`, and `(log n)² ≤ ε n` for every `ε > 0` and every large `n`. The parameters of
both parts of Proposition 4.1 are chosen with these limits.
-/

public section

namespace HadamardCount.Sharpness

open Filter Real
open scoped Topology BigOperators

theorem tendsto_natLog_atTop : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem eventually_natLog_ge (x : ℝ) : ∀ᶠ n : ℕ in atTop, x ≤ Real.log (n : ℝ) :=
  tendsto_natLog_atTop.eventually (eventually_ge_atTop x)

theorem eventually_natLogSq_small (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ^ 2 ≤ ε * (n : ℝ) := by
  have h := (Real.isLittleO_pow_log_id_atTop (n := 2)).def hε
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h] with n hn
  change ‖Real.log (n : ℝ) ^ 2‖ ≤ ε * ‖(n : ℝ)‖ at hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (Real.log (n : ℝ))),
    abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at hn
  exact hn

end HadamardCount.Sharpness
