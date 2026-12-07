/- Modified for the Hadamard counting supplement. This file omits declarations
   outside the proof and verification closure. See the package's PROVENANCE.md. -/
-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

open scoped Real
set_option autoImplicit false

namespace Submission.TFacts

/-- The real logarithm of a natural number is nonnegative. Lean uses `Real.log 0 = 0`. -/
lemma log_nat_nonneg (n : ℕ) : 0 ≤ Real.log (n : ℝ) := by
  by_cases hn : n = 0
  · subst n
    simp
  · exact Real.log_nonneg (by exact_mod_cast (Nat.succ_le_iff.mpr (Nat.pos_of_ne_zero hn)))

/-- t := 10 * (log n + 2) is ≥ 20 (hence positive) for every n. -/
lemma t_ge_twenty (n : ℕ) : 20 ≤ 10 * (Real.log (n : ℝ) + 2) := by
  nlinarith [log_nat_nonneg n]

/-- t is positive. -/
lemma t_pos (n : ℕ) : 0 < 10 * (Real.log (n : ℝ) + 2) := by
  linarith [t_ge_twenty n]


/-- log 1 = 0, so t = 20 at n = 1. -/
lemma t_eq_twenty_one : 10 * (Real.log (1 : ℝ) + 2) = 20 := by
  rw [Real.log_one]
  norm_num




end Submission.TFacts
