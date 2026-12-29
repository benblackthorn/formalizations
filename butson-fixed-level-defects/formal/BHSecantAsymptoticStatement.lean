module

public import BHTranspositionStatement
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Perm
public import Mathlib.NumberTheory.Divisors

/-! Limits over the cofinite filter on the primes let the alphabet vary.
The maximum runs over every choice of the exceptional permutation. -/

public section

namespace Butson.Secant

open Equiv Filter BHT10Inversion
open scoped Topology

noncomputable section

/-- Difference of the two full counts. -/
@[expose] def gap {p : ℕ} [Fact p.Prime] (π : Perm (ZMod p)) : ℕ :=
  realCount π - rationalCount π

/-- The largest gap in the one-permutation family at the given prime. -/
@[expose] def maximumGap (p : ℕ) [Fact p.Prime] : ℕ :=
  Finset.univ.sup (fun π : Perm (ZMod p) => gap π)

/-- The transposition's two full counts as functions of a varying prime. -/
@[expose] def swapCounts (p : Nat.Primes) : ℕ × ℕ :=
  let π : Perm (ZMod p.val) := swap 0 1
  (@realCount p.val ⟨p.property⟩ π, @rationalCount p.val ⟨p.property⟩ π)

/-- The same counts after subtracting the row and column phases. -/
@[expose] def swapDephased (p : Nat.Primes) : ℕ × ℕ :=
  let a := 2 * p.val ^ 2 - 1
  ((swapCounts p).1 - a, (swapCounts p).2 - a)

/-- Divisor bounds for the sum of the gcds, including the term at residue zero. -/
@[expose] def GammaEstimate : Prop :=
  (∀ n : ℕ,
    gamma n ≤ n * n.divisors.card ∧
    (n : ℝ) * n.divisors.card ≤ 2 * n * Real.sqrt n) ∧
  Tendsto (fun n : ℕ => (gamma n : ℝ) / (n : ℝ) ^ 2) atTop (𝓝 0)

/-- Pointwise bounds on both local counts and on the largest full gap. -/
@[expose] def GapBound : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], Odd p →
    (∀ π : Perm (ZMod p), (∀ c, b π c ≤ p ∧ 1 ≤ m π c) ∧ gap π ≤ maximumGap p) ∧
    maximumGap p ≤ p * (p - 1) * (p - 2)

/-- Cubic growth of the transposition gap and the maximum, and both vanishing shares. -/
@[expose] def PrimeLimits : Prop :=
  Tendsto (fun p : Nat.Primes => ((swapCounts p).1 : ℝ) / (p.val : ℝ) ^ 3)
    cofinite (𝓝 1) ∧
  Tendsto (fun p : Nat.Primes => ((swapCounts p).2 : ℝ) / (p.val : ℝ) ^ 3)
    cofinite (𝓝 0) ∧
  Tendsto (fun p : Nat.Primes => ((swapCounts p).2 : ℝ) / (swapCounts p).1)
    cofinite (𝓝 0) ∧
  Tendsto (fun p : Nat.Primes => ((swapDephased p).2 : ℝ) / (swapDephased p).1)
    cofinite (𝓝 0) ∧
  Tendsto (fun p : Nat.Primes =>
    ((@gap p.val ⟨p.property⟩ (swap 0 1)) : ℝ) / (p.val : ℝ) ^ 3) cofinite (𝓝 1) ∧
  Tendsto (fun p : Nat.Primes =>
    ((@maximumGap p.val ⟨p.property⟩) : ℝ) / (p.val : ℝ) ^ 3) cofinite (𝓝 1)

end

end Butson.Secant
