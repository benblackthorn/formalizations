module

/- Adapted from OpenAI Math (Apache-2.0), d8a83e95f. Changes listed in PROVENANCE.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs

/-! # The crossing rule

Interface from tree-like spectral comparison to the diagonal argument.
`CrossingRule` would asymptotically resolve a pair of crossing wires to
non-crossing wires, preserving maximum port load, up to modular and absolute
error. `NoCrossing` asserts the failure of that rule.

This four-terminal replacement is the modular analogue of the one in
Section "The four-point condition and planar tree decompositions" of
OpenAI, *Exponential approximate stabilizer rank and Pauli tests for
product states*. For the modular wire comparison cf. the Wire Templates
lemma and its use in OpenAI, *Robust Euclidean Tensor Costs and Coefficient
Lower Bounds for Arithmetic Circuits*.
-/

public section

noncomputable section

open Filter

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Crossing

/-- Colors of a wire of bit width `w`. -/
abbrev Label (w : ℕ) := Fin (2 ^ w)

/-- A local array at one terminal, meeting internal wires of widths `u` and `v`. -/
abbrev Table (w u v : ℕ) := Label w → Label u → Label v → ℤ

/-- One summand of a wire replacement. -/
structure Term (w : ℕ) where
  /-- The shared bit width of the internal wires joining terminals 1 to 2 and 3 to 4. -/
  u : ℕ
  /-- The shared bit width of the internal wires joining terminals 2 to 3 and 1 to 4. -/
  v : ℕ
  width : u + v ≤ w
  /-- The integer table at terminal 1, indexed by its external
  color and the colors on edges 12 and 14. -/
  t₁ : Table w u v
  /-- The integer table at terminal 2, indexed by its external
  color and the colors on edges 12 and 23. -/
  t₂ : Table w u v
  /-- The integer table at terminal 3, indexed by its external
  color and the colors on edges 34 and 23. -/
  t₃ : Table w u v
  /-- The integer table at terminal 4, indexed by its external
  color and the colors on edges 34 and 14. -/
  t₄ : Table w u v
  /-- The integer exponent `e` that scales the term's contraction by `2^e`. -/
  e : ℤ

/-- Contract around the square 1-2-3-4. -/
@[expose]
def Term.contract {w} (t : Term w) (x₁ x₂ x₃ x₄ : Label w) : ℤ :=
  ∑ i, ∑ j, ∑ a, ∑ b,
    t.t₁ x₁ i b * t.t₂ x₂ i a * t.t₃ x₃ j a * t.t₄ x₄ j b

/-- Exponential bound with rate `C` on the heights used in this replacement. -/
@[expose]
def Term.Small {w} (t : Term w) (C : ℕ) : Prop :=
  |t.e| ≤ (C * w : ℕ) ∧
  (∀ x i a, |t.t₁ x i a| ≤ 2 ^ (C * w)) ∧
  (∀ x i a, |t.t₂ x i a| ≤ 2 ^ (C * w)) ∧
  (∀ x i a, |t.t₃ x i a| ≤ 2 ^ (C * w)) ∧
  (∀ x i a, |t.t₄ x i a| ≤ 2 ^ (C * w))

end Crossing

open Crossing

/-- Asymptotically at all widths, one can resolve a crossing at any
precision rate `A` and (positive) term count exponent `1/D`. The height
rate `C` is allowed to depend on both. -/
@[expose]
def CrossingRule : Prop :=
  ∀ A D : ℕ, 0 < D → ∃ C : ℕ, ∀ᶠ w : ℕ in atTop,
    ∃ (r : ℕ) (t : Fin r → Term w),
      r ≤ 2 ^ (w / D) ∧
      (∀ i, (t i).Small C) ∧
      ∀ x₁ x₂ x₃ x₄ : Label w, ∃ z : ℤ,
        |(if x₁ = x₃ ∧ x₂ = x₄ then (1 : ℝ) else 0)
         - (∑ i, (2 : ℝ) ^ (t i).e * ↑((t i).contract x₁ x₂ x₃ x₄))
         - 2 ^ (A * w) * z| ≤ (2 ^ (A * w))⁻¹

/-- The proposition class asserting that the asymptotic `CrossingRule` fails. -/
class NoCrossing : Prop where
  impossible : ¬ CrossingRule

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
