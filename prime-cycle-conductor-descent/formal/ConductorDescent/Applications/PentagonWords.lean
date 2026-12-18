module

public import Mathlib.Data.ZMod.Basic

/-!
# Completed counts at alphabet order five times q

The time group is written additively. Two exponents label
the same pentagon precisely when multiplication by five gives
the same exponent. The lag-zero term is included by subtracting
the twenty-five copies of zero contributed by each completed row.
-/

public section

namespace ConductorDescent.Pentagon

/-- Full exponents in the chosen alphabet. -/
abbrev Digit (q : ℕ) := ZMod (5*q)

/-- A row of twenty-four exponents. -/
abbrev Word (q : ℕ) := ZMod 24 → Digit q

variable {q : ℕ}

/-- Unit mass at zero. -/
@[expose]
def mark {X : Type} [Zero X] [DecidableEq X] (x : X) : ℕ := if x = 0 then 1 else 0

/-- Number of occurrences of digit d on a physical row. -/
@[expose]
def number (u : Word q) (d : Digit q) : ℕ := ∑ i, if u i = d then 1 else 0

/-- The corrected count at a lag, including the correction at lag zero. -/
@[expose]
def level (u : Word q) (t : ZMod 24) (d : Digit q) : ℤ :=
  (↑(number (fun i => u i-u (i-t)) d + mark d) : ℤ) -
    25 * (mark t : ℤ) * (mark d : ℤ)

/-- The completed row has constant multiplicity on each label. -/
@[expose]
def Complete (u : Word q) : Prop :=
  ∀ d e, 5*d = 5*e → number u d + mark d = number u e + mark e

/-- The two completed counts add to a constant on any pentagon. -/
@[expose]
def Pooled (u v : Word q) : Prop :=
  ∀ t d e, 5*d = 5*e → level u t d + level v t d = level u t e + level v t e

/-- Only the distinguished label occurs. -/
@[expose]
def Pure (u : Word q) : Prop := ∀ i, 5*u i = 0

/-- Sufficiency of the integer constraints for the desired purity. -/
@[expose]
def Criterion (q : ℕ) : Prop :=
  ∀ u v : Word q, Complete u → Complete v → Pooled u v → Pure u ∧ Pure v

theorem level_zero (u : Word q) (d : Digit q) : level u 0 d = 0 := by
  by_cases hd : d = 0
  · subst d
    simp only [level, number, mark, sub_zero, sub_self, ite_true, Finset.sum_const,
      Finset.card_univ, ZMod.card, smul_eq_mul]
    decide
  simp only [level, number, mark, sub_zero, sub_self, ite_true, ite_eq_right hd,
    ite_eq_right (Ne.symm hd), Finset.sum_const_zero, add_zero, Nat.cast_zero, mul_zero]

end ConductorDescent.Pentagon
