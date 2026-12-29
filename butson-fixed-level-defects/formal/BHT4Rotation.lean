module

public import Mathlib.Algebra.Ring.Int.Defs
public import Mathlib.Data.Fintype.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

public section

/- Integer consequence of Theorem 4. No declaration below constructs a number
field, identifies an eigenvalue or supplies the independent automorphisms.
They must supply Rotations for any proposed torsion relation. -/
namespace BHT4Rotation

/-- Integer exponents indexed by three roots. -/
abbrev Triple := Fin 3 → ℤ

-- The other triple contributes the SAME integer at each of these three tests.

/-- The three root exponents are equal. -/
@[expose] def Flat (m : Triple) : Prop := m 0 = m 1 ∧ m 1 = m 2
/-- Exponents are constant within each of the two triples independently. -/
@[expose] def TripleSums (m n : Triple) : Prop := Flat m ∧ Flat n

-- Eliminate one coordinate per triple; no residual relation among the other four.

-- Fixed = the eigenvalue 1. A moving slot has a triple, index and inverse bit.
/-- Fixed eigenvalue or a root selected by triple, position and reciprocal choice. -/
inductive Slot where
  | fixed
  | phase (second : Bool) (i : Fin 3) (inverse : Bool)
  deriving DecidableEq

/-- Signed exponent vector contributed to one triple by a spectral label. -/
@[expose] def coeff : Slot → Bool → Triple
  | .fixed, _ => fun _ => 0
  | .phase b i inv, c => fun j =>
    if b = c ∧ i = j then (if inv then -1 else 1) else 0

/-- Exponents for the quotient of two labels restricted to the chosen triple. -/
@[expose] def gap (x y : Slot) (b : Bool) : Triple := fun i => coeff x b i - coeff y b i

-- Only a separator on the thirteen indicated slots, not a lattice basis.
/-- Weighted sum with coefficients `1,2,−3`, invariant under adding a constant to the triple. -/
private def probe (m : Triple) : ℤ := m 0 + 2 * m 1 - 3 * m 2

private theorem same_probe {m n : Triple}
    (h : Flat (fun i => m i - n i)) : probe m = probe n := by
  obtain ⟨h₀, h₁⟩ := h
  unfold probe
  linear_combination h₀ + 3 * h₁

/-- Integer separating the thirteen labels by combining the two weighted sums. -/
private def code (x : Slot) : ℤ := probe (coeff x false) + 4 * probe (coeff x true)

/-- Recover a phase label and its sign from the separating integer. -/
private def decode (z : ℤ) : Slot :=
  if z.natAbs = 1 then .phase false 0 (decide (z < 0))
  else if z.natAbs = 2 then .phase false 1 (decide (z < 0))
  else if z.natAbs = 3 then .phase false 2 (decide (0 < z))
  else if z.natAbs = 4 then .phase true 0 (decide (z < 0))
  else if z.natAbs = 8 then .phase true 1 (decide (z < 0))
  else if z.natAbs = 12 then .phase true 2 (decide (0 < z))
  else .fixed

private theorem decode_code (x : Slot) : decode (code x) = x := by
  cases x with
  | fixed => decide
  | phase b i inv => cases b <;> fin_cases i <;> cases inv <;> decide

theorem signed_separation {x y : Slot}
    (h : TripleSums (gap x y false) (gap x y true)) : x = y := by
  have h₀ := same_probe (m := coeff x false) (n := coeff y false) h.1
  have h₁ := same_probe (m := coeff x true) (n := coeff y true) h.2
  have hc : code x = code y := by
    unfold code
    rw [h₀, h₁]
  exact (decode_code x).symm.trans ((congrArg decode hc).trans (decode_code y))

-- Adverse: opposite coefficients in the two triples defeat joint rotations.

end BHT4Rotation
