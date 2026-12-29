module

public import Mathlib.NumberTheory.Primorial
public import RFT31GraphStatement
public import RFT31ShortStatement
public import Mathlib.Data.Fintype.Sum

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed

open ShortRelation
open scoped Classical

variable {n : ℕ} [NeZero n]

/-- d=0: equal profile. d=1: fixed mate, with the extra coefficient 2 once. -/
abbrev Occ (n d : ℕ) := ZMod n ⊕ ZMod n ⊕ Fin d

/-- Primorial through twice the word length plus the extra term count. -/
abbrev boundPrime (n d : ℕ) := primorial (2 * n + d)
/-- Least common multiple of the order bound and the primorial. -/
abbrev multiplier (n d C : ℕ) := Nat.lcm C (boundPrime n d)

/-- Target pooled power two at zero and twice the length plus two elsewhere. -/
noncomputable abbrev pooled (k : ZMod n) : ℂ := if k = 0 then 2 else 2 * ((n : ℂ) + 1)
/-- Power profile required of a partner after subtracting the fixed profile. -/
noncomputable abbrev opposite (ω : ℂ) (v : ZMod n → ℂ) (k : ZMod n) :=
  pooled k - profile ω v k

/-- Integer coefficients of the two lag sums and the constant terms. -/
abbrev coeff (n d : ℕ) : Occ n d → ℤ :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => if d = 0 then -1 else 1) (fun _ => 2))

/-- Ratio factors and constant phases of the indexed relation. -/
noncomputable abbrev phase (x v : ZMod n → ℂ) (h : ZMod n) (d : ℕ) : Occ n d → ℂ :=
  Sum.elim (fun j => x (j + h) / x j)
    (Sum.elim (fun j => v (j + h) / v j) (fun _ => 1))

/-- Change in height under the lag, zero on the fixed terms. -/
abbrev jump (b : ZMod n → ℤ) (h : ZMod n) (d : ℕ) : Occ n d → ℤ :=
  Sum.elim (fun j => b (j + h) - b j) (fun _ => 0)

/-- Vanishing of each indexed sum at a nonzero lag. -/
@[expose] def relation (x v : ZMod n → ℂ) (d : ℕ) : Prop :=
  ∀ h : ZMod n, h ≠ 0 → weighted Finset.univ (coeff n d) (phase x v h d) = 0

/-- A labelled pair of occurrences from one nonzero lag and one power class.
Allowing every pair avoids choosing an order of the classes. -/
structure Constraint (x v : ZMod n → ℂ) (d : ℕ) where
  /-- Lag used by the indexed constraint. -/
  h : ZMod n
  /-- First occurrence in the constraint. -/
  i : Occ n d
  /-- Second occurrence in the constraint. -/
  j : Occ n d
  ne : h ≠ 0
  agree : phase x v h d i ^ boundPrime n d = phase x v h d j ^ boundPrime n d

/-- A positive common exponent taking all entries to one. -/
@[expose] def fixedOrder (v : ZMod n → ℂ) (C : ℕ) : Prop :=
  0 < C ∧ ∀ j, v j ^ C = 1

/-- The two ratio sums add to minus two at every nonzero lag. -/
@[expose] def mating (v x : ZMod n → ℂ) : Prop :=
  ∀ h : ZMod n, h ≠ 0 → lag v h + lag x h = -2

/-- The order on every coordinate divides the same integer D·r; only r is bounded. -/
@[expose] def certificate (x : ZMod n → ℂ) (d C : ℕ) : Prop :=
  ∃ r : ℕ, 0 < r ∧ r ≤ 2 ^ (n - 1) ∧ ∀ j, x j ^ (multiplier n d C * r) = 1

end Legendre.Kary.Signed.Laurent.FourierNewton.CongruenceTorus.Indexed
