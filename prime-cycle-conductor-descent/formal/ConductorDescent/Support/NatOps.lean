module

public import Mathlib.Tactic.DSimpPercent

/-!
# Arithmetic in finite checks

The arithmetic lemmas let `dsimp%` remove type class projections before
a finite check runs. For repeated lookups, `atIndex` evaluates the index
before applying the function. This lets the kernel share a result when
different calculations give the same index.
-/

public section

namespace ConductorDescent.NatOps

theorem add (a b : Nat) : a + b = Nat.add a b := rfl
theorem sub (a b : Nat) : a - b = Nat.sub a b := rfl
theorem mul (a b : Nat) : a * b = Nat.mul a b := rfl
theorem div (a b : Nat) : a / b = Nat.div a b := rfl
theorem mod (a b : Nat) : a % b = Nat.mod a b := rfl
theorem pow (a b : Nat) : a ^ b = Nat.pow a b := rfl
theorem shl (a b : Nat) : a <<< b = Nat.shiftLeft a b := rfl
theorem shr (a b : Nat) : a >>> b = Nat.shiftRight a b := rfl
theorem band (a b : Nat) : a &&& b = Nat.land a b := rfl
theorem bxor (a b : Nat) : a ^^^ b = Nat.xor a b := rfl

/-- Case analysis reduces a computed index to zero or a successor. -/
@[expose]
def atIndex {α : Type} (f : Nat → α) (i : Nat) : α :=
  Nat.casesOn (motive := fun _ => α) i (f 0) fun j => f j.succ

theorem atIndex_eq {α : Type} (f : Nat → α) (i : Nat) : atIndex f i = f i := by
  cases i <;> rfl

/-- Truncated subtraction computes the smaller of two natural numbers. -/
@[expose]
def smaller (x y : Nat) := Nat.sub x (Nat.sub x y)

theorem smaller_eq (x y : Nat) : smaller x y = min x y := by
  change x - (x - y) = min x y
  omega

end ConductorDescent.NatOps
