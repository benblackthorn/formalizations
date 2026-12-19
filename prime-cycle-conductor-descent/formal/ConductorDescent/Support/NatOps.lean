module

public import Mathlib.Tactic.DSimpPercent

/-!
# Arithmetic in finite checks

Each lemma is an equality by definition. Using it with `dsimp%` in a
packed arithmetic expression saves the kernel from unfolding the same
type class projections at every step of an exhaustive check.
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

end ConductorDescent.NatOps
