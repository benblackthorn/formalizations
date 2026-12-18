module

public import Mathlib.Data.Nat.Bitwise

/-!
# Bit masks and packed tables
-/

public section

namespace ConductorDescent

namespace Packed

/-- Bit masks indexed by column, with the first column at zero. -/
abbrev Bits := ℕ → ℕ

/-- The chunks of each bit column, least significant chunk first. -/
abbrev Bank := List (List ℕ)

/-- Two lists of indices or labels grouped for comparison. -/
abbrev Group := List ℕ × List ℕ

/-- Three ordered natural numbers. -/
abbrev Triple := ℕ × ℕ × ℕ

end Packed

/-- Relative complement of the second bit set in the first. -/
@[expose]
def omitBits (a b : ℕ) : ℕ := a ^^^ (a &&& b)

/-- Whether bit `p` is set in column `i` of `s`. -/
@[expose]
def maskColumn (s : ℕ → ℕ) (p i : ℕ) := (s i).testBit p

end ConductorDescent
