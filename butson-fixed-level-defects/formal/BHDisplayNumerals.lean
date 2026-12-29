module

public import Mathlib.Data.Nat.Basic

public section

/- Names keep the arithmetic side conditions of numerals stable when the
   statements are read together or as separate modules. -/
namespace Butson.DisplayNumerals

scoped instance (priority := high) digit2 : Nat.AtLeastTwo 2 := inferInstance
scoped instance (priority := high) digit3 : Nat.AtLeastTwo 3 := inferInstance
scoped instance (priority := high) digit4 : Nat.AtLeastTwo 4 := inferInstance
scoped instance (priority := high) digit6 : Nat.AtLeastTwo 6 := inferInstance
scoped instance (priority := high) digit10 : Nat.AtLeastTwo 10 := inferInstance
scoped instance (priority := high) digit25 : Nat.AtLeastTwo 25 := inferInstance
scoped instance (priority := high) digit663552 : Nat.AtLeastTwo 663552 := inferInstance
scoped instance (priority := high) digit6635520 : Nat.AtLeastTwo 6635520 := inferInstance
scoped instance (priority := high) mod5 : @NeZero ℕ Zero.ofOfNat0 5 := inferInstance
scoped instance (priority := high) mod6 : @NeZero ℕ Zero.ofOfNat0 6 := inferInstance
attribute [local instance high] instPowNat
scoped instance (priority := high) pow2 (r : ℕ) : @NeZero ℕ Zero.ofOfNat0 (2 ^ r) := inferInstance

end Butson.DisplayNumerals
