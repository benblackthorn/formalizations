module

public import BHSecantAsymptoticStatement

/-! The displayed finite comparison at seven, with both permutations fixed. -/

public section

namespace Butson.Secant

open Equiv

/-- Primality of the level in the finite comparison. -/
abbrev sevenPrime : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
attribute [local instance] sevenPrime

/-- The displayed permutation takes 3 to 4, 4 to 6 and 6 to 3. -/
@[expose] def sevenExample : Perm (ZMod 7) := swap 3 4 * swap 4 6

/-- The transposition has strictly smaller gap than another single exceptional block. -/
@[expose] def SevenComparison : Prop :=
  let τ : Perm (ZMod 7) := swap 0 1
  (List.range 7).map (fun k => (sevenExample k).val) = [0, 1, 2, 4, 6, 5, 3] ∧
  realCount sevenExample = 289 ∧ rationalCount sevenExample = 181 ∧
  gap sevenExample = 108 ∧ realCount τ = 289 ∧ rationalCount τ = 199 ∧
  gap τ = 90 ∧ gap τ < gap sevenExample ∧ gap τ < maximumGap 7

end Butson.Secant
