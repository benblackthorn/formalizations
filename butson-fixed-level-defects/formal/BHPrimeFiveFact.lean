module

public import Mathlib.Data.Nat.Prime.Defs

public section

namespace Butson.ShiftChart.Swap.Graph.All

/-- The common primality fact for the finite field with five elements. -/
abbrev fivePrime : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

end Butson.ShiftChart.Swap.Graph.All
