module

public import Mathlib.Data.ZMod.Basic

public section

namespace Legendre.Kary.Signed.C22PrimeNewton

/-- The common coefficient field for the length-twenty-two calculations. -/
abbrev F := ZMod 11

theorem primeFact : Fact (Nat.Prime 11) := ⟨by decide⟩

end Legendre.Kary.Signed.C22PrimeNewton
