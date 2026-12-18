module

public import ConductorDescent.Statements.Pairs

/-!
# The sites at one height
-/

public section

namespace ConductorDescent.Interval

open Finset

variable {G : Type*} [Fintype G]

/-- The fibre of an integer-valued height function. -/
@[expose]
def heightSet (Y : G → ℤ) (j : ℤ) : Finset G := univ.filter fun t => Y t = j

end ConductorDescent.Interval
