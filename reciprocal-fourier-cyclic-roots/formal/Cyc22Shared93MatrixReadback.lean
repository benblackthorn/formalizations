module

public import Cyc22Shared93OrbitClaim
public import Cyc22LengthTerms

public section

open scoped BigOperators Classical

namespace Cyc22.Shared93.Orbit

open Cyc22.LengthInterface

/-- The two original matrices agree pointwise and definitionally,
including their ordered subtype indices. -/
theorem block_subFourier (q : ℂ) (A V : Shore) :
    block q A V = subFourier q A V := rfl

end Cyc22.Shared93.Orbit
