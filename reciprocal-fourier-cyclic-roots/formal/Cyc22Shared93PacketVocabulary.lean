module

public import Cyc22Shared93Phase

public section

open scoped BigOperators

namespace Cyc22.Shared93.Dual

/-- Character transform of the input weights restricted to the chosen key set. -/
@[expose] noncomputable def packet (q : ℂ) (X : Finset Key) (u : Key → ℂ) (t : Key) : ℂ :=
  ∑ x ∈ X, u x * W q (x*t)

end Cyc22.Shared93.Dual
