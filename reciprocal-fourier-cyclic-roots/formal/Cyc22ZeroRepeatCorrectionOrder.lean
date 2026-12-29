module

public import Mathlib.Algebra.Polynomial.Div

public section

namespace RF.CyclicRootRoles.At22.ZeroRepeat

open Polynomial
open scoped BigOperators

/-- Negative product of one minus each of the first ten positive powers. -/
@[expose] noncomputable def elevenCorrection : ℤ[X] :=
  -(∏ k ∈ Finset.range 10, (1 - X^(k+1)))

end RF.CyclicRootRoles.At22.ZeroRepeat
