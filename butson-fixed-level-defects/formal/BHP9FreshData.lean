module

public import BHP9PrintedArray
public import Mathlib.Basic.Complex.Basic

public section

/- One fresh ordered input. No claim about any named external table. -/
namespace BHP9.Fresh
open scoped ComplexConjugate

export BHP9.Printed (Site)
/-- A row and column of the order-six matrix specifying one phase coordinate. -/
abbrev Cell := Site × Site

/-- Twelfth-root exponent indexed by the three pairs of sites and their parities. -/
@[expose] def digit (i j : Site) : ℕ :=
  let X := i.val / 2
  let Y := j.val / 2
  let x := i.val % 2
  let y := j.val % 2
  if Y = X then (if x = y then 0 else 3)
  else if Y = (X+1) % 3 then (3 + (if X = 1 then 4 else 0) + 6*y) % 12
  else ((if Y = 1 then 11 else 3) + 6*x) % 12

/-- Primitive twelfth root `(√3+i)/2` used for the block presentation. -/
noncomputable abbrev z : ℂ := BHP9.Printed.root

/-- The order-six seed in coordinates grouped into three pairs. -/
@[expose] noncomputable def H : Matrix Site Site ℂ :=
  Matrix.of fun i j => z ^ digit i j

end BHP9.Fresh
