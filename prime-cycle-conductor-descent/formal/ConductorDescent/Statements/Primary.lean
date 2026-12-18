module

public import ConductorDescent.Statements.Cycles
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.ZMod.Basic

/-!
# Projection to the primary part of an alphabet

The primary projection in the descent theorem acts on each entry separately.
It preserves cycles of the specified prime length. It can destroy a vanishing sum.
-/

public section

namespace ConductorDescent

universe u

/-- For a prime divisor `r` of a positive `k`, project onto the roots of
`r`-power order. The exponent is zero modulo `b` and one modulo `d`. -/
@[expose]
noncomputable def primaryProjection (k r : ℕ) (z : ℂ) : ℂ :=
  let d := r ^ k.factorization r
  let b := k / d
  z ^ (b * ((b : ZMod d)⁻¹).val)

end ConductorDescent
