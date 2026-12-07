/- Modified for the Hadamard counting supplement. This file omits declarations
   outside the proof and verification closure. See the package's PROVENANCE.md. -/
-- Modified from the upstream source for Lean 4.36 module compatibility.

module
-- Modified for Lean 4.36.0 and its Mathlib release by Benedek Blackthorn.

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

open WithLp

namespace Commons.Analysis.InnerProductSpace

/-- Elementary scalar identity underlying the Schur-complement energy computation
for a self-adjoint block operator `[[A, b],[bᵀ, c]]`. -/
lemma schur_arith (X Y Z c t : ℝ) (hZ : c - Z ≠ 0) :
    (X + t * Y) + t * (Y + c * t)
      = (X + 2 * t * Y + t^2 * Z) + ((Y + c * t) - (Y + t * Z))^2 / (c - Z) := by
  field_simp
  ring


end Commons.Analysis.InnerProductSpace
