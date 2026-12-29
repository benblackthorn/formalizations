module

public import Cyc22EraseSegreAt

public section

/- Given only the marked complex Segre image on the actual finite
   special algebra, supply the complete marked principal overlap. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.SegreFamily
open scoped BigOperators Classical

attribute [local irreducible] roster

variable {R : Type} [CommRing R] [Algebra ℂ R]
variable {q : ℂ} {k : ↥(roster q)} {h w : G → ℂ}
variable {m : SegreFamily q R} {p : Fibre m.s →ₐ[ℂ] ℂ}

/-- Choice of gauge from the two nonzero entries and family weights. -/
@[expose] def gauge (m : SegreFamily q R) (k : ↥(roster q)) (h w : G → ℂ)
    (L I : G) (nx : wave q w L ≠ 0) (nd : h I ≠ 0) : Choice q k h w where
  L := L
  I := I
  μ := m.μ
  ν := m.ν
  nzX := nx
  nzD := nd
  balanced := m.balanced

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Receipt.SegreFamily
end
