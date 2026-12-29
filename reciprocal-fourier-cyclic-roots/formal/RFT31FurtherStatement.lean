module

public import RFT31OrientStatement
public import RFT31MotionScope
public import RFT31CircleLiteral

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Further

open NinthRoster NinthRoster.CyclicFibre NinthRoster.LaurentImages
open CongruenceTorus.Indexed ShortWindow Finite29.Dephase

/-- Actual signed exponents. The offsets need not be equal on the two shores. -/
structure Raw where
  /-- Complex colour factor of each letter of the two strands. -/
  color : Bool → Time → ℂ
  /-- Original integer height of each letter. -/
  height : Bool → Time → ℤ
  /-- Reference height for centering each strand. -/
  base : Bool → ℤ

/-- Chart of the additional strand with heights measured from the base. -/
abbrev chart (P : Raw) (b : Bool) :=
  centered (P.color b) (P.height b) (P.base b)

/-- Letters of the additional strand with the original signed heights. -/
noncomputable abbrev signed (P : Raw) (b : Bool) (t : ℂ) :=
  original (P.color b) (P.height b) t

/-- Letters of the strand after centering the heights. -/
noncomputable abbrev plain (P : Raw) (b : Bool) (t : ℂ) :=
  atPhase (chart P b) t

/-- Presentation obtained by normalizing both additional strands at time zero. -/
noncomputable abbrev source (P : Raw) : Presentation :=
  fun t b => fixedZero (signed P b t)

/-- Six paired lag tests, before removing the time-zero coordinate. -/
@[expose] def samples (P : Raw) : Prop :=
  (∀ (b : Bool) (j : Time), P.color b j ^ 6 = 1) ∧
  (∀ b : Bool, interval (P.height b) (P.base b) 2) ∧
  (∀ t : ℂ, t^6 = 1 → mating (signed P false t) (signed P true t))

/-- One labelling of the characters, two separate tests of the individual shores. -/
@[expose] def guards (P : Raw) : Prop :=
  ∀ b : Bool, grouped (chart P b) (point 26)

/-- The second route is a literal comparison on every unit parameter,
not a comparison of two finite lists of points. -/
@[expose] def intake (u : ℂ) (P : Raw) : Prop :=
  samples P ∧ (guards P ∨ ∃ i : Fin 29, tracked (started i u) (source P))

/-- The intake conditions imply the presentation conclusion at the specified roots. -/
@[expose] def transfer : Prop :=
  ∀ (P : Raw) (u ω : ℂ), IsPrimitiveRoot u 3 → IsPrimitiveRoot ω 26 →
    intake u P → atPresentation (source P) ω

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Further
