module

public import Cyc22PaleyBandSevenSingleLine

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandSeven

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace Single

open SevenField

namespace Factor

/-- Explicit coefficient pairs for the sixth frame. -/
@[expose] def lineSixth : Tape
  | 0 => (0,0)
  | 1 => (0,0)
  | 2 => (0,0)
  | 3 => (-1,-3)
  | 4 => (5,0)
  | 5 => (-1,2)
  | 6 => (0,0)
  | 7 => (2,1)
  | 8 => (2,1)
  | 9 => (-3,1)
  | 10 => (-4,-2)
  | _ => (0,0)

theorem certify_sixth : Certified lineSixth := by
  intro j hj a
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [readAt,speak,lineSixth] <;> ring

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
