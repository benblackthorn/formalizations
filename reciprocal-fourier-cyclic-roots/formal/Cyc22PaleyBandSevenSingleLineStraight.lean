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

/-- Explicit coefficient pairs for the straight frame. -/
@[expose] def lineStraight : Tape
  | 0 => (0,0)
  | 1 => (0,0)
  | 2 => (0,0)
  | 3 => (0,0)
  | 4 => (1,0)
  | 5 => (0,1)
  | 6 => (-2,-1)
  | 7 => (2,0)
  | 8 => (-1,1)
  | 9 => (-1,-1)
  | 10 => (1,0)
  | _ => (0,0)

theorem certify_straight : Certified lineStraight := by
  intro j hj a
  have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
    norm_num [readAt,speak,lineStraight] <;> ring

end Factor

end Single

end BandSeven

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
