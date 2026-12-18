module

public import ConductorDescent.Interval.Small.Eleven.D21Data

/-!
# Complete row and pattern checks for the alphabet of order 21
-/

public section

namespace ConductorDescent.Interval.Small.ElevenSites.D21

open scoped Fin.CommRing

theorem lines : (List.range 21).all (fun j => lineCheck 21 c j) = true := by
  decide +kernel

theorem dots : (List.range 11).all (fun s => dotCheck 21 c r s) = true := by
  decide +kernel

theorem lookup : pairCheck 21 r pairs = true := by decide +kernel

theorem tests : (List.range 22).all (fun z => scan 21 r pairs trials z) = true := by
  decide +kernel

end ConductorDescent.Interval.Small.ElevenSites.D21
