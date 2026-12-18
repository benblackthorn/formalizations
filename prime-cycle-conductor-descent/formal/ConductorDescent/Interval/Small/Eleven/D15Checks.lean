module

public import ConductorDescent.Interval.Small.Eleven.D15Data

/-!
# Complete row and pattern checks for the alphabet of order 15
-/

public section

namespace ConductorDescent.Interval.Small.ElevenSites.D15

open scoped Fin.CommRing

theorem lines : (List.range 15).all (fun j => lineCheck 15 c j) = true := by
  decide +kernel

theorem dots : (List.range 11).all (fun s => dotCheck 15 c r s) = true := by
  decide +kernel

theorem lookup : pairCheck 15 r pairs = true := by decide +kernel

theorem tests : (List.range 16).all (fun z => scan 15 r pairs trials z) = true := by
  decide +kernel

end ConductorDescent.Interval.Small.ElevenSites.D15
