module

public import ConductorDescent.Interval.Small.Eleven.D9Data

/-!
# Complete row and pattern checks for the alphabet of order 9
-/

public section

namespace ConductorDescent.Interval.Small.ElevenSites.D9

open scoped Fin.CommRing

theorem lines : (List.range 9).all (fun j => lineCheck 9 c j) = true := by
  decide +kernel

theorem dots : (List.range 11).all (fun s => dotCheck 9 c r s) = true := by
  decide +kernel

theorem lookup : pairCheck 9 r pairs = true := by decide +kernel

theorem tests : (List.range 10).all (fun z => scan 9 r pairs trials z) = true := by
  decide +kernel

end ConductorDescent.Interval.Small.ElevenSites.D9
