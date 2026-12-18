module

public import ConductorDescent.Interval.PrismMasks

/-!
# The sixteen lists of centres

The origin and direction of time and the affine indexing of
the colours leave sixteen possibilities. Among pairs of masks
with square sum 140, the two trace tests retain only those listed.
-/

public section

namespace ConductorDescent.Interval.Prism

universe u v

open Finset Digits

/-- Representatives for the centres of the seven double colours. -/
@[expose]
def canonical : Fin 16 → Code := ![
  ![0,0,0,0,0,0,0],
  ![0,0,0,0,0,0,1],
  ![0,0,0,0,0,1,1],
  ![0,0,0,0,0,1,2],
  ![0,0,0,0,1,1,1],
  ![0,0,0,0,1,1,2],
  ![0,0,0,0,1,2,1],
  ![0,0,0,1,0,1,1],
  ![0,0,0,1,0,1,2],
  ![0,0,0,1,1,1,2],
  ![0,0,0,1,1,2,1],
  ![0,0,0,1,1,2,2],
  ![0,0,0,1,2,1,2],
  ![0,0,0,1,2,2,1],
  ![0,0,1,0,1,1,2],
  ![0,0,1,0,1,2,2]]

/-- Mask pairs retained for a closer check at the first frequency. -/
@[expose]
def survivors : Fin 16 → List (ℕ × ℕ) := ![
  [],
  [(75,116),(78,92),(83,114),(92,78),(101,105),(105,101),(114,83),(116,75)],
  [(10,10),(40,66),(66,40)],
  [(50,73),(73,50)],
  [(89,89)],
  [(0,0),(26,37),(37,26)],
  [(0,0),(28,67),(67,28)],
  [],
  [(0,88),(88,0)],
  [(89,89),(102,102)],
  [(2,2),(8,114),(60,60),(99,99),(114,8)],
  [(18,18),(18,34),(34,18),(34,34)],
  [],
  [(9,68),(20,20),(20,33),(33,20),(33,33),(68,9)],
  [(77,108),(86,90),(90,86),(99,113),(108,77),(113,99)],
  [(17,17),(72,72)]]

end ConductorDescent.Interval.Prism
