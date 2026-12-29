module

import RFT31NineParameters
public import RFT31NinePartitionStatements
import RFT31NineReverse
import RFT31NineRotations
import RFT31NineCoverage
import RFT31NineSeparation

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster

theorem classified (i j : Input) :
    Same (entry i) (entry j) ↔ index i = index j := by
  constructor
  · intro h
    exact separate _ _ (same_trans (same_symm (covered i)) (same_trans h (covered j)))
  · intro h
    have hi := covered i
    rw [h] at hi
    exact same_trans hi (same_symm (covered j))

theorem on_keys (k : Index) : Same (entry (firstInput k)) (key k) := by
  have h := covered (firstInput k)
  rwa [hit] at h

theorem partition_conforms : labelledPartition :=
  ⟨covered, hit, classified, circle_range, exponents, exponents_distinct,
    rotations, Seed.divisible, Circle.primitive, Seed.primitive_rigid⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster
