module

public import LengthDefinitions
import RFT51NativePrintedConformance
import RFT51Scaling

public section

namespace CyclicLengths.T51

/-- Scheme lengths and generic balanced degree. At 22 add −43t to the
weight at coordinate zero and t to every other weight. For small nonzero t
each counted flat gives one nearby critical point of local length one in the
specified chart, tending to the indicated limit. -/
theorem schemeLengths : PrintedFull :=
  RF.CyclicRootRoles.T51.native_full_cyclic_conformance

/-- Any complete list of distinct points at length 14 has size divisible by 14. -/
theorem distinctCount : DistinctAt14 :=
  RF.CyclicRootRoles.T51.distinct_at_14

end CyclicLengths.T51
