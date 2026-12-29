module

public import ButsonQuinticProfilesDefinitions
public import BHFifthPublicStatement
import BHFifthPublicSolution

public section

namespace ButsonQuinticProfiles

/-- Reduction to normalized profiles preserving the two counts and the twist order. -/
theorem normalization : Butson.Fifth.Public.Normalization :=
  Butson.Fifth.Public.normalization

/-- The full distribution of the two counts on normalized quintic profiles. -/
theorem distribution : Butson.Fifth.Public.Distribution :=
  Butson.Fifth.Public.distribution

/-- Cycle decomposition of the single twist and fixed counts of its powers. -/
theorem cyclic_profile : Butson.Fifth.Public.CyclicProfile :=
  Butson.Fifth.Public.cyclic_profile

/-- Single and joint power moments for the transposition, with arbitrary marks. -/
theorem power_moments : Butson.Fifth.Public.PowerMoments :=
  Butson.Fifth.Public.power_moments

/-- Faithfulness on forty specified modes and the joint group order. -/
theorem forty_modes : Butson.Fifth.Public.FortyModes :=
  Butson.Fifth.Public.forty_modes

/-- Orders five and ten on normalized profiles and the permutations realizing them. -/
theorem order_cases : Butson.Fifth.Public.OrderCases :=
  Butson.Fifth.Public.order_cases

/-- The double affine orbit of one transposition. -/
theorem double_orbit : Butson.Fifth.Public.DoubleOrbit :=
  Butson.Fifth.Public.double_orbit

/-- The row phases and column translation carrying the transposition to inversion. -/
theorem inversion_change : Butson.Fifth.Public.InversionChange :=
  Butson.Fifth.Public.inversion_change

/-- Equivalence classes of the least two twist orders on arbitrary profiles. -/
theorem physical_classes : Butson.Fifth.Public.PhysicalClasses :=
  Butson.Fifth.Public.physical_classes

/-- Limit at the transposition and the upper bound for the remaining profiles. -/
theorem remaining_density : Butson.Fifth.Public.RemainingDensity :=
  Butson.Fifth.Public.remaining_density

/-- Product ranks with a Fourier factor and the sharp finite gap bound. -/
theorem fourier_partner : Butson.Fifth.Public.FourierPartner :=
  Butson.Fifth.Public.fourier_partner

end ButsonQuinticProfiles
