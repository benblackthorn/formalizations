module

public import BHGeometricProofs
public import BHPrimeProofs
public import BHPrimeProductSolution
public import BHT11SwapDensity
public import BHSecantPhysical
public import BHFifthPublicSolution
public import BHCatalogueListSolution
public import BHSecantPhysicalWitness

public section
namespace BHAdditional

/-- The smaller families, the excluded levels and the minimum exact level at order six. -/
theorem level_verified : BHGeometry.level :=
  BHGeometry.level_verified

/-- Order six is minimal under the cited classifications in orders two through five. -/
theorem order_verified : BHGeometry.order :=
  BHGeometry.order_verified

/-- Both ranks, the coordinate projection and the exact span of straight velocities. -/
theorem tangent_verified : BHGeometry.tangent :=
  BHGeometry.tangent_verified

/-- The two charts span the tangent and a single chart works along all outer rows. -/
theorem families_verified : BHGeometry.families :=
  BHGeometry.families_verified

/-- Nondegeneracy and the transverse derivative at the order-six seed. -/
theorem tests_verified : BHGeometry.tests :=
  BHGeometry.tests_verified

/-- The entire local solution set, assuming the cited reconstruction implication. -/
theorem local_model_verified : BHGeometry.localModel :=
  BHGeometry.local_model_verified

/-- Bounds for the defect gap of two factors and of an arbitrary tensor power. -/
theorem amplification_verified : BHPrime.amplification :=
  BHPrime.amplification_verified

/-- The dephased inversion border and the Walsh products at five. -/
theorem borders_verified : BHPrime.borders :=
  BHPrime.borders_verified

/-- Prime interpolation and comparison of the two permutation counts. -/
theorem rigidity_verified : BHPrime.rigidity :=
  BHPrime.rigidity_verified

/-- Local and total counts for inversion and transposition, including marked matrices. -/
theorem examples_verified : BHPrime.examples :=
  BHPrime.examples_verified

/-- The slope bounds, gap estimates, prime limits and comparison at seven. -/
theorem estimates_verified : BHPrime.estimates :=
  BHPrime.estimates_verified

/-- Prime permutation matrices, their actual tangent dimensions and the two dephased defects. -/
theorem physical_ranks : Butson.Secant.PhysicalRanks :=
  Butson.Secant.physical_ranks

/-- The 143 supplied exponent tables, their levels, dimensions and histogram. -/
theorem catalogue_answer : BHCatalogue.catalogueClaim :=
  BHCatalogue.catalogue_answer

/-- Cycle decomposition of the single twist and fixed counts of its powers. -/
theorem cyclic_profile : Butson.Fifth.Public.CyclicProfile :=
  Butson.Fifth.Public.cyclic_profile

/-- Single and joint power moments for the transposition, with arbitrary marks. -/
theorem power_moments : Butson.Fifth.Public.PowerMoments :=
  Butson.Fifth.Public.power_moments

/-- The full distribution of the two counts on normalized quintic profiles. -/
theorem distribution : Butson.Fifth.Public.Distribution :=
  Butson.Fifth.Public.distribution

/-- Orders five and ten on normalized profiles and the permutations realizing them. -/
theorem order_cases : Butson.Fifth.Public.OrderCases :=
  Butson.Fifth.Public.order_cases

/-- The double affine orbit of one transposition. -/
theorem double_orbit : Butson.Fifth.Public.DoubleOrbit :=
  Butson.Fifth.Public.double_orbit

/-- The row phases and column translation carrying the transposition to inversion. -/
theorem inversion_change : Butson.Fifth.Public.InversionChange :=
  Butson.Fifth.Public.inversion_change

/-- Product ranks with a Fourier factor and the sharp finite gap bound. -/
theorem fourier_partner : Butson.Fifth.Public.FourierPartner :=
  Butson.Fifth.Public.fourier_partner

/-- Reduction to normalized profiles preserving the two counts and the twist order. -/
theorem normalization : Butson.Fifth.Public.Normalization :=
  Butson.Fifth.Public.normalization

/-- Equivalence classes of the least two twist orders on arbitrary profiles. -/
theorem physical_classes : Butson.Fifth.Public.PhysicalClasses :=
  Butson.Fifth.Public.physical_classes

/-- Limit at the transposition and the upper bound for the remaining profiles. -/
theorem remaining_density : Butson.Fifth.Public.RemainingDensity :=
  Butson.Fifth.Public.remaining_density

/-- Faithfulness on forty specified modes and the joint group order. -/
theorem forty_modes : Butson.Fifth.Public.FortyModes :=
  Butson.Fifth.Public.forty_modes

/-- Both dimension identities for the prime-square seed and its Fourier products. -/
theorem prime_product : Butson.PrimeProduct.Exact :=
  Butson.PrimeProduct.exact_product

/-- The transposition yields both the seed bound and the limit at ordinary powers. -/
theorem swap_density : BHT11SwapDensity.claim :=
  fun q _ hq ζ hz => (bht11SwapDensity_verified q hq ζ hz).2.2

end BHAdditional
