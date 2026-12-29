module

public import ButsonPermutationsDefinitions
public import BHPrimeResults
public import BHPrimeProductStatement
public import BHT11SwapDensityStatement
public import BHSecantPhysicalStatement
import BHPrimeProofs
import BHPrimeProductSolution
import BHT11SwapDensity
import BHSecantPhysical

public section

namespace ButsonPermutations

/-- Prime permutation matrices, their actual tangent dimensions and the two dephased defects. -/
theorem physical_ranks : Butson.Secant.PhysicalRanks :=
  Butson.Secant.physical_ranks

/-- Prime interpolation and comparison of the two permutation counts. -/
theorem rigidity_verified : BHPrime.rigidity :=
  BHPrime.rigidity_verified

/-- Local and total counts for inversion and transposition, including marked matrices. -/
theorem examples_verified : BHPrime.examples :=
  BHPrime.examples_verified

/-- The slope bounds, gap estimates, prime limits and comparison at seven. -/
theorem estimates_verified : BHPrime.estimates :=
  BHPrime.estimates_verified

/-- The dephased inversion border and the Walsh products at five. -/
theorem borders_verified : BHPrime.borders :=
  BHPrime.borders_verified

/-- Both dimension identities for the prime-square seed and its Fourier products. -/
theorem prime_product : Butson.PrimeProduct.Exact :=
  Butson.PrimeProduct.exact_product

/-- Bounds for the defect gap of two factors and of an arbitrary tensor power. -/
theorem amplification_verified : BHPrime.amplification :=
  BHPrime.amplification_verified

/-- The same seed has exact level q, the totient lower bound and a positive limiting gap. -/
theorem swap_density : ∀ (q : ℕ) [NeZero q], ¬ BHT11Levels.exceptional q → ∀ ζ : ℂ, IsPrimitiveRoot ζ q →
    let H := BHT11SwapDensity.seed q ζ
    BHT11Amplify.hadamard H ∧ IsLeast (BHT11Levels.attainable H) q ∧
      q.totient * (q.totient - 3) ≤ BHT11Amplify.gap H ∧ BHT11SwapDensity.limitAt q ζ :=
  bht11SwapDensity_verified

end ButsonPermutations
