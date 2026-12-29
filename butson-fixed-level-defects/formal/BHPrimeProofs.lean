module

public import BHPrimeResults

import BHAmplificationSolution
import BHAmplificationPowers
import BHInversionBorderSolution
import BHSecantCounts
import BHInversion
import BHTransposition
import BHSecantAsymptoticBound
import BHSecantAsymptoticGamma
import BHInversionWalshSolution
import BHSecant
import BHSecantMarked
import BHSecantAsymptotic
import BHSecantSeven

public section

namespace BHPrime

open BHT11Amplify (gap rational hadamard)
open Butson

/-- Tensor the rational tangent subspace with each complementary subspace in turn. -/
theorem amplification_verified :
    BHT11Amplify.statement ∧
    ∀ {I : Type} [Fintype I] [Nonempty I] (H : Matrix I I ℂ),
      hadamard H → ∀ r : ℕ, gap (BHT1TensorStatement.power H r) ≥
        r * rational H ^ (r-1) * gap H :=
  ⟨BHT11Amplify.answer, fun H h r => BHT11Amplify.power_gap (H := H) h r⟩

/-- Normalize the border, then tensor it with the Walsh factor. -/
theorem borders_verified :
    BHInversionBorder.claim ∧ BHInversionWalsh.claim :=
  ⟨BHInversionBorder.answer, BHInversionWalsh.answer⟩

/-- Interpolation and the resulting comparison. -/
theorem rigidity_verified :
    SecantRigidity ∧ Secant.Comparison :=
  ⟨secant_rigidity, Secant.comparison⟩

/-- Match both permutations to their physical matrices. -/
theorem examples_verified :
    Secant.InversionCounts ∧ Transposition.LocalCounts ∧ Transposition.Totals ∧
      Secant.MarkedExamples :=
  ⟨Secant.inversion_counts, Transposition.local_counts, Transposition.totals,
    Secant.marked_examples⟩

/-- The two estimates, the prime limits and the small prime comparison. -/
theorem estimates_verified :
    Secant.GammaEstimate ∧ Secant.GapBound ∧ Secant.PrimeLimits ∧ Secant.SevenComparison :=
  ⟨Secant.gamma_estimate, Secant.gap_bound, Secant.prime_limits, Secant.seven_comparison⟩

end BHPrime
