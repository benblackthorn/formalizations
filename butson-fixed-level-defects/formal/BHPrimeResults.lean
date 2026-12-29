module

public import BHT11AmplifyStatement
public import BHT1TensorStatement
public import BHSecantMarkedStatement
public import BHInversionStatement
public import BHSecantSevenStatement
public import BHSecantStatement
public import BHInversionWalshStatement

/-! Statements about amplification, the exceptional row and the two inversion examples. -/

public section

namespace BHPrime

open BHT11Amplify (gap rational hadamard)
open Butson

/-- Two arbitrary factors and a power of a single factor. -/
@[expose] def amplification : Prop :=
  BHT11Amplify.statement ∧
  ∀ {I : Type} [Fintype I] [Nonempty I] (H : Matrix I I ℂ),
    hadamard H → ∀ r : ℕ, gap (BHT1TensorStatement.power H r) ≥
      r * rational H ^ (r-1) * gap H

/-- Dephased inversion border and the powers of two in the order-five example. -/
@[expose] def borders : Prop :=
  BHInversionBorder.claim ∧ BHInversionWalsh.claim

/-- Interpolation at a prime and the comparison of the corresponding counts. -/
@[expose] def rigidity : Prop :=
  SecantRigidity ∧ Secant.Comparison

/-- The marked matrices and both counts, before and after dephasing. -/
@[expose] def examples : Prop :=
  Secant.InversionCounts ∧ Transposition.LocalCounts ∧ Transposition.Totals ∧
    Secant.MarkedExamples

/-- Bounds, limiting ratios and the comparison at seven. -/
@[expose] def estimates : Prop :=
  Secant.GammaEstimate ∧ Secant.GapBound ∧ Secant.PrimeLimits ∧ Secant.SevenComparison

end BHPrime
