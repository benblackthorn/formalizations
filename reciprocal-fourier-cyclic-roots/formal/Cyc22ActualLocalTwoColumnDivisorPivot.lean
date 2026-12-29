module

public import Cyc22LiteralTwoColumnDivisorPivot
public import Cyc22ActualLocalBinomialMomentMatrix
public import Cyc22ActualMatchedCyclotomic11JointNormalization
public import Mathlib.RingTheory.DedekindDomain.Dvr

public section

/-! Specialize the finite ordered minor pivot to the exact C22 cyclotomic integers localized at
their existing residue prime. The prime is nonzero because it contains the nonzero ξ_int−1. This
uses no new global instance or fraction-field map. No two-plane lift or saturation. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] c22MatchedCyclotomic11Field
attribute [local instance] c22MatchedCyclotomic11CharZero
attribute [local instance] c22MatchedCyclotomic11ResidueIdeal_isPrime

private theorem c22_local_pivot_residueIdeal_ne_bot (q : C22ProjectiveRoot) :
    c22MatchedCyclotomic11ResidueIdeal q ≠ ⊥ := by
  intro hBot
  have hMem : c22MatchedCyclotomic11RootSubOne q ∈ c22MatchedCyclotomic11ResidueIdeal q := by
    rw [← c22MatchedCyclotomic11ResidueMap_ker q, c22MatchedCyclotomic11ResidueMap_ker_rootSubOne q]
    exact Ideal.subset_span (Set.mem_singleton _)
  rw [hBot] at hMem
  exact c22MatchedCyclotomic11RootSubOne_ne_zero q (Ideal.mem_bot.mp hMem)

/-- Exact same-q divisor pivot on any two column families already over
the actual local ring. The supplied nonzero minor is the only
column-family assumption. -/
theorem c22_exists_localLiteralTwoColumnDivisorPivot {ι : Type*} [Fintype ι]
    (q : C22ProjectiveRoot) (x y : ι → C22MatchedCyclotomic11AtResiduePrime q)
    (hNonzero : ∃ i j : ι, c22LiteralTwoColumnMinor x y i j ≠ 0) :
    ∃ i j : ι, i ≠ j ∧ c22LiteralTwoColumnMinor x y i j ≠ 0 ∧
      ∀ l m : ι, c22LiteralTwoColumnMinor x y i j ∣ c22LiteralTwoColumnMinor x y l m := by
  let : IsCyclotomicExtension ({11} : Set ℕ) ℚ C22MatchedCyclotomic11 :=
    c22MatchedCyclotomic11_isCyclotomicExtension q
  let : NumberField C22MatchedCyclotomic11 :=
    IsCyclotomicExtension.numberField ({11} : Set ℕ) ℚ C22MatchedCyclotomic11
  let : IsDomain (C22MatchedCyclotomic11AtResiduePrime q) :=
    IsLocalization.isDomain_of_local_atPrime (P := c22MatchedCyclotomic11ResidueIdeal q)
      (c22MatchedCyclotomic11ResidueIdeal_isPrime q)
  let : IsDiscreteValuationRing (C22MatchedCyclotomic11AtResiduePrime q) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain
      C22MatchedCyclotomic11Integers (P := c22MatchedCyclotomic11ResidueIdeal q)
      (c22_local_pivot_residueIdeal_ne_bot q) (C22MatchedCyclotomic11AtResiduePrime q)
  let : ValuationRing (C22MatchedCyclotomic11AtResiduePrime q) := inferInstance
  exact c22_exists_literalTwoColumnDivisorPivot x y hNonzero

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
