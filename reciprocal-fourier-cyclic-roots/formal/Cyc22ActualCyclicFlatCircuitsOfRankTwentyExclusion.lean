module

public import Cyc22ActualProperBalancedCyclicFlatWidthsEleven
public import Cyc22ActualMidpointRankAtLeastTwenty
public import Cyc22ActualTaggedCircuitOfHighRankCyclicFlat

public section

/-! Conditional circuit theorem for every actual proper balanced cyclic C22 flat. The
lower-width exclusion and actual complement force 11+11. The actual M10 rank floor then leaves
only the rank-twenty exception as an extra hypothesis. Excluding it reaches the existing
rank-twenty-one circuit receiver, which already uses the literal no-coloop and properness
fields. No supplied relation, geometry, list of candidates, orbit count, family completeness, or
signed sum is part of this statement. The rank-twenty exclusion is not proved here. -/

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

/-- The precise open rank case: a proper balanced cyclic flat on two
actual eleven-label shores cannot have central rank twenty. -/
@[expose] def C22ActualMidpointRankTwentyExclusion (q : C22ProjectiveRoot) : Prop :=
  ∀ E : Finset FourierTag22, C22ActualProperBalancedCyclicFlat q E →
    E.toLeft.card = 11 → E.toRight.card = 11 →
      (c22PhysicalProjectiveDecone q).centralRank E ≠ 20

/-- The actual selected label set has rank 21 and is minimally
dependent, under only the named rank-twenty exclusion. Its shore
widths are consequences, not premises at the call site. -/
theorem c22Actual_properBalancedCyclicFlat_circuit_of_midpointRankTwentyExclusion
    (q : C22ProjectiveRoot) (E : Finset FourierTag22)
    (hCyc : C22ActualProperBalancedCyclicFlat q E)
    (hNoTwenty : C22ActualMidpointRankTwentyExclusion q) :
    E.toLeft.card = 11 ∧ E.toRight.card = 11 ∧
      (c22PhysicalProjectiveDecone q).centralRank E = 21 ∧
      (c22PhysicalProjectiveDecone q).centralRank E < E.card ∧
      ∀ F : Finset FourierTag22, F ⊆ E → F ≠ E →
        (c22PhysicalProjectiveDecone q).centralRank F = F.card := by
  obtain ⟨hLeft,hRight⟩ := c22Actual_properBalancedCyclicFlat_widths_eq_eleven q E hCyc
  have hFloor := c22Actual_midpoint_centralRank_ge_twenty q E hCyc hLeft hRight
  have hNot := hNoTwenty E hCyc hLeft hRight
  have hLower : 21 ≤ (c22PhysicalProjectiveDecone q).centralRank E := by omega
  exact ⟨hLeft,hRight,c22Actual_midpoint_circuit_of_rank21_le q E hCyc hLeft hRight hLower⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
