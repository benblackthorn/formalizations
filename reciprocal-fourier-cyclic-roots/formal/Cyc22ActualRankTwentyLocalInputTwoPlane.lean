module

public import Cyc22ActualLocalInputTaggedRelation
public import Cyc22ActualLocalTwoColumnDivisorPivot
public import Cyc22LiteralTwoPivotCoordinateSaturation
public import Cyc22ActualMatchedCyclotomic11JointNormalization

public section

/-! One common integral pivot chart of the two matched C22 directions. Clear both original
Fourier-input columns with one common denominator. Choose an integral divisor-min pivot on
literal Fourier labels, not on the output tags, and continue its two normalized columns to the
actual coordinate equations. Reducing the pivot identity preserves both independent input
directions. The chart saturates the chosen field span; this module does not identify that span
with all actual relations, saturate the transformed plane, or exclude rank twenty. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] c22MatchedCyclotomic11Field
attribute [local instance] c22MatchedCyclotomic11ResidueIdeal_isPrime

/-- Two field relations with common denominator and local integral input data. -/
structure C22ActualLocalInputTwoPlane (q : C22ProjectiveRoot) (E : Finset FourierTag22) where
  /-- First field-valued relation on the 44 tagged columns. -/
  firstField : FourierTag22 → C22MatchedCyclotomic11
  /-- Second field-valued relation on the 44 tagged columns. -/
  secondField : FourierTag22 → C22MatchedCyclotomic11
  firstField_relation : C22MatchedFieldTaggedRelation firstField
  secondField_relation : C22MatchedFieldTaggedRelation secondField
  /-- Cyclotomic integer used to clear denominators on the input plane. -/
  denominator : C22MatchedCyclotomic11Integers
  denominator_ne_zero : denominator ≠ 0
  /-- First input column over the localized ring of integers. -/
  firstIntegral : Fin 22 → C22MatchedCyclotomic11AtResiduePrime q
  /-- Second input column over the localized ring of integers. -/
  secondIntegral : Fin 22 → C22MatchedCyclotomic11AtResiduePrime q
  firstIntegral_map (j : Fin 22) :
    c22MatchedCyclotomic11LocalToField q (firstIntegral j) =
      algebraMap C22MatchedCyclotomic11Integers C22MatchedCyclotomic11 denominator *
        firstField (.inr j)
  secondIntegral_map (j : Fin 22) :
    c22MatchedCyclotomic11LocalToField q (secondIntegral j) =
      algebraMap C22MatchedCyclotomic11Integers C22MatchedCyclotomic11 denominator *
        secondField (.inr j)
  /-- First pivot position for the input columns. -/
  pivotFirst : Fin 22
  /-- Second pivot position for the input columns. -/
  pivotSecond : Fin 22
  pivot_distinct : pivotFirst ≠ pivotSecond
  pivotFirst_mem : Sum.inr pivotFirst ∈ E
  pivotSecond_mem : Sum.inr pivotSecond ∈ E
  /-- Normalization of the two input columns at the chosen pivots. -/
  chart : C22LiteralTwoPivotColumns firstIntegral secondIntegral pivotFirst pivotSecond
  first_supported : ∀ k : FourierTag22, k ∉ E → c22MatchedLocalRelationOfInput q chart.first k = 0
  second_supported : ∀ k : FourierTag22, k ∉ E → c22MatchedLocalRelationOfInput q chart.second k = 0

namespace C22ActualLocalInputTwoPlane

variable {q : C22ProjectiveRoot} {E : Finset FourierTag22}

theorem actual_coordinate_equations (P : C22ActualLocalInputTwoPlane q E) :
    C22MatchedLocalTaggedRelation q (c22MatchedLocalRelationOfInput q P.chart.first) ∧
      C22MatchedLocalTaggedRelation q (c22MatchedLocalRelationOfInput q P.chart.second) :=
  ⟨c22MatchedLocalRelationOfInput_isRelation q P.chart.first,
    c22MatchedLocalRelationOfInput_isRelation q P.chart.second⟩

end C22ActualLocalInputTwoPlane

/-- The literal rank-20 11+11 assumption supplies the chart on the two
already-descended directions, with the same original supports. -/
theorem c22Actual_rankTwenty_localInputTwoPlane (q : C22ProjectiveRoot)
    (E : Finset FourierTag22) (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hRank20 : (c22PhysicalProjectiveDecone q).centralRank E = 20) :
    Nonempty (C22ActualLocalInputTwoPlane q E) := by
  classical
  obtain ⟨i₀, j₀, _hij₀, _hi₀, _hj₀, u, v, hu, hv, hOff, huI, _huJ, hvI, hvJ, _hMinor, _hindep⟩ :=
    c22Actual_exists_matchedField_rankTwentyTwoPivotDirections q E hLeft hRight hRank20
  let x : Sum (Fin 22) (Fin 22) → C22MatchedCyclotomic11
    | .inl j => u (.inr j)
    | .inr j => v (.inr j)
  obtain ⟨d, hd, z, hz⟩ := c22_exists_common_denominator_of_pointwise_fractions
    (c22MatchedCyclotomic11_exists_integer_fraction q) x
  let s := algebraMap C22MatchedCyclotomic11Integers C22MatchedCyclotomic11 d
  let φ := c22MatchedCyclotomic11LocalToField q
  have hFaith : Function.Injective φ := c22MatchedCyclotomic11LocalToField_injective q
  have hs : s ≠ 0 := fun h => hd ((NumberField.RingOfIntegers.coe_eq_zero_iff
    (K := C22MatchedCyclotomic11)).mp h)
  let X (j : Fin 22) := c22MatchedCyclotomic11ToLocalRing q (z (.inl j))
  let Y (j : Fin 22) := c22MatchedCyclotomic11ToLocalRing q (z (.inr j))
  have hX (j : Fin 22) : φ (X j) = s * u (.inr j) := by
    simpa only [φ, X, s, x, c22MatchedCyclotomic11LocalToField_algebraMap] using (hz (.inl j)).symm
  have hY (j : Fin 22) : φ (Y j) = s * v (.inr j) := by
    simpa only [φ, Y, s, x, c22MatchedCyclotomic11LocalToField_algebraMap] using (hz (.inr j)).symm
  have hMinor : c22LiteralTwoColumnMinor X Y i₀ j₀ ≠ 0 := by
    intro h
    have hZ : (s * u (.inr i₀)) * (s * v (.inr j₀)) = 0 := by
      simpa only [c22LiteralTwoColumnMinor, map_sub, map_mul, map_zero, hX, hY, hvI,
        mul_zero, zero_mul, sub_zero] using congrArg φ h
    exact (mul_ne_zero (mul_ne_zero hs huI) (mul_ne_zero hs hvJ)) hZ
  obtain ⟨i, j, hij, hδ, hDiv⟩ :=
      c22_exists_localLiteralTwoColumnDivisorPivot q X Y ⟨i₀, j₀, hMinor⟩
  let F := c22LiteralTwoPivotColumnsOfDivides X Y i j hδ hDiv
  have hSupport (w : Fin 22 → C22MatchedCyclotomic11AtResiduePrime q)
      (hw : φ ∘ w ∈ c22LiteralMappedTwoColumnSpan φ F.first F.second) :
      ∀ k : FourierTag22, k ∉ E → c22MatchedLocalRelationOfInput q w k = 0 := by
    rw [F.mapped_span_eq φ hFaith] at hw
    obtain ⟨a, b, hab⟩ := (Submodule.mem_span_pair (R := C22MatchedCyclotomic11)).mp hw
    have hInput (l : Fin 22) : φ (w l) = (a * s) * u (.inr l) + (b * s) * v (.inr l) := by
      have h := (congrFun hab l).symm
      change φ (w l) = a * φ (X l) + b * φ (Y l) at h
      rw [h, hX, hY]
      simp only [mul_assoc]
    intro k hk
    apply hFaith
    simpa only [(hOff k hk).1, (hOff k hk).2, mul_zero, add_zero, map_zero] using
      c22MatchedLocalRelationOfInput_map_eq_combo q w u v hu hv (a * s) (b * s) hInput k
  have hFirst := hSupport F.first (Submodule.subset_span (by simp))
  have hSecond := hSupport F.second (Submodule.subset_span (by simp))
  obtain ⟨hFi, _hFj, _hSi, hSj⟩ := F.pivotValues φ hFaith
  have hiE : Sum.inr i ∈ E := by
    by_contra h
    have hZero : F.first i = 0 := hFirst (Sum.inr i) h
    have hBad : (1 : C22MatchedCyclotomic11) = 0 := by
      simpa only [map_one, map_zero] using congrArg φ (hFi.symm.trans hZero)
    exact one_ne_zero hBad
  have hjE : Sum.inr j ∈ E := by
    by_contra h
    have hZero : F.second j = 0 := hSecond (Sum.inr j) h
    have hBad : (1 : C22MatchedCyclotomic11) = 0 := by
      simpa only [map_one, map_zero] using congrArg φ (hSj.symm.trans hZero)
    exact one_ne_zero hBad
  exact ⟨{
    firstField := u
    secondField := v
    firstField_relation := hu
    secondField_relation := hv
    denominator := d
    denominator_ne_zero := hd
    firstIntegral := X
    secondIntegral := Y
    firstIntegral_map := hX
    secondIntegral_map := hY
    pivotFirst := i
    pivotSecond := j
    pivot_distinct := hij
    pivotFirst_mem := hiE
    pivotSecond_mem := hjE
    chart := F
    first_supported := hFirst
    second_supported := hSecond }⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
