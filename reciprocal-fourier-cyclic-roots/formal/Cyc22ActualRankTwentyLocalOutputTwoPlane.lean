module

public import Cyc22ActualRankTwentyFieldOutputPlane
public import Cyc22ActualLocalTwoColumnDivisorPivot
public import Cyc22ActualMatchedCyclotomic11JointNormalization

public section

/-! Independently localize the output field plane. Clear one common denominator of its two
original coordinate columns, then choose a divisor-min pivot among output minors. This is not
the image of the input lattice under multiplication by 11 or 22. The input tags of a
reconstructed output relation are only claimed to be field-valued. No full-support output lift
or rank-twenty case. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] c22MatchedCyclotomic11Field
attribute [local instance] c22MatchedCyclotomic11ResidueIdeal_isPrime

/-- Integral output representatives attached to a given local input plane. -/
structure C22ActualLocalOutputTwoPlane {q : C22ProjectiveRoot} {E : Finset FourierTag22}
    (P : C22ActualLocalInputTwoPlane q E) where
  /-- Cyclotomic integer used to clear denominators on the output plane. -/
  denominator : C22MatchedCyclotomic11Integers
  denominator_ne_zero : denominator ≠ 0
  /-- First output column over the localized ring of integers. -/
  firstIntegral : Fin 22 → C22MatchedCyclotomic11AtResiduePrime q
  /-- Second output column over the localized ring of integers. -/
  secondIntegral : Fin 22 → C22MatchedCyclotomic11AtResiduePrime q
  firstIntegral_map (k : Fin 22) :
    c22MatchedCyclotomic11LocalToField q (firstIntegral k) =
      algebraMap C22MatchedCyclotomic11Integers C22MatchedCyclotomic11 denominator *
        P.firstFieldOutput k
  secondIntegral_map (k : Fin 22) :
    c22MatchedCyclotomic11LocalToField q (secondIntegral k) =
      algebraMap C22MatchedCyclotomic11Integers C22MatchedCyclotomic11 denominator *
        P.secondFieldOutput k
  /-- First pivot position for the output columns. -/
  firstPivot : Fin 22
  /-- Second pivot position for the output columns. -/
  secondPivot : Fin 22
  pivots_distinct : firstPivot ≠ secondPivot
  firstPivot_selected : Sum.inl firstPivot ∈ E
  secondPivot_selected : Sum.inl secondPivot ∈ E
  /-- Normalization of the two output columns at their pivots. -/
  chart : C22LiteralTwoPivotColumns firstIntegral secondIntegral firstPivot secondPivot
  chart_span : c22LiteralMappedTwoColumnSpan (c22MatchedCyclotomic11LocalToField q)
      chart.first chart.second = P.fieldOutputSpan
  first_supported : ∀ a : Fin 22, Sum.inl a ∉ E → chart.first a = 0
  second_supported : ∀ a : Fin 22, Sum.inl a ∉ E → chart.second a = 0

namespace C22ActualLocalOutputTwoPlane

variable {q : C22ProjectiveRoot} {E : Finset FourierTag22} {P : C22ActualLocalInputTwoPlane q E}

/-- Residue of the first normalized output column. -/
@[expose] def firstReduced (C : C22ActualLocalOutputTwoPlane P) : Fin 22 → ZMod 11 :=
  c22MatchedCyclotomic11LocalResidueMap q ∘ C.chart.first

/-- Residue of the second normalized output column. -/
@[expose] def secondReduced (C : C22ActualLocalOutputTwoPlane P) : Fin 22 → ZMod 11 :=
  c22MatchedCyclotomic11LocalResidueMap q ∘ C.chart.second

theorem reduced_pivot_identity (C : C22ActualLocalOutputTwoPlane P) :
    C.firstReduced C.firstPivot = 1 ∧ C.firstReduced C.secondPivot = 0 ∧
    C.secondReduced C.firstPivot = 0 ∧ C.secondReduced C.secondPivot = 1 := by
  obtain ⟨hFi, hFj, hSi, hSj⟩ := C.chart.pivotValues (c22MatchedCyclotomic11LocalToField q)
    (c22MatchedCyclotomic11LocalToField_injective q)
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [firstReduced, Function.comp_apply, hFi, map_one]
  · simp only [firstReduced, Function.comp_apply, hFj, map_zero]
  · simp only [secondReduced, Function.comp_apply, hSi, map_zero]
  · simp only [secondReduced, Function.comp_apply, hSj, map_one]

theorem reduced_independent (C : C22ActualLocalOutputTwoPlane P) (a b : ZMod 11)
    (h : ∀ j : Fin 22, a * C.firstReduced j + b * C.secondReduced j = 0) : a = 0 ∧ b = 0 := by
  obtain ⟨hFi, hFj, hSi, hSj⟩ := C.reduced_pivot_identity
  exact ⟨by simpa only [hFi, hSi, mul_one, mul_zero, add_zero] using h C.firstPivot,
    by simpa only [hFj, hSj, mul_one, mul_zero, zero_add] using h C.secondPivot⟩

end C22ActualLocalOutputTwoPlane

namespace C22ActualLocalInputTwoPlane

variable {q : C22ProjectiveRoot} {E : Finset FourierTag22}

theorem exists_localOutputTwoPlane (P : C22ActualLocalInputTwoPlane q E)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hRank : (c22PhysicalProjectiveDecone q).centralRank E = 20) :
    Nonempty (C22ActualLocalOutputTwoPlane P) := by
  classical
  obtain ⟨i₀,j₀,hBasis⟩ := P.exists_fieldOutput_nonzero_minor hLeft hRight hRank
  let x : Sum (Fin 22) (Fin 22) → C22MatchedCyclotomic11 :=
    Sum.elim P.firstFieldOutput P.secondFieldOutput
  obtain ⟨d,hd,z,hz⟩ := c22_exists_common_denominator_of_pointwise_fractions
    (c22MatchedCyclotomic11_exists_integer_fraction q) x
  let s := algebraMap C22MatchedCyclotomic11Integers C22MatchedCyclotomic11 d
  have hs : s ≠ 0 := fun h => hd ((NumberField.RingOfIntegers.coe_eq_zero_iff
    (K := C22MatchedCyclotomic11)).mp h)
  let φ := c22MatchedCyclotomic11LocalToField q
  have hφ : Function.Injective φ := c22MatchedCyclotomic11LocalToField_injective q
  let X (a : Fin 22) := c22MatchedCyclotomic11ToLocalRing q (z (.inl a))
  let Y (a : Fin 22) := c22MatchedCyclotomic11ToLocalRing q (z (.inr a))
  have hX (a : Fin 22) : φ (X a) = s * P.firstFieldOutput a := by
    simpa only [φ, X, s, x, Sum.elim_inl, c22MatchedCyclotomic11LocalToField_algebraMap]
      using (hz (.inl a)).symm
  have hY (a : Fin 22) : φ (Y a) = s * P.secondFieldOutput a := by
    simpa only [φ, Y, s, x, Sum.elim_inr, c22MatchedCyclotomic11LocalToField_algebraMap]
      using (hz (.inr a)).symm
  have hMinor : c22LiteralTwoColumnMinor X Y i₀ j₀ ≠ 0 := by
    intro h
    have hScale : φ (c22LiteralTwoColumnMinor X Y i₀ j₀) =
        s^2 * c22LiteralTwoColumnMinor P.firstFieldOutput P.secondFieldOutput i₀ j₀ := by
      simp only [c22LiteralTwoColumnMinor, map_mul, map_sub, hX, hY]
      ring
    rw [h, map_zero] at hScale
    exact mul_ne_zero (pow_ne_zero 2 hs) hBasis hScale.symm
  obtain ⟨i,j,hij,hδ,hDiv⟩ := c22_exists_localLiteralTwoColumnDivisorPivot q X Y ⟨i₀,j₀,hMinor⟩
  let C := c22LiteralTwoPivotColumnsOfDivides X Y i j hδ hDiv
  have hSpan : c22LiteralMappedTwoColumnSpan φ X Y = P.fieldOutputSpan := by
    ext w
    constructor
    · intro hw
      obtain ⟨a,b,hEq⟩ := (Submodule.mem_span_pair (R := C22MatchedCyclotomic11)).mp hw
      apply (Submodule.mem_span_pair (R := C22MatchedCyclotomic11)).mpr
      refine ⟨a*s,b*s,?_⟩
      funext k
      have hk := congrFun hEq k
      change a * φ (X k) + b * φ (Y k) = w k at hk
      change (a*s) * P.firstFieldOutput k + (b*s) * P.secondFieldOutput k = w k
      rw [hX,hY] at hk
      simpa only [mul_assoc] using hk
    · intro hw
      obtain ⟨a,b,hEq⟩ := (Submodule.mem_span_pair (R := C22MatchedCyclotomic11)).mp hw
      apply (Submodule.mem_span_pair (R := C22MatchedCyclotomic11)).mpr
      refine ⟨a*s⁻¹,b*s⁻¹,?_⟩
      funext k
      change (a*s⁻¹) * φ (X k) + (b*s⁻¹) * φ (Y k) = w k
      have hA : (a*s⁻¹)*s = a := by rw [mul_assoc, inv_mul_cancel₀ hs, mul_one]
      have hB : (b*s⁻¹)*s = b := by rw [mul_assoc, inv_mul_cancel₀ hs, mul_one]
      calc
        _ = ((a*s⁻¹)*s) * P.firstFieldOutput k + ((b*s⁻¹)*s) * P.secondFieldOutput k := by
          rw [hX,hY]
          ring
        _ = _ := by
          rw [hA,hB]
          exact congrFun hEq k
  have hCSpan : c22LiteralMappedTwoColumnSpan φ C.first C.second = P.fieldOutputSpan :=
    (C.mapped_span_eq φ hφ).trans hSpan
  have hSupport (w : Fin 22 → C22MatchedCyclotomic11AtResiduePrime q)
      (hw : φ ∘ w ∈ c22LiteralMappedTwoColumnSpan φ C.first C.second)
      (a : Fin 22) (ha : Sum.inl a ∉ E) : w a = 0 := by
    rw [hCSpan] at hw
    have hOff := ((P.fieldOutputSpan_iff hLeft hRight hRank _).mp hw).2
    apply hφ
    rw [map_zero]
    exact hOff (.inl a) ha
  have hF := hSupport C.first (Submodule.subset_span (by simp))
  have hS := hSupport C.second (Submodule.subset_span (by simp))
  obtain ⟨hFi, _hFj, _hSi, hSj⟩ := C.pivotValues φ hφ
  have hi : Sum.inl i ∈ E := by
    by_contra hi
    have hBad : (1 : C22MatchedCyclotomic11) = 0 := by
      simpa only [map_one,map_zero] using congrArg φ (hFi.symm.trans (hF i hi))
    exact one_ne_zero hBad
  have hj : Sum.inl j ∈ E := by
    by_contra hj
    have hBad : (1 : C22MatchedCyclotomic11) = 0 := by
      simpa only [map_one,map_zero] using congrArg φ (hSj.symm.trans (hS j hj))
    exact one_ne_zero hBad
  exact ⟨{
    denominator := d
    denominator_ne_zero := hd
    firstIntegral := X
    secondIntegral := Y
    firstIntegral_map := hX
    secondIntegral_map := hY
    firstPivot := i
    secondPivot := j
    pivots_distinct := hij
    firstPivot_selected := hi
    secondPivot_selected := hj
    chart := C
    chart_span := hCSpan
    first_supported := hF
    second_supported := hS }⟩

end C22ActualLocalInputTwoPlane

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
