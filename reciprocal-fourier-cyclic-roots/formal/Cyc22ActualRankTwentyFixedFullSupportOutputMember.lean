module

public import Cyc22ActualRankTwentyLocalOutputTwoPlane
public import Cyc22ActualCyclicFlatFullSupportRelation
public import Mathlib.Algebra.BigOperators.Ring.Finset

public section

/-! A fixed full-support field relation in the independently normalized output lattice. Start
from the actual full-support relation, descend its original tags, and use one nonzero
denominator. The selected output pivots give the integral chart coefficients. The inverse
continues the output word to a full field relation, without requiring integrality of its input
coefficients. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] c22MatchedCyclotomic11Field
attribute [local instance] c22MatchedCyclotomic11ResidueIdeal_isPrime

namespace C22ActualLocalOutputTwoPlane

variable {q : C22ProjectiveRoot} {E : Finset FourierTag22} {P : C22ActualLocalInputTwoPlane q E}

/-- Linear combination of the normalized output columns. -/
@[expose] def liftOutput (C : C22ActualLocalOutputTwoPlane P)
    (a b : C22MatchedCyclotomic11AtResiduePrime q) (k : Fin 22) :
    C22MatchedCyclotomic11AtResiduePrime q :=
  a * C.chart.first k + b * C.chart.second k

/-- Tagged field vector obtained from the lifted output coordinates. -/
@[expose] def fieldTaggedLift (C : C22ActualLocalOutputTwoPlane P)
    (a b : C22MatchedCyclotomic11AtResiduePrime q) :
    FourierTag22 → C22MatchedCyclotomic11 :=
  c22MatchedFieldTaggedFromCoordinate (c22MatchedCyclotomic11LocalToField q ∘ C.liftOutput a b)

theorem fieldTaggedLift_relation_support (C : C22ActualLocalOutputTwoPlane P)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hRank : (c22PhysicalProjectiveDecone q).centralRank E = 20)
    (a b : C22MatchedCyclotomic11AtResiduePrime q) :
    C22MatchedFieldTaggedRelation (C.fieldTaggedLift a b) ∧
      ∀ k : FourierTag22, k ∉ E → C.fieldTaggedLift a b k = 0 := by
  let φ := c22MatchedCyclotomic11LocalToField q
  have hSpan : φ ∘ C.liftOutput a b ∈ P.fieldOutputSpan := by
    rw [← C.chart_span]
    apply (Submodule.mem_span_pair (R := C22MatchedCyclotomic11)).mpr
    refine ⟨φ a,φ b,?_⟩
    funext k
    change φ a * φ (C.chart.first k) + φ b * φ (C.chart.second k) =
      φ (a * C.chart.first k + b * C.chart.second k)
    rw [map_add,map_mul,map_mul]
  exact (P.fieldOutputSpan_iff hLeft hRight hRank _).mp hSpan

theorem exists_fixed_fullSupport_output_member (C : C22ActualLocalOutputTwoPlane P)
    (hCyc : C22ActualProperBalancedCyclicFlat q E)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hRank : (c22PhysicalProjectiveDecone q).centralRank E = 20) :
    ∃ a b : C22MatchedCyclotomic11AtResiduePrime q,
      ∀ k : FourierTag22, C.fieldTaggedLift a b k ≠ 0 ↔ k ∈ E := by
  classical
  obtain ⟨d, _hd, hD, hDSupport⟩ :=
    c22Actual_exists_fullSupportRelation_of_properBalancedCyclicFlat q E hCyc
  obtain ⟨w, hw, hZero⟩ := c22Actual_matchedFieldTaggedRelation_exactSupport_descends q d hD
  have hExact (k : FourierTag22) : w k ≠ 0 ↔ k ∈ E := (not_congr (hZero k)).trans (hDSupport k)
  have hOff (k : FourierTag22) (hk : k ∉ E) : w k = 0 := by
    by_contra h
    exact hk ((hExact k).mp h)
  let W (k : Fin 22) := w (.inl k)
  have hW : W ∈ P.fieldOutputSpan := by
    apply (P.fieldOutputSpan_iff hLeft hRight hRank W).mpr
    have hTagged : c22MatchedFieldTaggedFromCoordinate W = w :=
      c22MatchedFieldTaggedFromCoordinate_recovers q w hw
    rw [hTagged]
    exact ⟨hw, hOff⟩
  let φ := c22MatchedCyclotomic11LocalToField q
  have hφ : Function.Injective φ := c22MatchedCyclotomic11LocalToField_injective q
  have hW' : W ∈ c22LiteralMappedTwoColumnSpan φ C.firstIntegral C.secondIntegral := by
    rw [← C.chart.mapped_span_eq φ hφ, C.chart_span]
    exact hW
  obtain ⟨D, hDne, z, hz⟩ := c22_exists_common_denominator_of_pointwise_fractions
    (c22MatchedCyclotomic11_exists_integer_fraction q) W
  let scale := algebraMap C22MatchedCyclotomic11Integers C22MatchedCyclotomic11 D
  have hs : scale ≠ 0 := fun h =>
    hDne ((NumberField.RingOfIntegers.coe_eq_zero_iff (K := C22MatchedCyclotomic11)).mp h)
  let a := c22MatchedCyclotomic11ToLocalRing q (z C.firstPivot)
  let b := c22MatchedCyclotomic11ToLocalRing q (z C.secondPivot)
  have hA : φ a = scale * W C.firstPivot := by
    simpa only [φ, a, scale, c22MatchedCyclotomic11LocalToField_algebraMap]
        using (hz C.firstPivot).symm
  have hB : φ b = scale * W C.secondPivot := by
    simpa only [φ, b, scale, c22MatchedCyclotomic11LocalToField_algebraMap]
        using (hz C.secondPivot).symm
  have hRead (k : Fin 22) : φ (C.liftOutput a b k) = scale * W k := by
    calc
      _ = (scale * W C.firstPivot) * φ (C.chart.first k) +
          (scale * W C.secondPivot) * φ (C.chart.second k) := by
        simp only [liftOutput, map_add, map_mul, hA, hB]
      _ = scale * (W C.firstPivot * φ (C.chart.first k) +
          W C.secondPivot * φ (C.chart.second k)) := by ring
      _ = _ := congrArg (fun t : C22MatchedCyclotomic11 => scale * t)
        (C.chart.reconstruct φ hφ hW' k).symm
  let v (k : FourierTag22) := scale * w k
  have hv : C22MatchedFieldTaggedRelation v := by
    intro t
    change (∑ k : FourierTag22, c22MatchedFieldTaggedCoefficient k t * (scale * w k)) = 0
    calc
      _ = scale * (∑ k : FourierTag22, c22MatchedFieldTaggedCoefficient k t * w k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro k _
        ring
      _ = _ := by rw [hw t,mul_zero]
  have hOutput : (φ ∘ C.liftOutput a b) = (fun k => v (.inl k)) := funext hRead
  have hTagged : C.fieldTaggedLift a b = v := by
    change c22MatchedFieldTaggedFromCoordinate (φ ∘ C.liftOutput a b) = v
    rw [hOutput,c22MatchedFieldTaggedFromCoordinate_recovers q v hv]
  refine ⟨a,b,?_⟩
  intro k
  rw [hTagged]
  change scale * w k ≠ 0 ↔ k ∈ E
  exact ⟨fun h => (hExact k).1 (fun hz => h (by rw [hz,mul_zero])),
    fun hk => mul_ne_zero hs ((hExact k).2 hk)⟩

end C22ActualLocalOutputTwoPlane

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
