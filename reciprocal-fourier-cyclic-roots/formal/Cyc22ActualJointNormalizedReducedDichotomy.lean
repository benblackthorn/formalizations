module

public import Cyc22ActualJointNormalizedCRTSupport
public import Cyc22ReducedChannelSupportDichotomy

public section

/-! Supply the realized off-shore signs and joint nonzero residue to the conditional k10 support
dichotomy. The frequency budgets are the support cardinalities of the two normalized transforms
at the named root mapping to the original q^12. Their positivity is a both-live input condition,
not a residue nonvanishing claim. The remaining lattice condition is
`ReducedPolynomialCapacity`. A normalization is local to its chosen direction: forming the
opposite orientation does not require the same common scalar. No reverse orientation
construction, Paley case, or rank conclusion. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval)

attribute [local instance] c22MatchedCyclotomic11Field

namespace C22MatchedJointNormalizedCRT

/-- Finite support on the eleven literal residue labels, before any
comparison with the support of the reduction. -/
@[expose] def coefficientSupport {K : Type*} [Zero K] (f : ZMod 11 → K) : Finset (ZMod 11) := by
  classical
  exact Finset.univ.filter (fun r => f r ≠ 0)

theorem mem_coefficientSupport {K : Type*} [Zero K] (f : ZMod 11 → K) (r : ZMod 11) :
    r ∈ coefficientSupport f ↔ f r ≠ 0 := by
  classical
  simp [coefficientSupport]

private theorem coefficientSupport_eq_of_zeroPattern {K L : Type*} [Zero K] [Zero L]
    (f : ZMod 11 → K) (g : ZMod 11 → L) (h : ∀ r, f r = 0 ↔ g r = 0) :
    coefficientSupport f = coefficientSupport g := by
  ext r
  simpa only [mem_coefficientSupport] using not_congr (h r)

variable {q : C22ProjectiveRoot} {a b : ZMod 11 → C22MatchedCyclotomic11}
  (W : C22MatchedJointNormalizedCRT q a b)

/-- Support of the scaled left signal in the cyclotomic field. -/
abbrev leftSupport : Finset (ZMod 11) := coefficientSupport W.leftK
/-- Support of the scaled right signal in the cyclotomic field. -/
abbrev rightSupport : Finset (ZMod 11) := coefficientSupport W.rightK
/-- Frequency support of the normalized sum channel. -/
abbrev plusFrequencySupport : Finset (ZMod 11) :=
  coefficientSupport (fourierEval c22MatchedCyclotomic11Generator W.plusK)
/-- Frequency support of the normalized difference channel. -/
abbrev minusFrequencySupport : Finset (ZMod 11) :=
  coefficientSupport (fourierEval c22MatchedCyclotomic11Generator W.minusK)

/-- Reduction of the integral sum at the matched residue prime. -/
abbrev plusReduced (r : ZMod 11) : ZMod 11 :=
  c22MatchedCyclotomic11ResidueMap q (W.plusInt r)
/-- Reduction of the integral difference at the matched residue prime. -/
abbrev minusReduced (r : ZMod 11) : ZMod 11 :=
  c22MatchedCyclotomic11ResidueMap q (W.minusInt r)

/-- The single open lattice input consists of the two independently
budgeted degree memberships after the same joint normalization W. -/
@[expose] def ReducedPolynomialCapacity : Prop :=
  C22InReducedPolynomialSpace (W.plusFrequencySupport.card - 1) W.plusReduced ∧
  C22InReducedPolynomialSpace (W.minusFrequencySupport.card - 1) W.minusReduced

theorem reduced_signs :
    C22ReducedChannelSigns W.leftSupport W.rightSupport W.plusReduced W.minusReduced := by
  classical
  constructor
  · intro r hr
    have hK : W.rightK r = 0 := by
      by_contra h
      exact hr ((mem_coefficientSupport W.rightK r).mpr h)
    have hInt : W.right r = 0 :=
      (NumberField.RingOfIntegers.coe_eq_zero_iff (K := C22MatchedCyclotomic11)).mp hK
    simp only [plusReduced,minusReduced,plusInt,minusInt,hInt,add_zero,sub_zero]
  · intro r hr
    have hK : W.leftK r = 0 := by
      by_contra h
      exact hr ((mem_coefficientSupport W.leftK r).mpr h)
    have hInt : W.left r = 0 :=
      (NumberField.RingOfIntegers.coe_eq_zero_iff (K := C22MatchedCyclotomic11)).mp hK
    simp only [plusReduced,minusReduced,plusInt,minusInt,hInt,zero_add,zero_sub,map_neg,neg_neg]

theorem reduced_joint_live : W.plusReduced ≠ 0 ∨ W.minusReduced ≠ 0 := by
  obtain ⟨r,hr⟩ := W.primitiveChannelResidue
  exact hr.elim (fun h => Or.inl (fun hz => h (congrFun hz r)))
    (fun h => Or.inr (fun hz => h (congrFun hz r)))

/-- Literal four-tag readback from the exact support descent followed
by W. Inputs here are the original inr (Fourier) labels; outputs the
original inl (coordinate) labels. -/
@[expose] def HasOriginalTagPatterns (d : FourierTag22 → ℂ) : Prop :=
  ∀ r : ZMod 11,
    (W.leftK r = 0 ↔ d (Sum.inr (c22ActualSiteAtCRT 0 r)) = 0) ∧
    (W.rightK r = 0 ↔ d (Sum.inr (c22ActualSiteAtCRT 1 r)) = 0) ∧
    (fourierEval c22MatchedCyclotomic11Generator W.plusK r = 0 ↔
      d (Sum.inl (c22ActualSiteAtCRT 0 r)) = 0) ∧
    (fourierEval c22MatchedCyclotomic11Generator W.minusK r = 0 ↔
      d (Sum.inl (c22ActualSiteAtCRT 1 r)) = 0)

theorem originalTagSupport_readback (d : FourierTag22 → ℂ) (h : W.HasOriginalTagPatterns d) :
    W.leftSupport = coefficientSupport (fun r => d (Sum.inr (c22ActualSiteAtCRT 0 r))) ∧
    W.rightSupport = coefficientSupport (fun r => d (Sum.inr (c22ActualSiteAtCRT 1 r))) ∧
    W.plusFrequencySupport = coefficientSupport (fun r => d (Sum.inl (c22ActualSiteAtCRT 0 r))) ∧
    W.minusFrequencySupport = coefficientSupport (fun r => d (Sum.inl (c22ActualSiteAtCRT 1 r))) :=
  ⟨coefficientSupport_eq_of_zeroPattern _ _ (fun r => (h r).1),
   coefficientSupport_eq_of_zeroPattern _ _ (fun r => (h r).2.1),
   coefficientSupport_eq_of_zeroPattern _ _ (fun r => (h r).2.2.1),
   coefficientSupport_eq_of_zeroPattern _ _ (fun r => (h r).2.2.2)⟩

/-- Alternative support inequalities according to coincidence of the reduced channels. -/
@[expose] def ReducedSupportDichotomy : Prop :=
  let A := W.leftSupport
  let B := W.rightSupport
  let eU := W.plusFrequencySupport.card
  let eV := W.minusFrequencySupport.card
  let rigid := C22ReducedChannelsCoincident W.plusReduced W.minusReduced
  (rigid ∧ min A.card B.card + 12 ≤ A.card + B.card + min eU eV) ∨
  (¬ rigid ∧ min eU eV + 12 ≤ min A.card B.card + (eU + eV))

theorem reducedSupportDichotomy_of_capacity
    (hPlus : W.plusFrequencySupport.Nonempty) (hMinus : W.minusFrequencySupport.Nonempty)
    (hCapacity : W.ReducedPolynomialCapacity) : W.ReducedSupportDichotomy :=
  c22_reduced_channel_support_dichotomy W.leftSupport W.rightSupport
    W.plusFrequencySupport.card W.minusFrequencySupport.card hPlus.card_pos hMinus.card_pos
    W.plusReduced W.minusReduced hCapacity.1 hCapacity.2 W.reduced_signs W.reduced_joint_live

end C22MatchedJointNormalizedCRT

/-- The existing exact support descent and normalization furnish a
same-root W with all four literal support patterns, independently of
membership in the reduced polynomial space. -/
theorem c22Actual_relation_exists_jointNormalizedTagFrame
    (q : C22ProjectiveRoot) (d : FourierTag22 → ℂ)
    (hRel : (∑ i : FourierTag22, d i • (c22PhysicalProjectiveDecone q).form i) = 0)
    (hFourierNZ : ∃ (s : Fin 2) (r : ZMod 11),
      d (Sum.inr (c22ActualSiteAtCRT s r)) ≠ 0) :
    ∃ a b : ZMod 11 → C22MatchedCyclotomic11,
      ∃ W : C22MatchedJointNormalizedCRT q a b, W.HasOriginalTagPatterns d :=
  c22Actual_relation_exists_jointNormalizedCRT q d hRel hFourierNZ

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
