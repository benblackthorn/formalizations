module

public import Cyc22R3W1TransportedQuarticContradiction
public import Cyc22R3W1AffineHoleCharts
public import Cyc22ActualMatchedM10MomentOnlyInputs

public section

/-! The two actual w=1 moment fields using the separately proved affine chart transport.
Transport the exact square witness, then apply the canonical coefficient obstruction. In the
forward-rigid case the reverse normalization keeps the literal (A,B) masks and their original
reduced signs. Only the positive Fourier output budget is read through reflection. In the
inverse-rigid case the original forward normalization keeps (a,b); the ξ⁻¹ outputs have those
masks at exactly the same sites. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Polynomial Legendre.Kary.Signed.Laurent.FourierNewton
open C22MatchedJointNormalizedCRT (mem_coefficientSupport)

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact
attribute [local instance] c22MatchedCyclotomic11Field
attribute [local instance] c22MatchedCyclotomic11CharZero

theorem c22R3W1_no_quarticSquareWitness {C D : Finset (ZMod 11)} :
    ¬ Nonempty (C22R3W1QuarticSquareWitness C D) := by
  rintro ⟨J⟩
  obtain ⟨u, v, hu, hChart, hSquare⟩ := c22R3W1_exists_normalized_affine_square
    J.overlap J.absentMinus J.absentPlus J.a J.b J.c J.d J.k
    J.overlap_ne_minus J.overlap_ne_plus J.absent_distinct J.square
  unfold c22R3W1AffineMonicQuartic at hSquare
  exact J.false_of_affineTransported_readbacks u v hChart ⟨_, _, _, _, hSquare⟩

private theorem c22R3W1_mem_supportSites
    (f : ZMod 11 → C22MatchedCyclotomic11) (x : ZMod 11) :
    x ∈ supportSites f ↔ f x ≠ 0 := by
  classical
  simp only [supportSites, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem c22R3W1_joint_field_masks
    {q : C22ProjectiveRoot} {a b : ZMod 11 → C22MatchedCyclotomic11}
    (W : C22MatchedJointNormalizedCRT q a b) :
    W.leftSupport = supportSites a ∧ W.rightSupport = supportSites b ∧
      W.plusFrequencySupport = supportSites (c22M10MatchedForwardPlus a b) ∧
      W.minusFrequencySupport = supportSites (c22M10MatchedForwardMinus a b) := by
  obtain ⟨hA, hB, _, _, hU, hV⟩ := W.exact_field_zero_patterns
  exact ⟨c22M10_coefficientSupport_eq_supportSites hA, c22M10_coefficientSupport_eq_supportSites hB,
    c22M10_coefficientSupport_eq_supportSites hU, c22M10_coefficientSupport_eq_supportSites hV⟩

private theorem c22R3W1_scaled_reverse_zero_iff
    {s x y : C22MatchedCyclotomic11} (hs : s ≠ 0) (h : s * x = 22 * (s * y)) : x = 0 ↔ y = 0 := by
  have h22 : (22 : C22MatchedCyclotomic11) ≠ 0 := by norm_num
  have hZero := congrArg (fun z : C22MatchedCyclotomic11 => z = 0) h
  simpa only [mul_eq_zero, hs, h22, false_or] using Iff.of_eq hZero

/-- This reflection is only an intermediate field-frequency readback.
It does not change either reverse input mask or its reduced signs. -/
theorem C22MatchedM10RigidityFrame.w1_reverse_frequency_cards
    {q : C22ProjectiveRoot} {a b : ZMod 11 → C22MatchedCyclotomic11}
    (F : C22MatchedM10RigidityFrame q a b) :
    F.reverse.plusFrequencySupport.card = (supportSites a).card ∧
      F.reverse.minusFrequencySupport.card = (supportSites b).card := by
  let ξ := c22MatchedCyclotomic11Generator
  let W := F.forward
  let A := c22M10MatchedForwardPlus a b
  let B := c22M10MatchedForwardMinus a b
  have hA (r : ZMod 11) : W.reverseInputPlus r = W.scale * A r := by
    simp only [C22MatchedJointNormalizedCRT.reverseInputPlus, A, c22M10MatchedForwardPlus,
      fourierEval, W.plus_scaled, mul_assoc, Finset.mul_sum]
  have hB (r : ZMod 11) : W.reverseInputMinus r = W.scale * B r := by
    simp only [C22MatchedJointNormalizedCRT.reverseInputMinus, B, c22M10MatchedForwardMinus,
      fourierEval, W.minus_scaled, mul_assoc, Finset.mul_sum]
  have hPlusScale (x : ZMod 11) :
      fourierEval ξ (fun r => W.reverseInputPlus r + W.reverseInputMinus r) x =
      W.scale * fourierEval ξ (fun r => A r + B r) x := by
    simp only [fourierEval, hA, hB, ← mul_add, mul_assoc, Finset.mul_sum]
  have hMinusScale (x : ZMod 11) :
      fourierEval ξ (fun r => W.reverseInputPlus r - W.reverseInputMinus r) x =
      W.scale * fourierEval ξ (fun r => A r - B r) x := by
    simp only [fourierEval, hA, hB, ← mul_sub, mul_assoc, Finset.mul_sum]
  have hPlus (x : ZMod 11) : fourierEval ξ (fun r => A r + B r) x = 0 ↔ a (-x) = 0 := by
    apply c22R3W1_scaled_reverse_zero_iff W.scale_ne_zero
    exact (hPlusScale x).symm.trans ((W.reverse_positive_output x).1.trans
      (congrArg (fun z : C22MatchedCyclotomic11 => 22 * z) (W.left_scaled (-x))))
  have hMinus (x : ZMod 11) : fourierEval ξ (fun r => A r - B r) x = 0 ↔ b (-x) = 0 := by
    apply c22R3W1_scaled_reverse_zero_iff W.scale_ne_zero
    exact (hMinusScale x).symm.trans ((W.reverse_positive_output x).2.trans
      (congrArg (fun z : C22MatchedCyclotomic11 => 22 * z) (W.right_scaled (-x))))
  obtain ⟨_, _, _, _, hFPlus, hFMinus⟩ := F.reverse.exact_field_zero_patterns
  have hSetPlus : F.reverse.plusFrequencySupport = c22ReflectResidueMask (supportSites a) := by
    ext x
    simp only [mem_coefficientSupport, c22_mem_reflectResidueMask, c22R3W1_mem_supportSites]
    exact not_congr ((hFPlus x).trans (hPlus x))
  have hSetMinus : F.reverse.minusFrequencySupport = c22ReflectResidueMask (supportSites b) := by
    ext x
    simp only [mem_coefficientSupport, c22_mem_reflectResidueMask, c22R3W1_mem_supportSites]
    exact not_congr ((hFMinus x).trans (hMinus x))
  exact ⟨(congrArg Finset.card hSetPlus).trans (c22_card_reflectResidueMask _),
    (congrArg Finset.card hSetMinus).trans (c22_card_reflectResidueMask _)⟩

private theorem c22R3W1_inverse_output_sites (q : C22ProjectiveRoot)
    (a b : ZMod 11 → C22MatchedCyclotomic11) :
    let ξ := c22MatchedCyclotomic11Generator
    let A := c22M10MatchedForwardPlus a b
    let B := c22M10MatchedForwardMinus a b
    supportSites (fourierEval ξ⁻¹ (fun r => A r + B r)) = supportSites a ∧
      supportSites (fourierEval ξ⁻¹ (fun r => A r - B r)) = supportSites b := by
  intro ξ A B
  constructor
  · ext x
    simp only [c22R3W1_mem_supportSites]
    exact not_congr ((c22PrimeEleven_inverseChannel_sameSite_zero_iff
      (c22MatchedCyclotomic11Generator_isPrimitiveRoot q) a b x).2.2.1)
  · ext x
    simp only [c22R3W1_mem_supportSites]
    exact not_congr ((c22PrimeEleven_inverseChannel_sameSite_zero_iff
      (c22MatchedCyclotomic11Generator_isPrimitiveRoot q) a b x).2.2.2)

private theorem c22R3W1_five_five {p q : ℕ} (h : p + q = 10) (hm : min p q = 5) :
    p = 5 ∧ q = 5 := by
  have hp := min_le_left p q
  have hq := min_le_right p q
  omega

private theorem c22R3W1_seven_three {p q : ℕ} (h : p + q = 10) (hm : min p q = 3) :
    (p = 7 ∧ q = 3) ∨ (p = 3 ∧ q = 7) := by
  rcases le_total p q with hpq | hqp
  · rw [min_eq_left hpq] at hm
    exact Or.inr ⟨hm, by omega⟩
  · rw [min_eq_right hqp] at hm
    exact Or.inl ⟨by omega, hm⟩

theorem C22MatchedM10RigidityFrame.forward_moment_at_overlap_one
    {q : C22ProjectiveRoot} {a b : ZMod 11 → C22MatchedCyclotomic11}
    (F : C22MatchedM10RigidityFrame q a b)
    (hScope : C22M10ThreeMomentScope (c22M10MatchedForwardStats a b)
      (C22ReducedChannelsCoincident F.forward.plusReduced F.forward.minusReduced)
      (C22ReducedChannelsCoincident F.reverse.plusReduced F.reverse.minusReduced))
    (hOverlap : c22M10OutputOverlap c22MatchedCyclotomic11Generator a b = 1) : False := by
  obtain ⟨_, hNot, hr, hs, ht, he⟩ := hScope
  obtain ⟨hC, hD, _, _⟩ := c22R3W1_joint_field_masks F.reverse
  obtain ⟨hU, hV⟩ := F.w1_reverse_frequency_cards
  have hMasks : F.reverse.leftSupport.card = 5 ∧ F.reverse.rightSupport.card = 5 := by
    rw [hC, hD]
    exact c22R3W1_five_five ht he
  have hOrder : (F.reverse.plusFrequencySupport.card = 7 ∧
      F.reverse.minusFrequencySupport.card = 3) ∨
      (F.reverse.plusFrequencySupport.card = 3 ∧ F.reverse.minusFrequencySupport.card = 7) := by
    rw [hU, hV]
    exact c22R3W1_seven_three hs hr
  have hOne : (F.reverse.leftSupport ∩ F.reverse.rightSupport).card = 1 := by
    rw [hC, hD]
    exact hOverlap
  exact c22R3W1_no_quarticSquareWitness
    (F.reverse.w1_quarticSquare_of_card_pair hMasks.1 hMasks.2 hOne hOrder hNot)

theorem C22MatchedM10RigidityFrame.inverse_moment_at_overlap_one
    {q : C22ProjectiveRoot} {a b : ZMod 11 → C22MatchedCyclotomic11}
    (F : C22MatchedM10RigidityFrame q a b)
    (hScope : C22M10ThreeMomentScope (c22M10MatchedReverseStats a b)
      (C22ReducedChannelsCoincident F.reverse.plusReduced F.reverse.minusReduced)
      (C22ReducedChannelsCoincident F.forward.plusReduced F.forward.minusReduced))
    (hOverlap : c22M10OutputOverlap c22MatchedCyclotomic11Generator⁻¹
      (c22M10MatchedForwardPlus a b) (c22M10MatchedForwardMinus a b) = 1) : False := by
  obtain ⟨_, hNot, hr, hs, ht, he⟩ := hScope
  obtain ⟨hC, hD, hU, hV⟩ := c22R3W1_joint_field_masks F.forward
  obtain ⟨hSiteC, hSiteD⟩ := c22R3W1_inverse_output_sites q a b
  have hMasks : F.forward.leftSupport.card = 5 ∧ F.forward.rightSupport.card = 5 := by
    rw [hC, hD, ← hSiteC, ← hSiteD]
    exact c22R3W1_five_five ht he
  have hOrder : (F.forward.plusFrequencySupport.card = 7 ∧
      F.forward.minusFrequencySupport.card = 3) ∨
      (F.forward.plusFrequencySupport.card = 3 ∧ F.forward.minusFrequencySupport.card = 7) := by
    rw [hU, hV]
    exact c22R3W1_seven_three hs hr
  have hOne : (F.forward.leftSupport ∩ F.forward.rightSupport).card = 1 := by
    rw [hC, hD, ← hSiteC, ← hSiteD]
    exact hOverlap
  exact c22R3W1_no_quarticSquareWitness
    (F.forward.w1_quarticSquare_of_card_pair hMasks.1 hMasks.2 hOne hOrder hNot)

/-- Exact w=1 fields for the two orientations, on the same selected normalization as its still
separate w=0 fields. -/
theorem c22ActualMatchedM10_wone_fields (q : C22ProjectiveRoot)
    (a b : ZMod 11 → C22MatchedCyclotomic11)
    (hLive : C22M10TwoChannelLive c22MatchedCyclotomic11Generator a b) :
    let F := c22MatchedM10RigidityFrame q a b hLive
    let R := C22ReducedChannelsCoincident F.forward.plusReduced F.forward.minusReduced
    let I := C22ReducedChannelsCoincident F.reverse.plusReduced F.reverse.minusReduced
    (C22M10ThreeMomentScope (c22M10MatchedForwardStats a b) R I →
      c22M10OutputOverlap c22MatchedCyclotomic11Generator a b = 1 → False) ∧
    (IsPrimitiveRoot (c22MatchedCyclotomic11Generator⁻¹) 11 →
      C22M10ThreeMomentScope (c22M10MatchedReverseStats a b) I R →
      c22M10OutputOverlap c22MatchedCyclotomic11Generator⁻¹
        (c22M10MatchedForwardPlus a b) (c22M10MatchedForwardMinus a b) = 1 → False) :=
  ⟨(c22MatchedM10RigidityFrame q a b hLive).forward_moment_at_overlap_one,
    fun _ => (c22MatchedM10RigidityFrame q a b hLive).inverse_moment_at_overlap_one⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
