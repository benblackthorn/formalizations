module

public import Cyc22ActualMatchedFieldOutputInverse
public import Cyc22ActualSameRootTwoDirectionDichotomy

public section

/-! Positive same-root readback for the two actual coordinate coefficient channels of a tagged
C22 field relation. The observed output slots remain at their literal keys. On a second positive
transform it is the Fourier-frequency key which reflects; both channels acquire the same factor
−22. No local or residue operation divides by 22. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval)

attribute [local instance] c22MatchedCyclotomic11Field
attribute [local instance] c22MatchedCyclotomic11CharZero

/-- Coordinate slice of a matched field relation in CRT coordinates. -/
@[expose] def c22RankTwentyMatchedOutputSlice (d : FourierTag22 → C22MatchedCyclotomic11)
    (s : Fin 2) (x : ZMod 11) : C22MatchedCyclotomic11 :=
  d (Sum.inl (c22ActualSiteAtCRT s x))

theorem c22_rankTwenty_positive_fourier_of_matched_output_channels
    (q : C22ProjectiveRoot) (d : FourierTag22 → C22MatchedCyclotomic11)
    (hRel : C22MatchedFieldTaggedRelation d) (y : ZMod 11) :
    fourierEval c22MatchedCyclotomic11Generator
        (fun x => c22RankTwentyMatchedOutputSlice d 0 x + c22RankTwentyMatchedOutputSlice d 1 x) y =
      (-22 : C22MatchedCyclotomic11) * c22MatchedFieldInputSlice d 0 (-y) ∧
    fourierEval c22MatchedCyclotomic11Generator
        (fun x => c22RankTwentyMatchedOutputSlice d 0 x - c22RankTwentyMatchedOutputSlice d 1 x) y =
      (-22 : C22MatchedCyclotomic11) * c22MatchedFieldInputSlice d 1 (-y) := by
  let ξ := c22MatchedCyclotomic11Generator
  let a := c22MatchedFieldInputSlice d 0
  let b := c22MatchedFieldInputSlice d 1
  let A := c22RankTwentyMatchedOutputSlice d 0
  let B := c22RankTwentyMatchedOutputSlice d 1
  have hPlus : (fun x => A x + B x) = fun x =>
      (-2 : C22MatchedCyclotomic11) * fourierEval ξ a x := by
    funext x
    obtain ⟨hA, hB⟩ := c22MatchedFieldTaggedRelation_coordinate_channels q d hRel x
    change A x = -fourierEval ξ (fun r => a r + b r) x at hA
    change B x = -fourierEval ξ (fun r => a r - b r) x at hB
    rw [hA, hB]
    simp only [fourierEval, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have hMinus : (fun x => A x - B x) = fun x =>
      (-2 : C22MatchedCyclotomic11) * fourierEval ξ b x := by
    funext x
    obtain ⟨hA, hB⟩ := c22MatchedFieldTaggedRelation_coordinate_channels q d hRel x
    change A x = -fourierEval ξ (fun r => a r + b r) x at hA
    change B x = -fourierEval ξ (fun r => a r - b r) x at hB
    rw [hA, hB]
    simp only [fourierEval, add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  have hScale (w : ZMod 11 → C22MatchedCyclotomic11) :
      fourierEval ξ (fun x => (-2 : C22MatchedCyclotomic11) * w x) y =
        (-2 : C22MatchedCyclotomic11) * fourierEval ξ w y := by
    simp only [fourierEval, mul_assoc, Finset.mul_sum]
  constructor
  · change fourierEval ξ (fun x => A x + B x) y = (-22 : C22MatchedCyclotomic11) * a (-y)
    rw [hPlus, hScale, c22_fourierEval_positive_twice ξ
        (c22MatchedCyclotomic11Generator_isPrimitiveRoot q)]; ring
  · change fourierEval ξ (fun x => A x - B x) y = (-22 : C22MatchedCyclotomic11) * b (-y)
    rw [hMinus, hScale, c22_fourierEval_positive_twice ξ
        (c22MatchedCyclotomic11Generator_isPrimitiveRoot q)]; ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
