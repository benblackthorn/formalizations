module

public import Cyc22RankTwentyRetainedCenterSignReadback
public import Cyc22RankTwentyLiteralPaleyPlaneRows
public import Cyc22RankTwentyPaleyThreeKeyGridContradiction

public section

/-! The disjoint original output supports give the same exact spectral sign for every vector of
the original B-plane. A word need not have full support: on an exclusive plus/minus key the
opposite row is zero by its support constraint. Consequently no perturbation or extension from a
single full-support word is needed for this use of the sign identity. In the orientation with
smaller output size five, select the literal smaller mask (negate the large time word if it was
the plus output). A supplied geometric residue moment result yields the retained-center Paley
sign and the three-key grid contradiction. No claim here of construction of the original plane
or its geometric residue moments, or of the other oriented cases. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval)

/-- All lifted original words with the exact literal selected
input and output support containments. No full-support premise. -/
@[expose] def C22Rank20RawLiteralSpectralLifts
    (xi : ℂ) (A B U V : Finset (ZMod 11)) (P : Submodule ℂ (↥B → ℂ)) : Prop :=
  ∀ c ∈ P, ∃ a b : ZMod 11 → ℂ,
    (∀ x : ZMod 11, x ∉ A → a x = 0) ∧
    (∀ x : ZMod 11, x ∉ B → b x = 0) ∧
    (∀ x : ↥B, b x.val = c x) ∧
    (∀ y : ZMod 11, y ∉ U → fourierEval xi (fun x => a x+b x) y = 0) ∧
    (∀ y : ZMod 11, y ∉ V → fourierEval xi (fun x => a x-b x) y = 0)

private theorem c22Rank20_fourierEval_neg (xi : ℂ) (w : ZMod 11 → ℂ) (y : ZMod 11) :
    fourierEval xi (-w) y = -fourierEval xi w y := by
  simp only [fourierEval,Pi.neg_apply,neg_mul,Finset.sum_neg_distrib]

/-- Swap which actual output mask is described as the negative
sign class. The original smaller time word and its coefficient
plane are unchanged. -/
theorem C22Rank20RawLiteralSpectralLifts.swap_output_masks
    {xi : ℂ} {A B U V : Finset (ZMod 11)} {P : Submodule ℂ (↥B → ℂ)}
    (hLift : C22Rank20RawLiteralSpectralLifts xi A B U V P) :
    C22Rank20RawLiteralSpectralLifts xi A B V U P := by
  intro c hc
  obtain ⟨a,b,ha,hb,hRead,hPlus,hMinus⟩ := hLift c hc
  have hP : (fun x : ZMod 11 => (-a) x+b x) = -(fun x => a x-b x) := by
    funext x
    simp only [Pi.neg_apply]
    ring
  have hM : (fun x : ZMod 11 => (-a) x-b x) = -(fun x => a x+b x) := by
    funext x
    simp only [Pi.neg_apply]
    ring
  refine ⟨-a,b,?_,hb,hRead,?_,?_⟩
  · intro x hx
    rw [Pi.neg_apply,ha x hx,neg_zero]
  · intro y hy
    rw [hP,c22Rank20_fourierEval_neg,hMinus y hy,neg_zero]
  · intro y hy
    rw [hM,c22Rank20_fourierEval_neg,hPlus y hy,neg_zero]

/-- Geometric moments of the literal negative mask specify one
field sign word for **every** vector in the same original plane. -/
theorem c22Rank20_originalPaleySpectralLifts_of_disjoint_raw
    (xi : ℂ) (A B U V : Finset (ZMod 11)) (P : Submodule ℂ (↥B → ℂ))
    (hd : Disjoint U V) (hV : V.card = 5) (hGeom : C22Rank20DisjointMinusMaskGeometric V)
    (hLift : C22Rank20RawLiteralSpectralLifts xi A B U V P) :
    let theta := c22Rank20DisjointSignMoment (c22Rank20DisjointMinusWord V) 1
    ∃ eps : ℂ, eps^2 = 1 ∧ C22Rank20OriginalPaleySpectralLifts xi eps theta A B P := by
  classical
  intro theta
  obtain ⟨eps,heps,hSign⟩ := c22Rank20_originalMinusMask_retainedCenter_sign_readback V hV hGeom
  refine ⟨eps,heps,?_⟩
  intro c hc
  obtain ⟨a,b,ha,hb,hRead,hPlus,hMinus⟩ := hLift c hc
  refine ⟨a,b,ha,hb,hRead,?_⟩
  intro y
  rw [hSign y]
  by_cases hy : y ∈ V
  · have hyU : y ∉ U := fun h => Finset.disjoint_left.mp hd h hy
    have he := hPlus y hyU
    rw [c22_fourierEval_add] at he
    have hNeg : fourierEval xi a y = -fourierEval xi b y := calc
      _ = (fourierEval xi a y + fourierEval xi b y) - fourierEval xi b y := by ring
      _ = _ := by rw [he,zero_sub]
    simpa only [ite_eq_left hy,neg_one_mul] using hNeg
  · have he := hMinus y hy
    rw [c22_fourierEval_sub] at he
    simpa only [ite_eq_right hy,one_mul] using sub_eq_zero.mp he

private theorem c22Rank20_disjoint_threeFive_false_of_negative_five
    (xi : ℂ) (hxi : IsPrimitiveRoot xi 11) (A B U V : Finset (ZMod 11))
    (hA : A.card = 8) (hB : B.card = 3) (P : Submodule ℂ (↥B → ℂ))
    (hDim : 2 ≤ Module.finrank ℂ P) (hd : Disjoint U V) (hV : V.card = 5)
    (hGeom : C22Rank20DisjointMinusMaskGeometric V)
    (hLift : C22Rank20RawLiteralSpectralLifts xi A B U V P) : False := by
  let theta := c22Rank20DisjointSignMoment (c22Rank20DisjointMinusWord V) 1
  obtain ⟨eps,heps,hPaley⟩ :=
    c22Rank20_originalPaleySpectralLifts_of_disjoint_raw xi A B U V P hd hV hGeom hLift
  obtain ⟨rows,cols,Q,hRank,hSq,_,hAnn⟩ :=
    c22Rank20_widthEight_threeKey_modulated_plane_rows xi eps hxi heps theta A B hA hB P hPaley
  exact c22Rank20_no_Paley_twoPlane_on_literal_triples Aᶜ B rows cols
    (c22Rank20PaleyKappa xi eps) hSq Q (by rw [hRank]; exact hDim) hAnn

/-- Smaller output support with the first set preferred on ties. -/
@[expose] def c22Rank20DisjointSmallerOutput (U V : Finset (ZMod 11)) : Finset (ZMod 11) :=
  if U.card ≤ V.card then U else V

/-- The same oriented (3,5), disjoint-output contradiction for
either physical parity as the smaller output, with the precise
geometric moment prerequisite for that one original mask. -/
theorem c22Rank20_disjoint_threeFive_false_of_raw_plane_and_moments
    (xi : ℂ) (hxi : IsPrimitiveRoot xi 11) (A B U V : Finset (ZMod 11))
    (hA : A.card = 8) (hB : B.card = 3) (P : Submodule ℂ (↥B → ℂ))
    (hDim : 2 ≤ Module.finrank ℂ P) (hd : Disjoint U V) (he : min U.card V.card = 5)
    (hGeom : C22Rank20DisjointMinusMaskGeometric (c22Rank20DisjointSmallerOutput U V))
    (hLift : C22Rank20RawLiteralSpectralLifts xi A B U V P) : False := by
  by_cases h : U.card ≤ V.card
  · have hU : U.card = 5 := (min_eq_left h).symm.trans he
    have hg : C22Rank20DisjointMinusMaskGeometric U := by
      simpa only [c22Rank20DisjointSmallerOutput,ite_eq_left h] using hGeom
    exact c22Rank20_disjoint_threeFive_false_of_negative_five
      xi hxi A B V U hA hB P hDim hd.symm hU hg hLift.swap_output_masks
  · have hV : V.card = 5 := (min_eq_right (le_of_lt (lt_of_not_ge h))).symm.trans he
    have hg : C22Rank20DisjointMinusMaskGeometric V := by
      simpa only [c22Rank20DisjointSmallerOutput,ite_eq_right h] using hGeom
    exact c22Rank20_disjoint_threeFive_false_of_negative_five
      xi hxi A B U V hA hB P hDim hd hV hg hLift

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
