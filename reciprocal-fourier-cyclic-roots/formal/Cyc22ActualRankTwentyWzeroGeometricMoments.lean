module

public import Cyc22ActualRankTwentyLocalOutputChannelDegree
public import Cyc22ActualRankTwentyFixedFullSupportOutputMember
public import Cyc22RankTwentyWzeroReducedPairsToMoments
public import Cyc22ActualRankTwentyThreeFiveZeroOverlapOfMoments
public import Mathlib.Algebra.BigOperators.Fin

public section

/-! The literal rank-twenty w=0 reduced moment input. Use the original local output chart
columns and their supported tagged field lifts. The local signed channels have degrees at most 7
and 2 by the exact input widths. On disjoint coordinate supports each reduced large word is the
fixed sign times its smaller mate. Independent coordinate residue columns give independent
smaller words: if a smaller combination vanishes, so does its signed mate; sum and difference
recover both coordinate slices since 2≠0. No full-support perturbation is needed for these
linear support/capacity uses. The actual smaller output may be either parity; a global sign on
the large mates is the only change. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact
attribute [local instance] c22MatchedCyclotomic11Field
attribute [local instance] c22MatchedCyclotomic11ResidueIdeal_isPrime

private theorem c22Rank20_reduced_output_sign_on_disjoint
    (q : C22ProjectiveRoot) (E : Finset FourierTag22)
    (w : Fin 22 → C22MatchedCyclotomic11AtResiduePrime q)
    (hSupport : ∀ k : Fin 22, Sum.inl k ∉ E → w k = 0)
    (a b : Fin 2) (hab : a ≠ b)
    (hDis : Disjoint (c22RankTwentySelectedCoordinateResidues E 0)
      (c22RankTwentySelectedCoordinateResidues E 1)) (x : ZMod 11) :
    c22MatchedCyclotomic11LocalResidueMap q (c22Rank20LocalOutputSignedChannel q w a x) =
      c22Rank20DisjointMinusWord (c22RankTwentySelectedCoordinateResidues E 1) x *
      c22MatchedCyclotomic11LocalResidueMap q (c22Rank20LocalOutputSignedChannel q w b x) := by
  have hTags : (a=0 ∧ b=1) ∨ (a=1 ∧ b=0) :=
    (by decide : ∀ s t : Fin 2, s ≠ t → (s=0 ∧ t=1) ∨ (s=1 ∧ t=0)) a b hab
  have h1 : (1 : Fin 2) ≠ 0 := by decide
  by_cases hx : x ∈ c22RankTwentySelectedCoordinateResidues E 1
  · have hxU : x ∉ c22RankTwentySelectedCoordinateResidues E 0 :=
      fun h => Finset.disjoint_left.mp hDis h hx
    have hZero : w (c22ActualSiteAtCRT 0 x) = 0 :=
      hSupport _ (fun h => hxU (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    rcases hTags with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
      simp only [ha,hb,c22Rank20LocalOutputSignedChannel,c22Rank20DisjointMinusWord,
        ite_eq_left hx,ite_true,ite_eq_right h1,hZero,zero_add,
          zero_sub,map_neg,neg_one_mul,neg_neg]
  · have hZero : w (c22ActualSiteAtCRT 1 x) = 0 :=
      hSupport _ (fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩))
    rcases hTags with ⟨ha,hb⟩ | ⟨ha,hb⟩ <;>
      simp only [ha,hb,c22Rank20LocalOutputSignedChannel,c22Rank20DisjointMinusWord,
        ite_eq_right hx,ite_true,ite_eq_right h1,hZero,add_zero,sub_zero,one_mul]

/-- Actual geometric moments at the original smaller coordinate mask.
The field words here are the two literal output chart columns. -/
theorem c22Actual_rankTwenty_wzero_geometric_moments_of_local_output_plane
    {q : C22ProjectiveRoot} {E : Finset FourierTag22} {P : C22ActualLocalInputTwoPlane q E}
    (C : C22ActualLocalOutputTwoPlane P)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hRank : (c22PhysicalProjectiveDecone q).centralRank E = 20)
    (a b : Fin 2) (hab : a ≠ b)
    (hA : (c22RankTwentySelectedFourierResidues E a).card = 8)
    (hB : (c22RankTwentySelectedFourierResidues E b).card = 3)
    (he : c22RankTwentyCoordinateMinoritySize E = 5)
    (hw : (c22RankTwentySelectedCoordinateResidues E 0 ∩
      c22RankTwentySelectedCoordinateResidues E 1).card = 0) :
    C22Rank20DisjointMinusMaskGeometric (c22Rank20DisjointSmallerOutput
      (c22RankTwentySelectedCoordinateResidues E 0)
          (c22RankTwentySelectedCoordinateResidues E 1)) := by
  classical
  let U := c22RankTwentySelectedCoordinateResidues E 0
  let V := c22RankTwentySelectedCoordinateResidues E 1
  let rho := c22MatchedCyclotomic11LocalResidueMap q
  let phi := c22MatchedCyclotomic11LocalToField q
  let w (i : Fin 2) := if i=0 then C.chart.first else C.chart.second
  let d (i : Fin 2) := if i=0 then C.fieldTaggedLift 1 0 else C.fieldTaggedLift 0 1
  have hRel (i : Fin 2) : C22MatchedFieldTaggedRelation (d i) ∧
      ∀ t : FourierTag22, t ∉ E → d i t = 0 := by
    by_cases hi : i=0
    · simpa only [d,ite_eq_left hi] using C.fieldTaggedLift_relation_support hLeft hRight hRank 1 0
    · simpa only [d,ite_eq_right hi] using C.fieldTaggedLift_relation_support hLeft hRight hRank 0 1
  have hRead (i : Fin 2) (k : Fin 22) : phi (w i k) = d i (Sum.inl k) := by
    by_cases hi : i=0 <;>
      simp [d,w,hi,phi,C22ActualLocalOutputTwoPlane.fieldTaggedLift,
        c22MatchedFieldTaggedFromCoordinate,C22ActualLocalOutputTwoPlane.liftOutput]
  have hSupport (i : Fin 2) (k : Fin 22) (hk : Sum.inl k ∉ E) : w i k = 0 := by
    by_cases hi : i=0
    · simpa only [w,ite_eq_left hi] using C.first_supported k hk
    · simpa only [w,ite_eq_right hi] using C.second_supported k hk
  have hDis : Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro x hxU hxV
    have hx := Finset.mem_inter.mpr ⟨hxU,hxV⟩
    have hW : (U ∩ V).card = 0 := hw
    rw [Finset.card_eq_zero.mp hW] at hx
    exact Finset.notMem_empty x hx
  have hTotal : U.card + V.card = 11 :=
    (c22RankTwenty_selectedCoordinateResidueCards_add E).trans hLeft
  have hUnion : U ∪ V = Finset.univ :=
    Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
      rw [Finset.card_univ,ZMod.card,Finset.card_union_of_disjoint hDis,hTotal])
  let r (i : Fin 2) (s : Fin 2) := rho ∘ c22Rank20LocalOutputSignedChannel q (w i) s
  have hLarge (i : Fin 2) : C22InReducedPolynomialSpace 7 (r i a) :=
    c22Rank20_localOutputSignedChannel_reduced_degree q E (d i) (hRel i).1 (hRel i).2
      (w i) (hRead i) a 7 (by rw [hA])
  have hSmall (i : Fin 2) : C22InReducedPolynomialSpace 2 (r i b) :=
    c22Rank20_localOutputSignedChannel_reduced_degree q E (d i) (hRel i).1 (hRel i).2
      (w i) (hRead i) b 2 (by rw [hB])
  let A (i : Fin 2) := (hLarge i).choose
  let B (i : Fin 2) := (hSmall i).choose
  have hADeg (i : Fin 2) : (A i).natDegree ≤ 7 := (hLarge i).choose_spec.1
  have hBDeg (i : Fin 2) : (B i).natDegree ≤ 2 := (hSmall i).choose_spec.1
  have hAEval (i : Fin 2) (x : ZMod 11) : (A i).eval x = r i a x := (hLarge i).choose_spec.2 x
  have hBEval (i : Fin 2) (x : ZMod 11) : (B i).eval x = r i b x := (hSmall i).choose_spec.2 x
  have hSign (i : Fin 2) (x : ZMod 11) : r i a x = c22Rank20DisjointMinusWord V x * r i b x :=
    c22Rank20_reduced_output_sign_on_disjoint q E (w i) (hSupport i) a b hab hDis x
  have hSignPoly (i : Fin 2) (x : ZMod 11) :
      (A i).eval x = c22Rank20DisjointMinusWord V x * (B i).eval x := by
    rw [hAEval,hBEval,hSign]
  have hIndependent (c : Fin 2 → ZMod 11)
      (h : ∀ x : ZMod 11, (∑ i : Fin 2, c i * (B i).eval x) = 0) : c = 0 := by
    have hb (x : ZMod 11) : (∑ i : Fin 2, c i * r i b x) = 0 := by
      simpa only [hBEval] using h x
    have ha (x : ZMod 11) : (∑ i : Fin 2, c i * r i a x) = 0 := calc
      _ = c22Rank20DisjointMinusWord V x * (∑ i : Fin 2, c i * r i b x) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i _
        rw [hSign i x]
        ring
      _ = 0 := by rw [hb x,mul_zero]
    have hSlots (s : Fin 2) (x : ZMod 11) : (∑ i : Fin 2, c i * r i s x) = 0 := by
      have hs : s=a ∨ s=b :=
        (by decide : ∀ a b s : Fin 2, a ≠ b → s=a ∨ s=b) a b s hab
      rcases hs with hs | hs
      · simpa only [hs] using ha x
      · simpa only [hs] using hb x
    let e (s : Fin 2) (x : ZMod 11) := ∑ i : Fin 2, c i * rho (w i (c22ActualSiteAtCRT s x))
    have hPlus (x : ZMod 11) : e 0 x + e 1 x = 0 := by
      simpa only [r,Function.comp_apply,c22Rank20LocalOutputSignedChannel,
        ite_true,map_add,mul_add,Finset.sum_add_distrib,e] using hSlots 0 x
    have hMinus (x : ZMod 11) : e 0 x - e 1 x = 0 := by
      simpa only [r,Function.comp_apply,c22Rank20LocalOutputSignedChannel,
        ite_eq_right (by decide : (1 : Fin 2) ≠ 0),map_sub,mul_sub,Finset.sum_sub_distrib,e]
        using hSlots 1 x
    have hEven (x : ZMod 11) : e 0 x = 0 := by
      have hTwo : (2 : ZMod 11)*e 0 x = 0 := calc
        _ = (e 0 x + e 1 x) + (e 0 x - e 1 x) := by ring
        _ = _ := by rw [hPlus x,hMinus x,add_zero]
      exact (mul_eq_zero.mp hTwo).resolve_left (by decide)
    have hOdd (x : ZMod 11) : e 1 x = 0 := by
      have hx := hPlus x
      rw [hEven x,zero_add] at hx
      exact hx
    have hE (s : Fin 2) (x : ZMod 11) : e s x = 0 := by
      rcases (by decide : ∀ s : Fin 2, s=0 ∨ s=1) s with h0 | h1
      · simpa only [h0] using hEven x
      · simpa only [h1] using hOdd x
    have hAll (k : Fin 22) : c 0 * C.firstReduced k + c 1 * C.secondReduced k = 0 := by
      have hAt : c22ActualSiteAtCRT (c22ActualSiteParity k) (c22ActualSiteResidue k) = k :=
        c22ActualSiteCRTEquiv.left_inv k
      simpa only [e,Fin.sum_univ_two,w,ite_true,ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
        hAt,rho,C22ActualLocalOutputTwoPlane.firstReduced,
            C22ActualLocalOutputTwoPlane.secondReduced,
        Function.comp_apply] using hE (c22ActualSiteParity k) (c22ActualSiteResidue k)
    obtain ⟨hc0,hc1⟩ := C.reduced_independent (c 0) (c 1) hAll
    funext i
    rcases (by decide : ∀ i : Fin 2, i=0 ∨ i=1) i with h0 | h1
    · simpa only [h0,Pi.zero_apply] using hc0
    · simpa only [h1,Pi.zero_apply] using hc1
  have he' : min U.card V.card = 5 := he
  change C22Rank20DisjointMinusMaskGeometric (c22Rank20DisjointSmallerOutput U V)
  by_cases h : U.card ≤ V.card
  · have hCard : U.card = 5 := (min_eq_left h).symm.trans he'
    have hOpp (x : ZMod 11) :
        c22Rank20DisjointMinusWord U x = -c22Rank20DisjointMinusWord V x := by
      by_cases hxU : x ∈ U
      · have hxV : x ∉ V := fun hx => Finset.disjoint_left.mp hDis hxU hx
        simp only [c22Rank20DisjointMinusWord,ite_eq_left hxU,ite_eq_right hxV]
      · have hu : x ∈ U ∪ V := by
          simpa only [hUnion] using (Finset.mem_univ x)
        have hxV : x ∈ V := (Finset.mem_union.mp hu).resolve_left hxU
        simp only [c22Rank20DisjointMinusWord,ite_eq_right hxU,ite_eq_left hxV,neg_neg]
    rw [c22Rank20DisjointSmallerOutput,ite_eq_left h]
    apply c22Rank20_wzero_geometric_of_two_independent_reduced_polynomial_pairs
      U hCard (fun i => -A i) B _ hBDeg _ hIndependent
    · intro i
      simpa only [Polynomial.natDegree_neg] using hADeg i
    · intro i x
      simp only [Polynomial.eval_neg,hSignPoly,hOpp,neg_mul]
  · have hCard : V.card = 5 := (min_eq_right (le_of_lt (lt_of_not_ge h))).symm.trans he'
    rw [c22Rank20DisjointSmallerOutput,ite_eq_right h]
    exact c22Rank20_wzero_geometric_of_two_independent_reduced_polynomial_pairs
      V hCard A B hADeg hBDeg hSignPoly hIndependent

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
