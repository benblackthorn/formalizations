module

public import Cyc22ActualPureFourierCyclicFlatExclusion
public import Cyc22ActualComplementFlatNoColoop
public import Cyc22LiteralResidualTransposeRank
public import Cyclic22SelectedShoreRelations
public import Mathlib.Data.Finset.Image
public import Mathlib.LinearAlgebra.Dual.Basis

public section

/-! Opposite-shore pure exclusion on actual balanced C22 cyclic flats. Swap the tags of the two
original masks without changing sites or q. The conjugate-linear Fourier relation transport
sends a coordinate coefficient to its conjugate divided by 22 at the same Fourier site.
Central-rank preservation uses the literal complement rank identity and the same-q rectangular
positive Fourier transpose, not a claim about semilinear finrank. Thus flatness, balance and
no-coloop persist. No mixed-support estimate, rank floor or numerical statement. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton

theorem c22_swapSelected_toLeft (E : Finset FourierTag22) :
    (swapSelected22 E).toLeft = E.toRight := by
  ext a
  simp only [Finset.mem_toLeft, Finset.mem_toRight, mem_swapSelected22]; rfl

theorem c22_swapSelected_toRight (E : Finset FourierTag22) :
    (swapSelected22 E).toRight = E.toLeft := by
  ext a
  simp only [Finset.mem_toLeft, Finset.mem_toRight, mem_swapSelected22]; rfl

private theorem c22_compl_toLeft_for_swap (E : Finset FourierTag22) :
    (Eᶜ).toLeft = E.toLeftᶜ := by
  ext a
  simp only [Finset.mem_toLeft, Finset.mem_compl]

private theorem c22_compl_toRight_for_swap (E : Finset FourierTag22) :
    (Eᶜ).toRight = E.toRightᶜ := by
  ext a
  simp only [Finset.mem_toRight, Finset.mem_compl]

private theorem c22_actualRank_toLeft_toRight_readback (q : C22ProjectiveRoot)
    (E : Finset FourierTag22) :
    (c22PhysicalProjectiveDecone q).centralRank E =
      E.toLeft.card + (c22OrderedFourierMinor q E.toRight E.toLeftᶜ).rank := by
  let D := c22PhysicalProjectiveDecone q
  have hE : c22SelectedTaggedLabels E.toLeft E.toRight = E :=
    (c22SelectedTaggedLabels_eq_disjSum E.toLeft E.toRight).trans
      (Finset.toLeft_disjSum_toRight (u := E))
  calc
    _ = D.centralRank (c22SelectedTaggedLabels E.toLeft E.toRight) :=
      congrArg D.centralRank hE.symm
    _ = _ := by
      simpa only [Finset.compl_eq_univ_sdiff] using
        c22CentralRank_selectedTaggedLabels q E.toLeft E.toRight

/-- Same-q rank preservation for the literal original tags swapped, not
for a complemented or reflected selected set. -/
theorem c22Actual_centralRank_swapSelected22 (q : C22ProjectiveRoot) (E : Finset FourierTag22) :
    (c22PhysicalProjectiveDecone q).centralRank (swapSelected22 E) =
      (c22PhysicalProjectiveDecone q).centralRank E := by
  let D := c22PhysicalProjectiveDecone q
  let I := E.toLeft
  let J := E.toRight
  have hSize : (Iᶜ).card + I.card = 22 := by
    simpa only [Fintype.card_fin] using Finset.card_compl_add_card I
  have hCard : E.card = I.card + J.card := (Finset.card_toLeft_add_card_toRight (u := E)).symm
  have hCompl : D.centralRank Eᶜ = (Iᶜ).card + (c22OrderedFourierMinor q Jᶜ I).rank := by
    have hr := c22_actualRank_toLeft_toRight_readback q Eᶜ
    rw [c22_compl_toLeft_for_swap, c22_compl_toRight_for_swap, compl_compl] at hr
    exact hr
  have hSwap : D.centralRank (swapSelected22 E) =
      J.card + (c22OrderedFourierMinor q Jᶜ I).rank := by
    calc
      _ = J.card + (c22OrderedFourierMinor q I Jᶜ).rank := by
        have hr := c22_actualRank_toLeft_toRight_readback q (swapSelected22 E)
        rw [c22_swapSelected_toLeft, c22_swapSelected_toRight] at hr
        exact hr
      _ = _ := by rw [c22OrderedFourierMinor_rank_swap q Jᶜ I]
  have hDual : D.centralRank E + 22 = D.centralRank Eᶜ + E.card :=
    c22Actual_centralRank_add_order_eq_compl_add_card q E
  rw [hCompl, hCard] at hDual
  change D.centralRank (swapSelected22 E) = D.centralRank E
  rw [hSwap]
  omega

private theorem c22_swapSelected_insert (E : Finset FourierTag22) (i : FourierTag22) :
    swapSelected22 (insert i E) = insert (tagSwap22 i) (swapSelected22 E) :=
  Finset.map_insert tagSwap22.toEmbedding i E

private theorem c22_swapSelected_erase (E : Finset FourierTag22) (i : FourierTag22) :
    swapSelected22 (E.erase i) = (swapSelected22 E).erase (tagSwap22 i) :=
  Finset.map_erase tagSwap22.toEmbedding E i

theorem c22_actualCyclicFlat_swapSelected (q : C22ProjectiveRoot)
    (E : Finset FourierTag22) (h : C22ActualProperBalancedCyclicFlat q E) :
    C22ActualProperBalancedCyclicFlat q (swapSelected22 E) := by
  let D := c22PhysicalProjectiveDecone q
  refine ⟨Finset.map_nonempty.mpr h.nonempty, ?_, ?_, ?_, ?_⟩
  · simpa only [D, c22Actual_centralRank_swapSelected22] using h.proper
  · apply (c22Actual_balance_iff_equal_shore_cards q (swapSelected22 E)).mpr
    rw [c22_swapSelected_toLeft, c22_swapSelected_toRight]
    exact ((c22Actual_balance_iff_equal_shore_cards q E).mp h.balanced).symm
  · intro j hj
    let i := tagSwap22.symm j
    have hi : i ∉ E := fun hs => hj ((mem_swapSelected22 E j).mpr hs)
    have hJ : tagSwap22 i = j := tagSwap22.apply_symm_apply j
    change D.centralRank (swapSelected22 E) < D.centralRank (insert j (swapSelected22 E))
    rw [← hJ, ← c22_swapSelected_insert E i]
    simpa only [D, c22Actual_centralRank_swapSelected22] using h.flat i hi
  · intro j hj
    let i := tagSwap22.symm j
    have hi : i ∈ E := (mem_swapSelected22 E j).mp hj
    have hJ : tagSwap22 i = j := tagSwap22.apply_symm_apply j
    change D.centralRank ((swapSelected22 E).erase j) = D.centralRank (swapSelected22 E)
    rw [← hJ, ← c22_swapSelected_erase E i]
    simpa only [D, c22Actual_centralRank_swapSelected22] using h.noColoop i hi

private theorem c22_actualRelation_iff_taggedColumnRelation (q : C22ProjectiveRoot)
    (c : FourierTag22 → ℂ) :
    (∑ i : FourierTag22, c i • (c22PhysicalProjectiveDecone q).form i) = 0 ↔
      (∑ i : FourierTag22, c i • taggedColumn22 q.val i) = 0 := by
  let D := c22PhysicalProjectiveDecone q
  let b := Pi.basisFun ℂ (Fin 22)
  let e : C22ProjectiveForm ≃ₗ[ℂ] C22ProjectivePoint := b.dualBasis.equivFun
  have hb (a : Fin 22) : (Pi.basisFun ℂ (Fin 22)) a = coordinateVector a := by
    rw [Pi.basisFun_apply]
    funext v
    by_cases h : v = a
    · subst v
      rw [Pi.single_eq_same, coordinateVector_same]
    · rw [Pi.single_eq_of_ne h, coordinateVector_of_ne h]
  have hImg (i : FourierTag22) : e (D.form i) = taggedColumn22 q.val i := by
    funext a
    change (Pi.basisFun ℂ (Fin 22)).dualBasis.equivFun (D.form i) a = taggedColumn22 q.val i a
    rw [Module.Basis.dualBasis_equivFun, hb]
    exact c22PhysicalProjective_coefficient q i a
  have hSum : e (∑ i : FourierTag22, c i • D.form i) =
      (∑ i : FourierTag22, c i • taggedColumn22 q.val i) := by
    simp only [map_sum, map_smul, hImg]
  change (∑ i : FourierTag22, c i • D.form i) = 0 ↔
    (∑ i : FourierTag22, c i • taggedColumn22 q.val i) = 0
  constructor
  · intro h
    rw [← hSum, h, map_zero]
  · intro h
    apply e.injective
    rw [hSum, h, map_zero]

/-- The opposite pure direction at the actual balanced midpoint (and
below it on the coordinate shore): a supported relation confined to one
coordinate parity must vanish. No converse mixed statement is used. -/
theorem
  c22Actual_pureCoordinateRelation_eq_zero_of_properBalancedCyclicFlat_of_coordinateWidth_le_eleven
    (q : C22ProjectiveRoot) (E : Finset FourierTag22)
    (hCyc : C22ActualProperBalancedCyclicFlat q E) (hWidth : E.toLeft.card ≤ 11)
    (c : FourierTag22 → ℂ) (s : Fin 2)
    (hRel : (∑ i : FourierTag22, c i • (c22PhysicalProjectiveDecone q).form i) = 0)
    (hSelected : ∀ i : FourierTag22, c i ≠ 0 → i ∈ E)
    (hParity : ∀ a : Fin 22, c (Sum.inl a) ≠ 0 → a.val % 2 = s.val) : c = 0 := by
  let F := swapSelected22 E
  let d := swappedCoefficient22 c
  have hEx := tagged_shore_exchange22 q.property c
  have hdRel : (∑ i : FourierTag22, d i • (c22PhysicalProjectiveDecone q).form i) = 0 :=
    (c22_actualRelation_iff_taggedColumnRelation q d).mpr
      (hEx.1.mp ((c22_actualRelation_iff_taggedColumnRelation q c).mp hRel))
  have hdSelected (i : FourierTag22) (hi : d i ≠ 0) : i ∈ F := by
    apply (mem_swapSelected22 E i).mpr
    apply hSelected
    apply (hEx.2 (tagSwap22.symm i)).mp
    simpa only [Equiv.apply_symm_apply, d] using hi
  have hdParity (j : Fin 22) (hj : d (Sum.inr j) ≠ 0) : j.val % 2 = s.val :=
    hParity j ((hEx.2 (Sum.inl j)).mp hj)
  have hWidthF : F.toRight.card ≤ 11 := by
    simpa only [F, c22_swapSelected_toRight] using hWidth
  have hdZero :=
    c22Actual_pureFourierRelation_eq_zero_of_properBalancedCyclicFlat_of_fourierWidth_le_eleven
      q F (c22_actualCyclicFlat_swapSelected q E hCyc) hWidthF d s hdRel hdSelected hdParity
  funext i
  change c i = 0
  by_contra hi
  exact ((hEx.2 i).mpr hi) (congrFun hdZero (tagSwap22 i))

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
