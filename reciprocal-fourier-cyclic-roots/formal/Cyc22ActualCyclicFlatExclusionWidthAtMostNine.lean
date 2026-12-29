module

public import Cyc22ActualMixedCapTenParityObstruction
public import Cyc22ActualTwoCutRelationZeroExtension
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.StdBasis

public section

/-! Actual proper balanced C22 cyclic-flat exclusion up through literal width nine. No-coloop
gives a strict rank deficit on a nonempty selected family, so its actual relation kernel is
nonzero. Zero extension retains the two original label sets. The pure-parity exclusions make
every nonzero supported relation mixed, and final M10 forces one support to have at least five
of each parity, which is impossible on a shore of width at most nine. This is not exclusion of
arbitrary dependent flats, and it does not exclude width ten, where the M10 support conclusion
alone can fit. No full-support relation, midpoint floor, census, or build is used. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton

/-- A nonempty actual cyclic flat carries a nonzero relation on
its literal selected labels. Its zero extension need not have
full support. -/
theorem c22Actual_exists_nonzero_supportedRelation_of_properBalancedCyclicFlat
    (q : C22ProjectiveRoot) (E : Finset FourierTag22)
    (hCyc : C22ActualProperBalancedCyclicFlat q E) :
    ∃ d : FourierTag22 → ℂ, d ≠ 0 ∧
      (∑ i : FourierTag22, d i • (c22PhysicalProjectiveDecone q).form i) = 0 ∧
      ∀ i : FourierTag22, d i ≠ 0 → i ∈ E := by
  let D := c22PhysicalProjectiveDecone q
  obtain ⟨i,hi⟩ := hCyc.nonempty
  have hDelBound : D.centralRank (E.erase i) ≤ (E.erase i).card :=
    (finrank_range_le_card (R := ℂ) (fun j : ↥(E.erase i) => D.form j.val)).trans_eq
      (Fintype.card_coe (E.erase i))
  have hRankLt : D.centralRank E < E.card :=
    ((hCyc.noColoop i hi).symm.le.trans hDelBound).trans_lt (Finset.card_erase_lt_of_mem hi)
  let v : ↥E → C22ProjectiveForm := fun j => D.form j.val
  let L := Fintype.linearCombination ℂ v
  let : FiniteDimensional ℂ (↥E → ℂ) := Module.Finite.of_basis (Pi.basisFun ℂ ↥E)
  have hRange : Module.finrank ℂ L.range = D.centralRank E :=
    congrArg (fun S : Submodule ℂ C22ProjectiveForm => Module.finrank ℂ S)
      (Fintype.range_linearCombination ℂ v)
  have hDomain : Module.finrank ℂ (↥E → ℂ) = E.card :=
    (Module.finrank_pi ℂ).trans (Fintype.card_coe E)
  have hNull := LinearMap.finrank_range_add_finrank_ker L
  rw [hRange,hDomain] at hNull
  have hNontrivial : L.ker ≠ ⊥ := by
    intro h
    have hZero : Module.finrank ℂ L.ker = 0 := Submodule.finrank_eq_zero.mpr h
    omega
  obtain ⟨c,hc,hcNe⟩ := L.ker.ne_bot_iff.mp hNontrivial
  have hRel : (∑ j : ↥E, c j • D.form j.val) = 0 := LinearMap.mem_ker.mp hc
  exact ⟨zeroExtend22 E c,c22Actual_zeroExtend22_ne_zero E c hcNe,
    (c22Actual_zeroExtend22_form_sum q E c).trans hRel,
    fun j hj => c22Actual_zeroExtend22_support_subset E c j hj⟩

private theorem c22Actual_card_ge_ten_of_five_each_parity (S : Finset (Fin 22))
    (hBoth : ∀ s : Fin 2, 5 ≤ (c22ActualLiteralParitySlice S s).card) : 10 ≤ S.card := by
  let A := c22ActualLiteralParitySlice S 0
  let B := c22ActualLiteralParitySlice S 1
  have hDis : Disjoint A B := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxA hxB
    have ha := (Finset.mem_filter.mp hxA).2
    have hb := (Finset.mem_filter.mp hxB).2
    change x.val % 2 = 0 at ha
    change x.val % 2 = 1 at hb
    omega
  have hSub : A ∪ B ⊆ S := by
    intro x hx
    rcases Finset.mem_union.mp hx with h | h
    · exact (Finset.mem_filter.mp h).1
    · exact (Finset.mem_filter.mp h).1
  have hCard := Finset.card_le_card hSub
  rw [Finset.card_union_of_disjoint hDis] at hCard
  exact (Nat.add_le_add (hBoth 0) (hBoth 1)).trans hCard

theorem c22Actual_no_properBalancedCyclicFlat_of_both_widths_le_nine
    (q : C22ProjectiveRoot) (E : Finset FourierTag22)
    (hLeft : E.toLeft.card ≤ 9) (hRight : E.toRight.card ≤ 9) :
    ¬ C22ActualProperBalancedCyclicFlat q E := by
  classical
  intro hCyc
  obtain ⟨d,hd,hRel,hSelected⟩ :=
    c22Actual_exists_nonzero_supportedRelation_of_properBalancedCyclicFlat q E hCyc
  have hCSub : c22ActualCoordinateCoeffSupport d ⊆ E.toLeft := by
    intro a ha
    apply Finset.mem_toLeft.mpr
    apply hSelected
    simpa only [c22ActualCoordinateCoeffSupport,Finset.mem_filter,Finset.mem_univ,true_and] using ha
  have hFSub : c22ActualFourierCoeffSupport d ⊆ E.toRight := by
    intro j hj
    apply Finset.mem_toRight.mpr
    apply hSelected
    simpa only [c22ActualFourierCoeffSupport,Finset.mem_filter,Finset.mem_univ,true_and] using hj
  have hC9 := (Finset.card_le_card hCSub).trans hLeft
  have hF9 := (Finset.card_le_card hFSub).trans hRight
  have hLive := c22Actual_nonzeroRelation_live_each_shore_parity_of_width_le_eleven q E hCyc
    (hLeft.trans (by decide)) (hRight.trans (by decide)) d hd hRel hSelected
  have hBoth (s : Fin 2) :
      (∃ a : Fin 22, a.val % 2 = s.val ∧ d (Sum.inl a) ≠ 0) ∧
      (∃ j : Fin 22, j.val % 2 = s.val ∧ d (Sum.inr j) ≠ 0) := by
    obtain ⟨⟨a,_,ha,hda⟩,⟨j,_,hj,hdj⟩⟩ := hLive s
    exact ⟨⟨a,ha,hda⟩,⟨j,hj,hdj⟩⟩
  rcases c22ActualMixedCapTenParityObstruction_holds q d hd hRel
    (hC9.trans (by decide)) (hF9.trans (by decide)) hBoth with hC | hF
  · have hC10 := c22Actual_card_ge_ten_of_five_each_parity _ hC
    omega
  · have hF10 := c22Actual_card_ge_ten_of_five_each_parity _ hF
    omega

/-- Balance makes the two selected shore widths equal. -/
theorem c22Actual_no_properBalancedCyclicFlat_of_left_width_le_nine
    (q : C22ProjectiveRoot) (E : Finset FourierTag22) (hLeft : E.toLeft.card ≤ 9) :
    ¬ C22ActualProperBalancedCyclicFlat q E := by
  intro hCyc
  have hWidths := (c22Actual_balance_iff_equal_shore_cards q E).mp hCyc.balanced
  exact c22Actual_no_properBalancedCyclicFlat_of_both_widths_le_nine
    q E hLeft (hWidths.symm.le.trans hLeft) hCyc

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
