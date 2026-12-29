module

import Cyc22ActualCRTChannelSupport
public import Cyc22ActualRankTwentyDeltaFromTwoRelations
public import Cyc22ActualCyclicFlatRelationBothShoreParities
public import Cyc22ActualTwoCutRelationZeroExtension
public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.Data.Finset.Sum

public section

/-! In an actual rank-twenty balanced 11+11 cyclic flat the selected complex relation space has
dimension two. Restriction to the *specified* two original tags of a Fourier parity is
injective: a nonzero vector in its kernel would have no coefficient in that parity. The actual
no-pure result supplies a nonzero literal coefficient in that same parity, not an arbitrary
Fourier pivot. Equal dimension makes this map onto, so the prescribed ordered standard pairs
lift with minor one. No local lattice, other rank-twenty cases or global rank assertion. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

theorem c22Actual_exists_rankTwenty_twoSiteProjectionDirections
    (q : C22ProjectiveRoot) (E : Finset FourierTag22)
    (hCyc : C22ActualProperBalancedCyclicFlat q E)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hRank20 : (c22PhysicalProjectiveDecone q).centralRank E = 20)
    (s : Fin 2) (j0 j1 : ZMod 11)
    (hTwo : c22RankTwentySelectedFourierResidues E s = {j0, j1}) :
    ∃ d0 d1 : FourierTag22 → ℂ,
      (∑ i : FourierTag22, d0 i • (c22PhysicalProjectiveDecone q).form i) = 0 ∧
      (∑ i : FourierTag22, d1 i • (c22PhysicalProjectiveDecone q).form i) = 0 ∧
      (∀ i, d0 i ≠ 0 → i ∈ E) ∧ (∀ i, d1 i ≠ 0 → i ∈ E) ∧
      (c22RankTwentyFourierSlice d0 s j0, c22RankTwentyFourierSlice d0 s j1) = (1, 0) ∧
      (c22RankTwentyFourierSlice d1 s j0, c22RankTwentyFourierSlice d1 s j1) = (0, 1) ∧
      c22RankTwentyDeltaMinor d0 d1 s j0 j1 = 1 := by
  classical
  let D := c22PhysicalProjectiveDecone q
  let f : ↥E → C22ProjectiveForm := fun k => D.form k.val
  let L := Fintype.linearCombination ℂ f
  let P := L.ker
  let : FiniteDimensional ℂ (↥E → ℂ) := Module.Finite.of_basis (Pi.basisFun ℂ ↥E)
  have hRange : Module.finrank ℂ L.range = D.centralRank E :=
    congrArg (fun Q : Submodule ℂ C22ProjectiveForm => Module.finrank ℂ Q)
      (Fintype.range_linearCombination ℂ f)
  have hDomain : Module.finrank ℂ (↥E → ℂ) = E.card :=
    (Module.finrank_pi ℂ).trans (Fintype.card_coe E)
  have hNull : D.centralRank E + Module.finrank ℂ ↥P = E.card := by
    simpa only [P, hRange, hDomain] using LinearMap.finrank_range_add_finrank_ker L
  have hE : E.toLeft.card + E.toRight.card = E.card := Finset.card_toLeft_add_card_toRight
  have hR : D.centralRank E = 20 := hRank20
  have hDim : Module.finrank ℂ ↥P = 2 := by omega
  have hCod : Module.finrank ℂ (ℂ × ℂ) = 2 := by
    rw [Module.finrank_prod, CommSemiring.finrank_self]
  have hAt0 : j0 ∈ c22RankTwentySelectedFourierResidues E s := by rw [hTwo]; simp
  have hAt1 : j1 ∈ c22RankTwentySelectedFourierResidues E s := by rw [hTwo]; simp
  let k0 : ↥E := ⟨Sum.inr (c22ActualSiteAtCRT s j0), (Finset.mem_filter.mp hAt0).2⟩
  let k1 : ↥E := ⟨Sum.inr (c22ActualSiteAtCRT s j1), (Finset.mem_filter.mp hAt1).2⟩
  let cut0 : ↥P →ₗ[ℂ] ℂ := (LinearMap.proj k0 : (↥E → ℂ) →ₗ[ℂ] ℂ).comp P.subtype
  let cut1 : ↥P →ₗ[ℂ] ℂ := (LinearMap.proj k1 : (↥E → ℂ) →ₗ[ℂ] ℂ).comp P.subtype
  let cut : ↥P →ₗ[ℂ] (ℂ × ℂ) := cut0.prod cut1
  have hRel (u : ↥P) :
      (∑ i : FourierTag22, zeroExtend22 E u.val i • D.form i) = 0 :=
    (c22Actual_zeroExtend22_form_sum q E u.val).trans (LinearMap.mem_ker.mp u.property)
  have hSelected (u : ↥P) (i : FourierTag22) (hi : zeroExtend22 E u.val i ≠ 0) : i ∈ E :=
    c22Actual_zeroExtend22_support_subset E u.val i hi
  have hKer (u : ↥P) (hu : cut u = 0) : u = 0 := by
    by_contra hNonzero
    let d := zeroExtend22 E u.val
    have hd : d ≠ 0 :=
      c22Actual_zeroExtend22_ne_zero E u.val (fun hz => hNonzero (Subtype.ext hz))
    obtain ⟨j, hjE, hjParity, hjLive⟩ :=
      (c22Actual_nonzeroRelation_live_each_shore_parity_of_width_le_eleven
        q E hCyc hLeft.le hRight.le d hd (hRel u) (hSelected u) s).2
    let r := c22ActualSiteResidue j
    have hSite : c22ActualSiteAtCRT s r = j :=
      c22_actualSiteAtCRT_of_ownedParity j s hjParity
    have hr : r ∈ c22RankTwentySelectedFourierResidues E s :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ r, by rw [hSite]; exact hjE⟩
    have hPair : r = j0 ∨ r = j1 := by
      rw [hTwo] at hr
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hr
    have hLive : d (Sum.inr (c22ActualSiteAtCRT s r)) ≠ 0 := by
      rw [hSite]
      exact hjLive
    have h0 : u.val k0 = 0 := congrArg Prod.fst hu
    have h1 : u.val k1 = 0 := congrArg Prod.snd hu
    rcases hPair with h | h
    · rw [h] at hLive
      exact hLive ((c22Actual_zeroExtend22_apply_selected E u.val k0).trans h0)
    · rw [h] at hLive
      exact hLive ((c22Actual_zeroExtend22_apply_selected E u.val k1).trans h1)
  have hInj : Function.Injective cut := by
    intro u v h
    apply sub_eq_zero.mp
    apply hKer
    rw [map_sub, h, sub_self]
  have hOnto : Function.Surjective cut :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := cut)
      (hDim.trans hCod.symm)).mp hInj
  obtain ⟨u, hu⟩ := hOnto (1, 0)
  obtain ⟨v, hv⟩ := hOnto (0, 1)
  let d0 := zeroExtend22 E u.val
  let d1 := zeroExtend22 E v.val
  have hu0 : c22RankTwentyFourierSlice d0 s j0 = 1 :=
    (c22Actual_zeroExtend22_apply_selected E u.val k0).trans (congrArg Prod.fst hu)
  have hu1 : c22RankTwentyFourierSlice d0 s j1 = 0 :=
    (c22Actual_zeroExtend22_apply_selected E u.val k1).trans (congrArg Prod.snd hu)
  have hv0 : c22RankTwentyFourierSlice d1 s j0 = 0 :=
    (c22Actual_zeroExtend22_apply_selected E v.val k0).trans (congrArg Prod.fst hv)
  have hv1 : c22RankTwentyFourierSlice d1 s j1 = 1 :=
    (c22Actual_zeroExtend22_apply_selected E v.val k1).trans (congrArg Prod.snd hv)
  refine ⟨d0, d1, hRel u, hRel v, hSelected u, hSelected v, ?_, ?_, ?_⟩
  · rw [hu0, hu1]
  · rw [hv0, hv1]
  · simp only [c22RankTwentyDeltaMinor, hu0, hu1, hv0, hv1, mul_one, zero_mul, sub_zero]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
