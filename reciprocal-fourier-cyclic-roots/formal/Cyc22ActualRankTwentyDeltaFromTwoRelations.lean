module

public import Cyc22ActualPositiveTransformRelationSupport
public import Cyc22RankTwentySingletonPrimeFourier
public import Cyc22CanonicalGenericChannels
public import Mathlib.Algebra.BigOperators.GroupWithZero.Action

public section

/-! In the original tagged C22 relation space, two supplied selected relations with a nonzero
projection minor produce a literal singleton in the designated smaller Fourier parity. The
combination is q1*d0−q0*d1 with qk taken at the actual second key of that parity. Both
coordinate parity masks then cover the whole base key space. The independent projection images,
the width-eleven sign-ratio argument, and all other rank-twenty cases stay separate. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval supportSites)

/-- Parity slice of the Fourier part of a rank-twenty relation. -/
@[expose] def c22RankTwentyFourierSlice (d : FourierTag22 → ℂ) (s : Fin 2) : ZMod 11 → ℂ :=
  c22ActualCRTParityWord (c22ActualRelationFourierWord d) s

/-- Selected Fourier residues on the given parity of a rank-twenty set. -/
@[expose] def c22RankTwentySelectedFourierResidues (E : Finset FourierTag22) (s : Fin 2) :
    Finset (ZMod 11) :=
  Finset.univ.filter (fun r => Sum.inr (c22ActualSiteAtCRT s r) ∈ E)

/-- Selected coordinate residues on the given parity of a rank-twenty set. -/
@[expose] def c22RankTwentySelectedCoordinateResidues (E : Finset FourierTag22) (s : Fin 2) :
    Finset (ZMod 11) :=
  Finset.univ.filter (fun r => Sum.inl (c22ActualSiteAtCRT s r) ∈ E)

/-- Two-by-two minor of two Fourier slices on the selected parity. -/
@[expose] def c22RankTwentyDeltaMinor (d0 d1 : FourierTag22 → ℂ) (s : Fin 2)
    (j0 j1 : ZMod 11) : ℂ :=
  c22RankTwentyFourierSlice d0 s j0 * c22RankTwentyFourierSlice d1 s j1 -
    c22RankTwentyFourierSlice d1 s j0 * c22RankTwentyFourierSlice d0 s j1

/-- Combination of two relations using coefficients at a fixed Fourier site. -/
def c22RankTwentyDeltaCombination (d0 d1 : FourierTag22 → ℂ) (s : Fin 2)
    (j1 : ZMod 11) (i : FourierTag22) : ℂ :=
  c22RankTwentyFourierSlice d1 s j1 * d0 i -
    c22RankTwentyFourierSlice d0 s j1 * d1 i

private theorem c22RankTwenty_actual_channels_subset_selected
    (q : C22ProjectiveRoot) (E : Finset FourierTag22) (d : FourierTag22 → ℂ)
    (hRel : (∑ i : FourierTag22, d i • (c22PhysicalProjectiveDecone q).form i) = 0)
    (hSelected : ∀ i, d i ≠ 0 → i ∈ E) :
    let ξ := c22ActualCRTPrimeRoot q
    let a := c22RankTwentyFourierSlice d 0
    let b := c22RankTwentyFourierSlice d 1
    c22R2PlusSupport ξ a b ⊆ c22RankTwentySelectedCoordinateResidues E 0 ∧
      c22R2MinusSupport ξ a b ⊆ c22RankTwentySelectedCoordinateResidues E 1 := by
  intro ξ a b
  constructor
  · intro r hr
    have hLive := (c22R2_mem_supportSites (fourierEval ξ (fun x => a x + b x)) r).1 hr
    have hAt := c22Actual_coordinateCoeff_eq_neg_positiveTransform q d hRel (c22ActualSiteAtCRT 0 r)
    rw [(c22ActualPositiveTransform_generic_channels q (c22ActualRelationFourierWord d) r).1] at hAt
    change d (Sum.inl (c22ActualSiteAtCRT 0 r)) =
      -fourierEval ξ (fun x => a x + b x) r at hAt
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, hSelected _
      (fun hz => (neg_ne_zero.mpr hLive) (hAt.symm.trans hz))⟩
  · intro r hr
    have hLive := (c22R2_mem_supportSites (fourierEval ξ (fun x => a x - b x)) r).1 hr
    have hAt := c22Actual_coordinateCoeff_eq_neg_positiveTransform q d hRel (c22ActualSiteAtCRT 1 r)
    rw [(c22ActualPositiveTransform_generic_channels q (c22ActualRelationFourierWord d) r).2] at hAt
    change d (Sum.inl (c22ActualSiteAtCRT 1 r)) =
      -fourierEval ξ (fun x => a x - b x) r at hAt
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, hSelected _
      (fun hz => (neg_ne_zero.mpr hLive) (hAt.symm.trans hz))⟩

private theorem c22RankTwenty_allowed_output_union_of_singleton_slice
    (q : C22ProjectiveRoot) (E : Finset FourierTag22) (d : FourierTag22 → ℂ)
    (hRel : (∑ i : FourierTag22, d i • (c22PhysicalProjectiveDecone q).form i) = 0)
    (hSelected : ∀ i, d i ≠ 0 → i ∈ E) (s : Fin 2) (j : ZMod 11)
    (hDelta : supportSites (c22RankTwentyFourierSlice d s) = {j}) :
    c22RankTwentySelectedCoordinateResidues E 0 ∪ c22RankTwentySelectedCoordinateResidues E 1 =
      Finset.univ := by
  classical
  let ξ := c22ActualCRTPrimeRoot q
  let a := c22RankTwentyFourierSlice d 0
  let b := c22RankTwentyFourierSlice d 1
  have hξ := c22ActualCRTPrimeRoot_isPrimitiveRoot q
  obtain ⟨hPlus, hMinus⟩ := c22RankTwenty_actual_channels_subset_selected q E d hRel hSelected
  rcases (by decide : ∀ t : Fin 2, t = 0 ∨ t = 1) s with hs | hs
  · have hA : supportSites a = {j} := by simpa only [hs, a] using hDelta
    apply Finset.ext
    intro r
    refine ⟨fun _ => Finset.mem_univ r, fun _ => ?_⟩
    by_contra hMissing
    have hMissingActual : r ∉ c22R2PlusSupport ξ a b ∪ c22R2MinusSupport ξ a b := by
      intro hr
      rcases Finset.mem_union.mp hr with hp | hm
      · exact hMissing (Finset.mem_union.mpr (Or.inl (hPlus hp)))
      · exact hMissing (Finset.mem_union.mpr (Or.inr (hMinus hm)))
    exact c22_rank20_singleton_primeFourier_nonzero hξ a j hA r
      (c22R2_fourier_zero_off_output_union hξ a b r hMissingActual).1
  · have hB : supportSites b = {j} := by simpa only [hs, b] using hDelta
    exact c22_rank20_singleton_no_omitted_allowed_output hξ a b j hB _ _ hPlus hMinus

/-- The minor is a supplied projection certificate. No choice of a
rank-two relation basis or existence of such a minor is proved here. -/
theorem c22Actual_rankTwenty_delta_from_two_selected_relations
    (q : C22ProjectiveRoot) (E : Finset FourierTag22) (d0 d1 : FourierTag22 → ℂ)
    (hRel0 : (∑ i : FourierTag22, d0 i • (c22PhysicalProjectiveDecone q).form i) = 0)
    (hRel1 : (∑ i : FourierTag22, d1 i • (c22PhysicalProjectiveDecone q).form i) = 0)
    (hSel0 : ∀ i, d0 i ≠ 0 → i ∈ E) (hSel1 : ∀ i, d1 i ≠ 0 → i ∈ E)
    (s : Fin 2) (j0 j1 : ZMod 11)
    (hTwo : c22RankTwentySelectedFourierResidues E s = {j0, j1})
    (hMinor : c22RankTwentyDeltaMinor d0 d1 s j0 j1 ≠ 0) :
    let d := c22RankTwentyDeltaCombination d0 d1 s j1
    d ≠ 0 ∧
    (∑ i : FourierTag22, d i • (c22PhysicalProjectiveDecone q).form i) = 0 ∧
    (∀ i, d i ≠ 0 → i ∈ E) ∧
    c22RankTwentyFourierSlice d s j0 = c22RankTwentyDeltaMinor d0 d1 s j0 j1 ∧
    c22RankTwentyFourierSlice d s j1 = 0 ∧ supportSites (c22RankTwentyFourierSlice d s) = {j0} ∧
    c22RankTwentySelectedCoordinateResidues E 0 ∪ c22RankTwentySelectedCoordinateResidues E 1 =
      Finset.univ := by
  classical
  let d := c22RankTwentyDeltaCombination d0 d1 s j1
  have hRel : (∑ i : FourierTag22, d i • (c22PhysicalProjectiveDecone q).form i) = 0 := by
    let q0 := c22RankTwentyFourierSlice d0 s j1
    let q1 := c22RankTwentyFourierSlice d1 s j1
    let l0 (i : FourierTag22) := d0 i • (c22PhysicalProjectiveDecone q).form i
    let l1 (i : FourierTag22) := d1 i • (c22PhysicalProjectiveDecone q).form i
    calc
      _ = (∑ i : FourierTag22, q1 • l0 i) - ∑ i : FourierTag22, q0 • l1 i := by
        simp only [d, c22RankTwentyDeltaCombination, q0, q1, l0, l1,
          sub_smul, mul_smul, Finset.sum_sub_distrib]
      _ = q1 • (∑ i : FourierTag22, l0 i) - q0 • ∑ i : FourierTag22, l1 i := by
        simp only [Finset.smul_sum]
      _ = 0 := by simp only [l0, l1, hRel0, hRel1, smul_zero, sub_self]
  have hSelected (i : FourierTag22) (hi : d i ≠ 0) : i ∈ E := by
    by_contra hOut
    have h0 : d0 i = 0 := by
      by_contra h
      exact hOut (hSel0 i h)
    have h1 : d1 i = 0 := by
      by_contra h
      exact hOut (hSel1 i h)
    exact hi (by simp only [d, c22RankTwentyDeltaCombination, h0, h1, mul_zero, sub_self])
  have hAt0 : c22RankTwentyFourierSlice d s j0 = c22RankTwentyDeltaMinor d0 d1 s j0 j1 := by
    simp only [d, c22RankTwentyFourierSlice, c22RankTwentyDeltaCombination, c22RankTwentyDeltaMinor,
      c22ActualCRTParityWord, c22ActualRelationFourierWord]; ring
  have hAt1 : c22RankTwentyFourierSlice d s j1 = 0 := by
    simp only [d, c22RankTwentyFourierSlice, c22RankTwentyDeltaCombination,
      c22ActualCRTParityWord, c22ActualRelationFourierWord]; ring
  have hd : d ≠ 0 := by
    intro hz
    have hAt := congrFun hz (Sum.inr (c22ActualSiteAtCRT s j0))
    change c22RankTwentyFourierSlice d s j0 = 0 at hAt
    exact hMinor (hAt0.symm.trans hAt)
  have hDelta : supportSites (c22RankTwentyFourierSlice d s) = {j0} := by
    apply Finset.ext
    intro r
    rw [c22R2_mem_supportSites, Finset.mem_singleton]
    constructor
    · intro hr
      have hMem : r ∈ c22RankTwentySelectedFourierResidues E s :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ r, hSelected _ hr⟩
      rw [hTwo] at hMem
      have hR : r = j0 ∨ r = j1 := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hMem
      rcases hR with h | h
      · exact h
      · exact (hr (by simpa only [h] using hAt1)).elim
    · intro hr
      simpa only [hr, hAt0] using hMinor
  exact ⟨hd, hRel, hSelected, hAt0, hAt1, hDelta,
    c22RankTwenty_allowed_output_union_of_singleton_slice q E d hRel hSelected s j0 hDelta⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
