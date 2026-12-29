module

public import Cyc22ActualRankTwentyOutputPlaneFullSupportLift
public import Cyc22ActualRankTwentyOutputLiftRigidReadback
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section

/-! Actual C22 L17 in the coordinate-smaller orientation. Use the independently normalized local
output chart, its two literal pivots, and its full-support tagged field lift of every nonzero
reduced word. Only CRT splitting and ordering of the two physical parity slots are used on the
reduced output plane. The output lift's Fourier tags are used in the field, never asserted
locally integral. No overlap, three-site cancellation or general rank-twenty claim. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact
attribute [local instance] c22MatchedCyclotomic11Field
attribute [local instance] c22MatchedCyclotomic11ResidueIdeal_isPrime

theorem c22Actual_rankTwenty_coordinate_smaller_gap_two_of_outputChart
    (q : C22ProjectiveRoot) (E : Finset FourierTag22) (hCyc : C22ActualProperBalancedCyclicFlat q E)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hRank : (c22PhysicalProjectiveDecone q).centralRank E = 20)
    (P : C22ActualLocalInputTwoPlane q E) (C : C22ActualLocalOutputTwoPlane P)
    (hOrder : c22RankTwentyCoordinateMinoritySize E < c22RankTwentyFourierMinoritySize E) :
    c22RankTwentyCoordinateMinoritySize E + 2 ≤ c22RankTwentyFourierMinoritySize E := by
  classical
  let r := c22RankTwentyCoordinateMinoritySize E
  let e := c22RankTwentyFourierMinoritySize E
  let U := c22RankTwentySelectedCoordinateResidues E
  let F := c22RankTwentySelectedFourierResidues E
  let s : Fin 2 := if (U 0).card ≤ (U 1).card then 1 else 0
  let t := c22RankTwentyOppositeParity s
  have hU := (c22RankTwenty_selectedCoordinateResidueCards_add E).trans hLeft
  have hSizes : (U s).card + r = 11 ∧ (U t).card = r := by
    by_cases h : (U 0).card ≤ (U 1).card
    · have hr : r = (U 0).card := min_eq_left h
      have hs : s = 1 := by simp only [s, ite_eq_left h]
      have ht : t = 0 := by simp only [t, hs, c22RankTwentyOppositeParity,
        ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
      rw [hs, ht, hr]
      exact ⟨by simpa only [U, Nat.add_comm] using hU, rfl⟩
    · have hr : r = (U 1).card := min_eq_right (le_of_not_ge h)
      have hs : s = 0 := by simp only [s, ite_eq_right h]
      have ht : t = 1 := by simp only [t, hs, c22RankTwentyOppositeParity, ite_true]
      rw [hs, ht, hr]
      exact ⟨hU, rfl⟩
  have hRaw :=
      c22Actual_rankTwenty_minority_sizes_between_three_and_five q E hCyc hLeft hRight hRank
  have hSmallE : e ≤ 5 := hRaw.1.2
  have hFourierLive (i : Fin 2) : (F i).Nonempty := by
    have he : 3 ≤ e := hRaw.1.1
    apply Finset.card_pos.mp
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) i with h | h
    · rw [h]
      exact lt_of_lt_of_le (by decide : (0 : ℕ) < 3) (he.trans (min_le_left _ _))
    · rw [h]
      exact lt_of_lt_of_le (by decide : (0 : ℕ) < 3) (he.trans (min_le_right _ _))
  let word (v : ZMod 11 × ZMod 11) (j : Fin 22) :=
    v.1 * C.firstReduced j + v.2 * C.secondReduced j
  have hAdd (u v : ZMod 11 × ZMod 11) (j : Fin 22) :
      word (u + v) j = word u j + word v j := by
    change (u.1 + v.1) * C.firstReduced j + (u.2 + v.2) * C.secondReduced j =
      (u.1 * C.firstReduced j + u.2 * C.secondReduced j) +
        (v.1 * C.firstReduced j + v.2 * C.secondReduced j)
    ring
  have hSmul (c : ZMod 11) (v : ZMod 11 × ZMod 11) (j : Fin 22) :
      word (c • v) j = c * word v j := by
    change (c * v.1) * C.firstReduced j + (c * v.2) * C.secondReduced j =
      c * (v.1 * C.firstReduced j + v.2 * C.secondReduced j)
    ring
  let L : (ZMod 11 × ZMod 11) →ₗ[ZMod 11] C22RankTwentyReducedWordPair :=
    { toFun := fun v => (fun x => word v (c22ActualSiteAtCRT s x),
                          fun x => word v (c22ActualSiteAtCRT t x))
      map_add' := fun u v =>
        Prod.ext (funext (fun x => hAdd u v _)) (funext (fun x => hAdd u v _))
      map_smul' := fun c v =>
        Prod.ext (funext (fun x => hSmul c v _)) (funext (fun x => hSmul c v _)) }
  have hCases : ∀ i : Fin 2, i = s ∨ i = t :=
    (by decide : ∀ (s i : Fin 2), i = s ∨ i = c22RankTwentyOppositeParity s) s
  have hKernel (v : ZMod 11 × ZMod 11) (hv : L v = 0) : v = 0 := by
    have hW (j : Fin 22) : word v j = 0 := by
      obtain ⟨⟨i,x⟩, rfl⟩ := c22ActualSiteCRTEquiv.symm.surjective j
      change word v (c22ActualSiteAtCRT i x) = 0
      rcases hCases i with h | h
      · rw [h]
        exact congrFun (congrArg Prod.fst hv) x
      · rw [h]
        exact congrFun (congrArg Prod.snd hv) x
    obtain ⟨h1,h2⟩ := C.reduced_independent v.1 v.2 hW
    exact Prod.ext h1 h2
  have hInj : Function.Injective L := by
    intro u v h
    apply sub_eq_zero.mp
    apply hKernel
    rw [map_sub, h, sub_self]
  let Q := L.range
  have hDim : Module.finrank (ZMod 11) ↥Q = 2 := by
    have hKer : L.ker = ⊥ := LinearMap.ker_eq_bot.mpr hInj
    have hDom : Module.finrank (ZMod 11) (ZMod 11 × ZMod 11) = 2 := by
      rw [Module.finrank_prod, CommSemiring.finrank_self]
    have hr := LinearMap.finrank_range_add_finrank_ker L
    rw [hKer, finrank_bot, add_zero, hDom] at hr
    exact hr
  have hOff (v : ZMod 11 × ZMod 11) (i : Fin 2) (x : ZMod 11) (h : x ∉ U i) :
      word v (c22ActualSiteAtCRT i x) = 0 := by
    have hTag : Sum.inl (c22ActualSiteAtCRT i x) ∉ E :=
      fun hMem => h (Finset.mem_filter.mpr ⟨Finset.mem_univ x,hMem⟩)
    simp only [word, C22ActualLocalOutputTwoPlane.firstReduced,
      C22ActualLocalOutputTwoPlane.secondReduced, Function.comp_apply,
      C.first_supported _ hTag, C.second_supported _ hTag, map_zero, mul_zero, add_zero]
  have hLargeOff (u : ↥Q) (x : ZMod 11) (h : x ∉ U s) : u.val.1 x = 0 := by
    obtain ⟨v,hv⟩ := LinearMap.mem_range.mp u.property
    exact (congrFun (congrArg Prod.fst hv) x).symm.trans (hOff v s x h)
  have hSmallOff (u : ↥Q) (x : ZMod 11) (h : x ∉ U t) : u.val.2 x = 0 := by
    obtain ⟨v,hv⟩ := LinearMap.mem_range.mp u.property
    exact (congrFun (congrArg Prod.snd hv) x).symm.trans (hOff v t x h)
  have hReadback (u : ↥Q) (hu : u ≠ 0) : C22RankTwentyReducedFullLiftReadback e u.val := by
    obtain ⟨v,hv⟩ := LinearMap.mem_range.mp u.property
    let w := word v
    have hw : w ∈ Submodule.span (ZMod 11)
        ({C.firstReduced,C.secondReduced} : Set (Fin 22 → ZMod 11)) :=
      (Submodule.mem_span_pair (R := ZMod 11)).mpr ⟨v.1,v.2,rfl⟩
    have hwNe : w ≠ 0 := by
      intro h
      have hV : L v = 0 := Prod.ext
        (funext (fun x => congrFun h (c22ActualSiteAtCRT s x)))
        (funext (fun x => congrFun h (c22ActualSiteAtCRT t x)))
      exact hu (Subtype.ext (hv.symm.trans hV))
    obtain ⟨a,b,hExact,hRel,hResidue,hLive⟩ :=
      C.exists_fullSupport_lift_of_nonzero_reduced_output hCyc hLeft hRight hRank w hw hwNe
    have hPrim : ∃ j, c22MatchedCyclotomic11LocalResidueMap q (C.liftOutput a b j) ≠ 0 := by
      by_contra h
      apply hLive
      funext j
      change c22MatchedCyclotomic11LocalResidueMap q (C.liftOutput a b j) = 0
      by_contra hj
      exact h ⟨j,hj⟩
    have hPhysical := c22Actual_rankTwenty_outputLift_readback_of_coordinate_smaller
      q E hLeft hRight hFourierLive hOrder (C.liftOutput a b) hPrim
      (C.fieldTaggedLift a b) hRel hExact (fun _ => rfl)
    have hRe0 : (fun x => c22MatchedCyclotomic11LocalResidueMap q
        (C.liftOutput a b (c22ActualSiteAtCRT 0 x))) = (fun x => w (c22ActualSiteAtCRT 0 x)) :=
      funext (fun x => hResidue (c22ActualSiteAtCRT 0 x))
    have hRe1 : (fun x => c22MatchedCyclotomic11LocalResidueMap q
        (C.liftOutput a b (c22ActualSiteAtCRT 1 x))) = (fun x => w (c22ActualSiteAtCRT 1 x)) :=
      funext (fun x => hResidue (c22ActualSiteAtCRT 1 x))
    rw [hRe0,hRe1] at hPhysical
    rw [← hv]
    change C22RankTwentyReducedFullLiftReadback e
      (fun x => w (c22ActualSiteAtCRT s x), fun x => w (c22ActualSiteAtCRT t x))
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) s with hs | hs
    · have ht : t = 1 := by simp only [t,hs,c22RankTwentyOppositeParity,ite_true]
      rw [hs,ht]
      exact hPhysical
    · have ht : t = 0 := by simp only [t,hs,c22RankTwentyOppositeParity,
        ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
      rw [hs,ht]
      exact c22_rankTwenty_reducedFullLiftReadback_swap e _ hPhysical
  exact c22_rankTwenty_widthEleven_gap_two_of_reduced_full_lift_readbacks Q hDim
    (U s) (U t) r e hSizes.1 hSizes.2 hOrder hSmallE hLargeOff hSmallOff hReadback

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
