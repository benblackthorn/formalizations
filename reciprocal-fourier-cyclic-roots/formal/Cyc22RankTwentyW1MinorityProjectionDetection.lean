module

public import Cyc22RankTwentyW1ActualOutputSignMoments

public section

/-! Minority projection detects the actual w=1 reduced output plane under the majority
degree-seven bound. If the minority projection vanishes, the two parity sheets agree up to the
chosen sign. On every key except the literal shared key, at least one sheet is an actual
off-mask zero. The majority projection would have at least ten zeros, hence is identically zero
at degree at most seven. Both sheets then vanish because 2 and the parity sign are nonzero in
F11. No degree assertion, enumeration, w0 classification, or rank exclusion. -/

noncomputable section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

namespace C22ActualLocalOutputTwoPlane

variable {q : C22ProjectiveRoot} {E : Finset FourierTag22} {P : C22ActualLocalInputTwoPlane q E}

theorem w1_minority_detects_of_majority_degree (C : C22ActualLocalOutputTwoPlane P)
    (S : C22RankTwentyW1OutputSites E) (sRow : Fin 2)
    (hMajor : ∀ w : Fin 22 → ZMod 11,
      w ∈ Submodule.span (ZMod 11) ({C.firstReduced,C.secondReduced} : Set (Fin 22 → ZMod 11)) →
      C22InReducedPolynomialSpace 7 (c22RankTwentyOutputMajorityProjection sRow w))
    (w : Fin 22 → ZMod 11)
    (hw : w ∈ Submodule.span (ZMod 11) ({C.firstReduced,C.secondReduced} : Set (Fin 22 → ZMod 11)))
    (hMinorZero : c22RankTwentyOutputMinorityProjection sRow w = 0) : w = 0 := by
  let σ := (-1 : ZMod 11)^sRow.val
  let u (r : ZMod 11) := w (c22ActualSiteAtCRT 0 r)
  let v (r : ZMod 11) := w (c22ActualSiteAtCRT 1 r)
  let A := c22RankTwentyOutputMajorityProjection sRow w
  have hTie (r : ZMod 11) : u r = σ*v r := sub_eq_zero.mp (congrFun hMinorZero r)
  have hAoff (r : ZMod 11) (hr : r ≠ S.shared) : A r = 0 := by
    change u r + σ*v r = 0
    by_cases h₀ : r ∈ c22RankTwentyOutputKeyMask E 0
    · have h₁ : r ∉ c22RankTwentyOutputKeyMask E 1 := by
        intro h
        have hBoth : r ∈ c22RankTwentyOutputKeyMask E 0 ∩ c22RankTwentyOutputKeyMask E 1 :=
          Finset.mem_inter.mpr ⟨h₀,h⟩
        rw [S.shared_exact] at hBoth
        exact hr (Finset.mem_singleton.mp hBoth)
      have hv : v r = 0 := c22_w1_reduced_output_off C w hw 1 r h₁
      rw [hTie r,hv,mul_zero,add_zero]
    · have hu : u r = 0 := c22_w1_reduced_output_off C w hw 0 r h₀
      rw [← hTie r,hu,add_zero]
  have hAZ : A = 0 := by
    by_contra hNonzero
    let Z : Finset (ZMod 11) := Finset.univ.erase S.shared
    have hCard : Z.card = 10 := by
      simp only [Z,Finset.card_erase_of_mem (Finset.mem_univ S.shared),
          Finset.card_univ,ZMod.card]
    have hSub : Z ⊆ c22ReducedZeroSites A := by
      intro r hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hAoff r (Finset.mem_erase.mp hr).1⟩
    have hLower := Finset.card_le_card hSub
    have hUpper := c22_reduced_nonzero_zeroSites_card_le 7 A (hMajor w hw) hNonzero
    omega
  have hBoth (r : ZMod 11) : u r = 0 ∧ v r = 0 := by
    have hSum : u r + σ*v r = 0 := congrFun hAZ r
    have hTwo : (2 : ZMod 11)*u r = 0 := calc
      _ = u r+u r := by ring
      _ = u r+σ*v r := congrArg (fun z => u r+z) (hTie r)
      _ = _ := hSum
    have hu : u r = 0 := (mul_eq_zero.mp hTwo).resolve_left (by decide)
    have hProd : σ*v r = 0 := (hTie r).symm.trans hu
    exact ⟨hu,(mul_eq_zero.mp hProd).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))⟩
  funext j
  obtain ⟨⟨t,r⟩,rfl⟩ := c22ActualSiteCRTEquiv.symm.surjective j
  change w (c22ActualSiteAtCRT t r) = 0
  have hh : ∀ s : Fin 2, w (c22ActualSiteAtCRT s r) = 0 := by
    rw [Fin.forall_fin_two]
    exact hBoth r
  exact hh t

end C22ActualLocalOutputTwoPlane

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
