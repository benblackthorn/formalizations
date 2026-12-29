module

public import Cyc22RankTwentyW1InterpolationMoments
public import Cyc22RankTwentyW1OneHoleAffineProjection

public section

/-! Actual rank-twenty w=1 sign tests at normalized output keys. Only the unique absent site is
factored out. On the literal exclusive sites the two output projections agree up to the physical
sign. Normalize by sending that absent key to 0 and the separate shared key to 1, then transport
the two witnessed affine minority quotients to the interpolation tests for 1 and X. Detection
and degree capacities are explicit. No sign-mask table, quartic classification, gap or
rank-twenty exclusion. -/

noncomputable section
open Polynomial
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/-- The raw sign is negative on the parity-one exclusive sites. Inverting
the overall sign puts the other choice of minority parity in the same
moment equations. The shared key has no sign condition. -/
@[expose] def c22RankTwentyW1ExclusiveSign (E : Finset FourierTag22) (r : ZMod 11) : ZMod 11 :=
  if r ∈ c22RankTwentyOutputKeyMask E 1 \ c22RankTwentyOutputKeyMask E 0 then -1 else 1

/-- Parity-weighted combination of the two reduced output coordinates at a residue. -/
@[expose] def c22RankTwentyOutputMajorityProjection (sRow : Fin 2) (w : Fin 22 → ZMod 11)
    (r : ZMod 11) : ZMod 11 :=
  w (c22ActualSiteAtCRT 0 r) + (-1 : ZMod 11)^sRow.val * w (c22ActualSiteAtCRT 1 r)

namespace C22RankTwentyW1OutputSites

variable {E : Finset FourierTag22}

theorem absent_off (S : C22RankTwentyW1OutputSites E) (t : Fin 2)
    (ht : t = 0 ∨ t = 1) : S.absent ∉ c22RankTwentyOutputKeyMask E t := by
  have hNone : S.absent ∉ c22RankTwentyOutputKeyMask E 0 ∪ c22RankTwentyOutputKeyMask E 1 :=
    Finset.mem_compl.mp (by rw [S.absent_exact]; exact Finset.mem_singleton_self _)
  rcases ht with rfl | rfl
  · exact fun h => hNone (Finset.mem_union.mpr (Or.inl h))
  · exact fun h => hNone (Finset.mem_union.mpr (Or.inr h))

theorem shared_ne_absent (S : C22RankTwentyW1OutputSites E) : S.shared ≠ S.absent := by
  intro h
  have hs : S.shared ∈ c22RankTwentyOutputKeyMask E 0 ∩ c22RankTwentyOutputKeyMask E 1 := by
    rw [S.shared_exact]
    exact Finset.mem_singleton_self _
  exact S.absent_off 0 (Or.inl rfl) (h ▸ (Finset.mem_inter.mp hs).1)

/-- Inverse affine frequency chart: from normalized position to the
original literal key, never the other way around. -/
@[expose] def literalOfNormalized (S : C22RankTwentyW1OutputSites E) (r : ZMod 11) : ZMod 11 :=
  S.absent + (S.shared-S.absent)*r

theorem literalOfNormalized_injective (S : C22RankTwentyW1OutputSites E) :
    Function.Injective S.literalOfNormalized := by
  intro a b h
  change S.absent + (S.shared-S.absent)*a = S.absent + (S.shared-S.absent)*b at h
  exact mul_left_cancel₀ (sub_ne_zero.mpr S.shared_ne_absent) (add_left_cancel h)

end C22RankTwentyW1OutputSites

namespace C22ActualLocalOutputTwoPlane

variable {q : C22ProjectiveRoot} {E : Finset FourierTag22} {P : C22ActualLocalInputTwoPlane q E}

theorem c22_w1_reduced_output_off (C : C22ActualLocalOutputTwoPlane P)
    (w : Fin 22 → ZMod 11)
    (hw : w ∈ Submodule.span (ZMod 11) ({C.firstReduced,C.secondReduced} : Set (Fin 22 → ZMod 11)))
    (t : Fin 2) (r : ZMod 11) (hr : r ∉ c22RankTwentyOutputKeyMask E t) :
    w (c22ActualSiteAtCRT t r) = 0 := by
  have hOff : Sum.inl (c22ActualSiteAtCRT t r) ∉ E := fun h =>
    hr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  obtain ⟨a,b,h⟩ := (Submodule.mem_span_pair (R := ZMod 11)).mp hw
  have hAt := (congrFun h (c22ActualSiteAtCRT t r)).symm
  change w (c22ActualSiteAtCRT t r) = a * C.firstReduced (c22ActualSiteAtCRT t r) +
    b * C.secondReduced (c22ActualSiteAtCRT t r) at hAt
  simpa only [firstReduced,secondReduced,Function.comp_apply,C.first_supported _ hOff,
    C.second_supported _ hOff,map_zero,mul_zero,add_zero] using hAt

private theorem c22_w1_signed_exclusive (C : C22ActualLocalOutputTwoPlane P)
    (S : C22RankTwentyW1OutputSites E) (sRow : Fin 2) (w : Fin 22 → ZMod 11)
    (hw : w ∈ Submodule.span (ZMod 11) ({C.firstReduced,C.secondReduced} : Set (Fin 22 → ZMod 11)))
    (r : ZMod 11) (hr : r ≠ S.shared) :
    c22RankTwentyOutputMajorityProjection sRow w r =
      c22RankTwentyW1ExclusiveSign E r * c22RankTwentyOutputMinorityProjection sRow w r := by
  by_cases h₁ : r ∈ c22RankTwentyOutputKeyMask E 1
  · have h₀ : r ∉ c22RankTwentyOutputKeyMask E 0 := by
      intro h
      have hBoth := Finset.mem_inter.mpr ⟨h,h₁⟩
      rw [S.shared_exact] at hBoth
      exact hr (Finset.mem_singleton.mp hBoth)
    have hNeg : r ∈ c22RankTwentyOutputKeyMask E 1 \ c22RankTwentyOutputKeyMask E 0 :=
      Finset.mem_sdiff.mpr ⟨h₁,h₀⟩
    have hZero := c22_w1_reduced_output_off C w hw 0 r h₀
    simp only [c22RankTwentyOutputMajorityProjection,c22RankTwentyOutputMinorityProjection,
      c22RankTwentyW1ExclusiveSign,ite_eq_left hNeg,hZero,zero_add,zero_sub,neg_one_mul,neg_neg]
  · have hPos : r ∉ c22RankTwentyOutputKeyMask E 1 \ c22RankTwentyOutputKeyMask E 0 :=
      fun h => h₁ (Finset.mem_sdiff.mp h).1
    have hZero := c22_w1_reduced_output_off C w hw 1 r h₁
    simp only [c22RankTwentyOutputMajorityProjection,c22RankTwentyOutputMinorityProjection,
      c22RankTwentyW1ExclusiveSign,ite_eq_right hPos,hZero,mul_zero,add_zero,sub_zero,one_mul]

private theorem c22_w1_majority_quotient_sign_test (C : C22ActualLocalOutputTwoPlane P)
    (S : C22RankTwentyW1OutputSites E) (sRow : Fin 2) (w : Fin 22 → ZMod 11)
    (hw : w ∈ Submodule.span (ZMod 11) ({C.firstReduced,C.secondReduced} : Set (Fin 22 → ZMod 11)))
    (hMaj : C22InReducedPolynomialSpace 7 (c22RankTwentyOutputMajorityProjection sRow w))
    (g : ZMod 11 → ZMod 11)
    (hg : ∀ r, c22RankTwentyOutputMinorityProjection sRow w r = (r-S.absent)*g r) :
    ∃ Q : (ZMod 11)[X], Q.natDegree ≤ 6 ∧
      ∀ r : ZMod 11, r ≠ S.absent → r ≠ S.shared →
          Q.eval r = c22RankTwentyW1ExclusiveSign E r * g r := by
  have h0 := c22_w1_reduced_output_off C w hw 0 S.absent (S.absent_off 0 (Or.inl rfl))
  have h1 := c22_w1_reduced_output_off C w hw 1 S.absent (S.absent_off 1 (Or.inr rfl))
  have hZ : ∀ r ∈ ({S.absent} : Finset (ZMod 11)),
      c22RankTwentyOutputMajorityProjection sRow w r = 0 := by
    intro r hr
    rw [Finset.mem_singleton.mp hr]
    simp only [c22RankTwentyOutputMajorityProjection,h0,h1,mul_zero,add_zero]
  obtain ⟨Q,hQ,hEval,_hOff,_hCount⟩ :=
      c22_reduced_exteriorFactor_exact_zero_count 7 _ hMaj {S.absent} hZ
  refine ⟨Q,by simpa only [Finset.card_singleton] using hQ,?_⟩
  intro r hm hc
  apply mul_left_cancel₀ (sub_ne_zero.mpr hm)
  calc
    _ = c22RankTwentyOutputMajorityProjection sRow w r := by
      rw [hEval r]
      simp only [c22ReducedExteriorFactor,Finset.prod_singleton,
          Polynomial.eval_sub,Polynomial.eval_X,
        Polynomial.eval_C]
    _ = c22RankTwentyW1ExclusiveSign E r * c22RankTwentyOutputMinorityProjection sRow w r :=
      c22_w1_signed_exclusive C S sRow w hw r hc
    _ = _ := by rw [hg r]; ring

/-- Three exact sign moments after the literal absent/shared affine
normalization. The original mask and chart are unchanged. -/
theorem w1_literal_exclusiveSign_weighted_moments (C : C22ActualLocalOutputTwoPlane P)
    (S : C22RankTwentyW1OutputSites E) (sRow : Fin 2)
    (hDetect : ∀ w : Fin 22 → ZMod 11,
      w ∈ Submodule.span (ZMod 11) ({C.firstReduced,C.secondReduced} : Set (Fin 22 → ZMod 11)) →
      c22RankTwentyOutputMinorityProjection sRow w = 0 → w = 0)
    (hFirst : C22InReducedPolynomialSpace 2
        (c22RankTwentyOutputMinorityProjection sRow C.firstReduced))
    (hSecond : C22InReducedPolynomialSpace 2
        (c22RankTwentyOutputMinorityProjection sRow C.secondReduced))
    (hMajor : ∀ w : Fin 22 → ZMod 11,
      w ∈ Submodule.span (ZMod 11) ({C.firstReduced,C.secondReduced} : Set (Fin 22 → ZMod 11)) →
      C22InReducedPolynomialSpace 7 (c22RankTwentyOutputMajorityProjection sRow w))
    (k : Fin 3) :
    (∑ r : ZMod 11, c22RankTwentyW1ExclusiveSign E (S.literalOfNormalized r) *
      r^(k.val+1) * (r-1)) = 0 := by
  let τ := S.shared-S.absent
  have hτ : τ ≠ 0 := sub_ne_zero.mpr S.shared_ne_absent
  obtain ⟨w₀,hw₀,hw₀Eval⟩ :=
    C.oneHole_minority_affine_onto S sRow hDetect hFirst hSecond 1 0
  obtain ⟨w₁,hw₁,hw₁Eval⟩ :=
    C.oneHole_minority_affine_onto S sRow hDetect hFirst hSecond (-(τ⁻¹)*S.absent) τ⁻¹
  let g₁ (r : ZMod 11) := -(τ⁻¹)*S.absent+τ⁻¹*r
  have hg₀ (r : ZMod 11) :
      c22RankTwentyOutputMinorityProjection sRow w₀ r = (r-S.absent)*(1 : ZMod 11) := by
    simpa only [zero_mul,add_zero] using hw₀Eval r
  obtain ⟨Q₀,hQ₀,hS₀⟩ :=
    c22_w1_majority_quotient_sign_test C S sRow w₀ hw₀ (hMajor w₀ hw₀) (fun _ => 1) hg₀
  obtain ⟨Q₁,hQ₁,hS₁⟩ :=
    c22_w1_majority_quotient_sign_test C S sRow w₁ hw₁ (hMajor w₁ hw₁) g₁ hw₁Eval
  let L : (ZMod 11)[X] := Polynomial.C S.absent + Polynomial.C τ * X
  have hL : L.natDegree ≤ 1 := Polynomial.natDegree_add_le_of_degree_le (by simp)
    ((Polynomial.natDegree_C_mul_le τ X).trans (by simp))
  have hDegree (Q : (ZMod 11)[X]) (hQ : Q.natDegree ≤ 6) : (Q.comp L).natDegree ≤ 6 := calc
    _ ≤ Q.natDegree * L.natDegree := Polynomial.natDegree_comp_le
    _ ≤ 6 * 1 := Nat.mul_le_mul hQ hL
    _ = 6 := by decide
  have hNormEval (Q : (ZMod 11)[X]) (r : ZMod 11) :
      (Q.comp L).eval r = Q.eval (S.literalOfNormalized r) := by
    simp only [Polynomial.eval_comp,L,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_X,C22RankTwentyW1OutputSites.literalOfNormalized,τ]
  have hChart₀ : S.literalOfNormalized 0 = S.absent := by
      simp [C22RankTwentyW1OutputSites.literalOfNormalized]
  have hChart₁ : S.literalOfNormalized 1 = S.shared := by
    unfold C22RankTwentyW1OutputSites.literalOfNormalized
    ring
  have hAway (r : ZMod 11) (h0 : r ≠ 0) (h1 : r ≠ 1) :
      S.literalOfNormalized r ≠ S.absent ∧ S.literalOfNormalized r ≠ S.shared := by
    exact ⟨fun h => h0 (S.literalOfNormalized_injective (h.trans hChart₀.symm)),
      fun h => h1 (S.literalOfNormalized_injective (h.trans hChart₁.symm))⟩
  have hAffine (r : ZMod 11) : g₁ (S.literalOfNormalized r) = r := by
    change -(τ⁻¹)*S.absent+τ⁻¹*(S.absent+τ*r)=r
    calc
      _ = (τ⁻¹*τ)*r := by ring
      _ = _ := by rw [inv_mul_cancel₀ hτ,one_mul]
  let ε (r : ZMod 11) := c22RankTwentyW1ExclusiveSign E (S.literalOfNormalized r)
  have hTest₀ (r : ZMod 11) (h0 : r ≠ 0) (h1 : r ≠ 1) : (Q₀.comp L).eval r = ε r := by
    change (Q₀.comp L).eval r = c22RankTwentyW1ExclusiveSign E (S.literalOfNormalized r)
    rw [hNormEval,hS₀ _ (hAway r h0 h1).1 (hAway r h0 h1).2,mul_one]
  have hTest₁ (r : ZMod 11) (h0 : r ≠ 0) (h1 : r ≠ 1) : (Q₁.comp L).eval r = r*ε r := by
    rw [hNormEval,hS₁ _ (hAway r h0 h1).1 (hAway r h0 h1).2,hAffine]
    exact mul_comm _ _
  exact c22RankTwentyW1_weighted_sign_moments_of_two_tests ε (Q₀.comp L) (Q₁.comp L)
    (hDegree Q₀ hQ₀) (hDegree Q₁ hQ₁) hTest₀ hTest₁ k

end C22ActualLocalOutputTwoPlane

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
