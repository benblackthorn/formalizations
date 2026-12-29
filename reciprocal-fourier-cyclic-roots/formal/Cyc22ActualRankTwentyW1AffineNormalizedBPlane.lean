module

public import Cyc22RankTwentyW1AffinePhaseAndExclusiveSign
public import Cyc22RankTwentyW1IntegralRowsOfNormalizedPlane
public import Cyc22ActualRankTwentyLiteralBProjection

public section

/-! The actual one-overlap affine lift of the literal C22 rank-twenty B-plane. Time sites,
omitted C and original B are unchanged. The pointwise invertible modulation maps the actual
plane, and the same q-selected root is raised to shared−absent. The exact normalized
minority-exclusive mask uses the affine coordinates, with the appropriate global sign on the
large word. No quartic mask evaluation, fifth/ sixth moments, diagonal elimination, or
rank/cutoff conclusion. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval)

attribute [local instance] c22MatchedCyclotomic11Field

/-- Prime-character modulation on the selected minor input sites. -/
def c22RankTwentyW1ModulateOnB (ξ : ℂ) (hξ : IsPrimitiveRoot ξ 11)
    (μ : ZMod 11) (B : Finset (ZMod 11)) : (↥B → ℂ) ≃ₗ[ℂ] (↥B → ℂ) where
  toFun := fun c x => c22R2PrimeCharacter ξ (μ*x.val) * c x
  invFun := fun d x => (c22R2PrimeCharacter ξ (μ*x.val))⁻¹ * d x
  left_inv c := by
    funext x
    change (c22R2PrimeCharacter ξ (μ*x.val))⁻¹ *
      (c22R2PrimeCharacter ξ (μ*x.val) * c x) = c x
    rw [← mul_assoc, inv_mul_cancel₀ (c22R2PrimeCharacter_ne_zero hξ _), one_mul]
  right_inv d := by
    funext x
    change c22R2PrimeCharacter ξ (μ*x.val) *
      ((c22R2PrimeCharacter ξ (μ*x.val))⁻¹ * d x) = d x
    rw [← mul_assoc, mul_inv_cancel₀ (c22R2PrimeCharacter_ne_zero hξ _), one_mul]
  map_add' u v := by
    funext x
    exact mul_add _ _ _
  map_smul' c u := by
    funext x
    change c22R2PrimeCharacter ξ (μ*x.val) * (c * u x) =
      c * (c22R2PrimeCharacter ξ (μ*x.val) * u x)
    ring

/-- The normalized plane is the pointwise modulation of the exact
original plane, not a new arbitrary subspace of the same dimension. -/
theorem c22_rankTwenty_w1_affine_normalized_literal_B_plane_of_raw
    (ξ : ℂ) (hξ : IsPrimitiveRoot ξ 11) (E : Finset FourierTag22)
    (S : C22RankTwentyW1OutputSites E) (t : Fin 2) (A B : Finset (ZMod 11))
    (P : Submodule ℂ (↥B → ℂ))
    (hRaw : C22Rank20RawLiteralSpectralLifts ξ A B
      (c22RankTwentyOutputKeyMask E 0) (c22RankTwentyOutputKeyMask E 1) P) :
    let Q := P.map (c22RankTwentyW1ModulateOnB ξ hξ S.absent B).toLinearMap
    Module.finrank ℂ Q = Module.finrank ℂ P ∧
      C22RankTwentyW1NormalizedLiteralBLifts (ξ ^ (S.shared-S.absent).val)
        (S.normalizedMinorExclusive t) B Aᶜ Q := by
  classical
  intro Q
  let M := c22RankTwentyW1ModulateOnB ξ hξ S.absent B
  refine ⟨M.finrank_map_eq P, ?_⟩
  intro v hv
  obtain ⟨c,hc,hRead⟩ := Submodule.mem_map.mp hv
  obtain ⟨a,b,hA,hB,hAt,hPlus,hMinus⟩ := hRaw c hc
  let ζ := ξ ^ (S.shared-S.absent).val
  let σ := c22RankTwentyW1OrientationSign t
  let T := S.normalizedMinorExclusive t
  let a' (x : ZMod 11) := σ * (c22R2PrimeCharacter ξ (S.absent*x) * a x)
  let b' (x : ZMod 11) := c22R2PrimeCharacter ξ (S.absent*x) * b x
  have hBP (y : ZMod 11) : fourierEval ζ b' y = fourierEval ξ b (S.literalOfNormalized y) :=
    c22_rankTwenty_w1_fourierEval_affine_modulation hξ S.absent (S.shared-S.absent) y b
  have hAP (y : ZMod 11) :
      fourierEval ζ a' y = σ * fourierEval ξ a (S.literalOfNormalized y) := by
    calc
      _ = σ * fourierEval ζ (fun x => c22R2PrimeCharacter ξ (S.absent*x)*a x) y := by
        simp only [a', fourierEval, mul_assoc, Finset.mul_sum]
      _ = _ := congrArg (fun z : ℂ => σ*z)
        (c22_rankTwenty_w1_fourierEval_affine_modulation hξ S.absent (S.shared-S.absent) y a)
  have hChartZero : S.literalOfNormalized 0 = S.absent := by
    simp only [C22RankTwentyW1OutputSites.literalOfNormalized, mul_zero, add_zero]
  have hOldZero : fourierEval ξ b S.absent = 0 := by
    have hP := hPlus S.absent (S.absent_off 0 (Or.inl rfl))
    have hM := hMinus S.absent (S.absent_off 1 (Or.inr rfl))
    exact (c22PrimeEleven_inverseChannel_sameSite_zero_iff hξ a b S.absent).2.1.mp
      (by rw [hP,hM,sub_self])
  have hZero : fourierEval ζ b' 0 = 0 := by rw [hBP 0,hChartZero,hOldZero]
  let τ := fourierEval ζ a' 1 - (if (1 : ZMod 11) ∈ T then (-1 : ℂ) else 1) * fourierEval ζ b' 1
  refine ⟨a',b',τ,?_,?_,?_,hZero,?_⟩
  · intro x hx
    simp only [a', hA x (Finset.mem_compl.mp hx), mul_zero]
  · intro x hx
    simp only [b', hB x hx, mul_zero]
  · intro x
    have h := congrFun hRead x
    change c22R2PrimeCharacter ξ (S.absent*x.val) * c x = v x at h
    simpa only [b',hAt x] using h
  · intro y
    by_cases hy : y = 1
    · subst y
      rw [ite_eq_left rfl]
      dsimp only [τ]
      ring
    · rw [ite_eq_right hy,add_zero,hAP y,hBP y]
      exact c22_rankTwenty_w1_signed_at_normalized_unshared ξ hξ E S t a b hPlus hMinus y hy

/-- Actual full selected supports and rank, at the fixed physical
root. No orientation swap acts on the literal input labels A or B
beyond naming the two original input parity tags. -/
theorem c22Actual_rankTwenty_w1_exists_affine_normalized_literal_B_plane
    (q : C22ProjectiveRoot) (E : Finset FourierTag22) (hCyc : C22ActualProperBalancedCyclicFlat q E)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hRank : (c22PhysicalProjectiveDecone q).centralRank E = 20)
    (aTag bTag : Fin 2) (hTags : aTag ≠ bTag)
    (S : C22RankTwentyW1OutputSites E) (t : Fin 2) :
    let A := c22RankTwentySelectedFourierResidues E aTag
    let B := c22RankTwentySelectedFourierResidues E bTag
    ∃ Q : Submodule ℂ (↥B → ℂ), Module.finrank ℂ Q = 2 ∧
      C22RankTwentyW1NormalizedLiteralBLifts (c22ActualCRTPrimeRoot q ^ (S.shared-S.absent).val)
        (S.normalizedMinorExclusive t) B Aᶜ Q := by
  intro A B
  obtain ⟨P,hDim,hRaw⟩ :=
    c22Actual_rankTwenty_exists_raw_literal_B_plane q E hCyc hLeft hRight hRank aTag bTag hTags
  let ξ := c22ActualCRTPrimeRoot q
  have hξ : IsPrimitiveRoot ξ 11 := c22ActualCRTPrimeRoot_isPrimitiveRoot q
  obtain ⟨hDimQ,hQ⟩ :=
    c22_rankTwenty_w1_affine_normalized_literal_B_plane_of_raw ξ hξ E S t A B P hRaw
  exact ⟨_, hDimQ.trans hDim, hQ⟩

/-- The actual affine lift discharges the normalized-lifts premise of
3678, keeping the same named integral root power and original B,C. -/
theorem c22Actual_rankTwenty_w1_integral_rows_of_actual_affine_chart
    (q : C22ProjectiveRoot) (E : Finset FourierTag22) (hCyc : C22ActualProperBalancedCyclicFlat q E)
    (hLeft : E.toLeft.card = 11) (hRight : E.toRight.card = 11)
    (hRank : (c22PhysicalProjectiveDecone q).centralRank E = 20)
    (aTag bTag : Fin 2) (hTags : aTag ≠ bTag)
    (hThree : (c22RankTwentySelectedFourierResidues E bTag).card = 3)
    (S : C22RankTwentyW1OutputSites E) (t : Fin 2) :
    let B := c22RankTwentySelectedFourierResidues E bTag
    let C := (c22RankTwentySelectedFourierResidues E aTag)ᶜ
    let T := S.normalizedMinorExclusive t
    let η := c22MatchedCyclotomic11IntegralGenerator q ^ (S.shared-S.absent).val
    ∀ x ∈ C, ∀ z ∈ C, ∀ j ∈ B, ∀ k ∈ B,
      c22RankTwentyW1IntegralRow η T x j - c22RankTwentyW1IntegralRow η T z j =
      c22RankTwentyW1IntegralRow η T x k - c22RankTwentyW1IntegralRow η T z k := by
  intro B C T η
  obtain ⟨Q,hQDim,hLift⟩ :=
    c22Actual_rankTwenty_w1_exists_affine_normalized_literal_B_plane
      q E hCyc hLeft hRight hRank aTag bTag hTags S t
  exact c22Actual_rankTwenty_w1_matched_integral_rows_of_normalized_literal_B_plane
    q (S.shared-S.absent) (sub_ne_zero.mpr S.shared_ne_absent) T B C hThree Q hQDim.ge hLift

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
