module

public import Cyc22ActualRankTwentyW1NormalizedMinorMaskMoments

public section

/-! Characteristic-zero affine frequency normalization for the one-overlap C22 rank-twenty row
argument. It keeps every time key and changes the root to the explicit power shared−absent.
Selecting physical parity zero as the smaller output contributes one global sign on the large
time word. No sign identity is imposed at the shared mode. No weighted moment or quartic proof
is used here. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval)

attribute [local instance] c22CanonicalElevenNonzero

theorem c22_rankTwenty_w1_fourierEval_affine_modulation
    {K : Type*} [Field K] {ξ : K} (hξ : IsPrimitiveRoot ξ 11)
    (μ t y : ZMod 11) (w : ZMod 11 → K) :
    fourierEval (ξ ^ t.val) (fun x => c22R2PrimeCharacter ξ (μ*x) * w x) y =
      fourierEval ξ w (μ+t*y) := by
  unfold fourierEval
  refine Finset.sum_congr rfl ?_
  intro x _
  have hPow : (ξ ^ t.val) ^ (y.val*x.val) = c22R2PrimeCharacter ξ ((t*y)*x) := by
    rw [← pow_mul, ← Nat.mul_assoc]
    calc
      _ = (ξ ^ (t.val*y.val)) ^ x.val := pow_mul _ _ _
      _ = (ξ ^ (t*y).val) ^ x.val :=
        congrArg (fun d : K => d ^ x.val) (c22R2_pow_mul_val hξ t y)
      _ = ξ ^ ((t*y).val*x.val) := (pow_mul _ _ _).symm
      _ = _ := c22R2_pow_mul_val hξ (t*y) x
  rw [hPow, c22R2_pow_mul_val hξ (μ+t*y) x, add_mul,
    c22R2PrimeCharacter_add hξ]; ring

/-- Orientation sign negative at parity zero and positive at parity one. -/
@[expose] def c22RankTwentyW1OrientationSign (t : Fin 2) : ℂ :=
  if t = 0 then -1 else 1

/-- On the normalized nonshared modes, including the absent one,
the literal smaller exclusive mask selects the sign. -/
theorem c22_rankTwenty_w1_signed_at_normalized_unshared
    (ξ : ℂ) (hξ : IsPrimitiveRoot ξ 11) (E : Finset FourierTag22)
    (S : C22RankTwentyW1OutputSites E) (t : Fin 2)
    (a b : ZMod 11 → ℂ)
    (hPlus : ∀ r ∉ c22RankTwentyOutputKeyMask E 0, fourierEval ξ (fun x => a x+b x) r = 0)
    (hMinus : ∀ r ∉ c22RankTwentyOutputKeyMask E 1, fourierEval ξ (fun x => a x-b x) r = 0)
    (y : ZMod 11) (hy : y ≠ 1) :
    c22RankTwentyW1OrientationSign t * fourierEval ξ a (S.literalOfNormalized y) =
      (if y ∈ S.normalizedMinorExclusive t then (-1 : ℂ) else 1) *
        fourierEval ξ b (S.literalOfNormalized y) := by
  classical
  let r := S.literalOfNormalized y
  let U := c22RankTwentyOutputKeyMask E 0
  let V := c22RankTwentyOutputKeyMask E 1
  have hChartOne : S.literalOfNormalized 1 = S.shared := by
    unfold C22RankTwentyW1OutputSites.literalOfNormalized
    ring
  have hNo : ¬ (r ∈ U ∧ r ∈ V) := by
    intro h
    have hIn : r ∈ (U ∩ V) := Finset.mem_inter.mpr h
    change r ∈ c22RankTwentyOutputKeyMask E 0 ∩ c22RankTwentyOutputKeyMask E 1 at hIn
    rw [S.shared_exact, Finset.mem_singleton] at hIn
    exact hy (S.literalOfNormalized_injective (hIn.trans hChartOne.symm))
  have hT0 : y ∈ S.normalizedMinorExclusive 0 ↔ r ∈ U \ V := by
    simpa only [r, U, V, c22RankTwentyOppositeParity, ite_true] using
      S.mem_normalizedMinorExclusive 0 y
  have hT1 : y ∈ S.normalizedMinorExclusive 1 ↔ r ∈ V \ U := by
    simpa only [r, U, V, c22RankTwentyOppositeParity,
      ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] using
      S.mem_normalizedMinorExclusive 1 y
  have hPos (h : r ∉ V) : fourierEval ξ a r = fourierEval ξ b r := by
    apply sub_eq_zero.mp
    simpa only [fourierEval, sub_mul, Finset.sum_sub_distrib] using hMinus r h
  have hNeg (h : r ∉ U) : fourierEval ξ a r = -fourierEval ξ b r := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [fourierEval, add_mul, Finset.sum_add_distrib] using hPlus r h
  change c22RankTwentyW1OrientationSign t * fourierEval ξ a r =
    (if y ∈ S.normalizedMinorExclusive t then (-1 : ℂ) else 1) * fourierEval ξ b r
  by_cases hU : r ∈ U
  · have hV : r ∉ V := fun h => hNo ⟨hU,h⟩
    rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) t with rfl | rfl
    · rw [c22RankTwentyW1OrientationSign, ite_eq_left rfl,
        ite_eq_left (hT0.mpr (Finset.mem_sdiff.mpr ⟨hU,hV⟩)), hPos hV]
    · have hT : y ∉ S.normalizedMinorExclusive 1 :=
        fun h => hV (Finset.mem_sdiff.mp (hT1.mp h)).1
      rw [c22RankTwentyW1OrientationSign, ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
        ite_eq_right hT, hPos hV]
  · by_cases hV : r ∈ V
    · rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) t with rfl | rfl
      · have hT : y ∉ S.normalizedMinorExclusive 0 :=
          fun h => hU (Finset.mem_sdiff.mp (hT0.mp h)).1
        rw [c22RankTwentyW1OrientationSign, ite_eq_left rfl, ite_eq_right hT,
          hNeg hU, neg_one_mul, neg_neg, one_mul]
      · rw [c22RankTwentyW1OrientationSign, ite_eq_right (by decide : (1 : Fin 2) ≠ 0),
          ite_eq_left (hT1.mpr (Finset.mem_sdiff.mpr ⟨hV,hU⟩)), hNeg hU, one_mul, neg_one_mul]
    · have hBoth := c22PrimeEleven_inverseChannel_sameSite_zero_iff hξ a b r
      have ha : fourierEval ξ a r = 0 := hBoth.1.mp (by rw [hPlus r hU, hMinus r hV, add_zero])
      have hb : fourierEval ξ b r = 0 := hBoth.2.1.mp (by rw [hPlus r hU, hMinus r hV, sub_self])
      simp only [ha, hb, mul_zero]

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
