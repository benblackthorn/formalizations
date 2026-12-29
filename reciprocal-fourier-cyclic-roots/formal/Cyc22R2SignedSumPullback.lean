module

public import Cyc22R2TwoSiteFourierEvaluation
public import Cyc22R2SignedSumCoefficientImages
public import Mathlib.Algebra.Field.ZMod

public section

/-! Signed-sum pullback on the two original C22 CRT keys. The frame retains the exact omitted
Fourier key and the Paley sign partition of the original transforms. The common nonzero factor
is not absorbed into a new root. Inversion is with ξ⁻¹, the inverse of the same positive ξ. This
leaf consumes the literal partition rather than deriving it from the outer support caps. -/

noncomputable section
open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval)

local notation "χ" => c22R2PrimeCharacter

/-- Two original support sites, an omitted frequency and the scaled Paley sign data. -/
structure C22R2PaleyFrame {K : Type*} [Field K] (ξ : K) (a b : ZMod 11 → K) where
  /-- First time site in the two-site Paley normalization. -/
  x0 : ZMod 11
  /-- Second time site in the two-site Paley normalization. -/
  x1 : ZMod 11
  /-- Frequency omitted from the two-site Paley spectrum. -/
  missing : ZMod 11
  x_ne : x0 ≠ x1
  b0_ne : b x0 ≠ 0
  b1_ne : b x1 ≠ 0
  b_off : ∀ x, x ≠ x0 → x ≠ x1 → b x = 0
  b_fourier_zero : ∀ y, fourierEval ξ b y = 0 ↔ y = missing
  a_fourier_at_missing : fourierEval ξ a missing = 0
  /-- Residues determining the sign pattern in the normalized Paley frame. -/
  signClass : Finset (ZMod 11)
  /-- Nonzero scalar multiplying the prescribed character signs. -/
  signScale : K
  signScale_ne : signScale ≠ 0
  signed (y : ZMod 11) (hy : fourierEval ξ b y ≠ 0) :
    fourierEval ξ a y =
      signScale * algebraMap ℤ K (c22R2IntegerSign signClass ((x1 - x0) * (y - missing))) *
        fourierEval ξ b y

/-- Displacement from the missing frequency scaled by the time gap. -/
def C22R2PaleyFrame.frequencyKey {K : Type*} [Field K] {ξ : K} {a b : ZMod 11 → K}
    (P : C22R2PaleyFrame ξ a b) (y : ZMod 11) : ZMod 11 :=
  (P.x1 - P.x0) * (y - P.missing)

/-- Affine coordinate taking the two time sites to zero and one. -/
@[expose] def C22R2PaleyFrame.timeKey {K : Type*} [Field K] {ξ : K} {a b : ZMod 11 → K}
    (P : C22R2PaleyFrame ξ a b) (x : ZMod 11) : ZMod 11 :=
  (P.x1 - P.x0)⁻¹ * (x - P.x0)

/-- Common Paley factor with the original missing frequency phase restored. -/
def C22R2PaleyFrame.commonScale {K : Type*} [Field K] {ξ : K} {a b : ZMod 11 → K}
    (P : C22R2PaleyFrame ξ a b) (x : ZMod 11) : K :=
  P.signScale * (b P.x1 * χ ξ (P.x1 * P.missing)) * χ ξ (-(x * P.missing))

theorem C22R2PaleyFrame.commonScale_ne_zero {K : Type*} [Field K] {ξ : K}
    {a b : ZMod 11 → K} (P : C22R2PaleyFrame ξ a b) (hξ : IsPrimitiveRoot ξ 11)
    (x : ZMod 11) : P.commonScale x ≠ 0 :=
  mul_ne_zero
    (mul_ne_zero P.signScale_ne (mul_ne_zero P.b1_ne (c22R2PrimeCharacter_ne_zero hξ _)))
    (c22R2PrimeCharacter_ne_zero hξ _)

private def c22R2FrequencyEquiv {K : Type*} [Field K] {ξ : K} {a b : ZMod 11 → K}
    (P : C22R2PaleyFrame ξ a b) : ZMod 11 ≃ ZMod 11 := by
  letI : Fact (Nat.Prime 11) := ⟨Nat.prime_eleven⟩
  let d := P.x1 - P.x0
  have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm P.x_ne)
  have hInv : d⁻¹ * d = 1 := (mul_comm _ _).trans (mul_inv_cancel₀ hd)
  refine ⟨P.frequencyKey, fun u => P.missing + d⁻¹ * u, ?_, ?_⟩
  · intro y
    change P.missing + d⁻¹ * (d * (y - P.missing)) = y
    rw [← mul_assoc, hInv, one_mul]; ring
  · intro u
    change d * (P.missing + d⁻¹ * u - P.missing) = u
    rw [show P.missing + d⁻¹ * u - P.missing = d⁻¹ * u by ring]
    exact mul_inv_cancel_left₀ hd u

private theorem c22R2_inverseSummand_eq {K : Type*} [Field K] {ξ : K}
    (hξ : IsPrimitiveRoot ξ 11) {a b : ZMod 11 → K} (P : C22R2PaleyFrame ξ a b)
    (x y : ZMod 11) :
    fourierEval ξ a y * (ξ⁻¹) ^ (x.val * y.val) =
      P.commonScale x * (algebraMap ℤ K (c22R2IntegerSign P.signClass (P.frequencyKey y)) *
        (χ ξ ((1 - P.timeKey x) * P.frequencyKey y) -
          χ ξ ((-(P.timeKey x)) * P.frequencyKey y))) := by
  let : Fact (Nat.Prime 11) := ⟨Nat.prime_eleven⟩
  let d := P.x1 - P.x0
  let h := y - P.missing
  let u := P.frequencyKey y
  let v := P.timeKey x
  change _ = P.commonScale x * (algebraMap ℤ K (c22R2IntegerSign P.signClass u) *
    (χ ξ ((1 - v) * u) - χ ξ ((-v) * u)))
  have hd : d ≠ 0 := sub_ne_zero.mpr (Ne.symm P.x_ne)
  have hY : P.missing + h = y := by dsimp only [h]; ring
  have hU : u = d * h := rfl
  have hV : d * v = x - P.x0 := mul_inv_cancel_left₀ hd (x - P.x0)
  have hA : fourierEval ξ a y =
      P.signScale * algebraMap ℤ K (c22R2IntegerSign P.signClass u) *
        fourierEval ξ b y := by
    by_cases hy : y = P.missing
    · rw [hy, P.a_fourier_at_missing, (P.b_fourier_zero P.missing).2 rfl, mul_zero]
    · exact P.signed y (fun h0 => hy ((P.b_fourier_zero y).1 h0))
  have hB : fourierEval ξ b y =
      (b P.x1 * χ ξ (P.x1 * P.missing)) * χ ξ (P.x0 * h) * (χ ξ (d * h) - 1) := by
    simpa only [hY, d] using
      c22R2TwoSite_fourierEval_phase hξ b P.x0 P.x1 P.missing P.x_ne P.b_off
        ((P.b_fourier_zero P.missing).2 rfl) h
  have hInverse : (ξ⁻¹) ^ (x.val * y.val) =
      χ ξ (-(x * P.missing)) * χ ξ (-(x * h)) := by
    rw [c22R2_inversePower_eq_negativeCharacter hξ]
    have hExp : -(x * y) = -(x * P.missing) + -(x * h) := by
      calc
        _ = -(x * (P.missing + h)) := congrArg (fun z : ZMod 11 => -(x * z)) hY.symm
        _ = _ := by ring
    rw [hExp, c22R2PrimeCharacter_add hξ]
  have hPhase : χ ξ (P.x0 * h) * χ ξ (-(x * h)) = χ ξ ((-v) * u) := by
    rw [← c22R2PrimeCharacter_add hξ]
    apply congrArg (χ ξ)
    calc
      _ = -(x - P.x0) * h := by ring
      _ = _ := by rw [← hV, hU]; ring
  have hShift : χ ξ (d * h) * χ ξ ((-v) * u) = χ ξ ((1 - v) * u) := by
    rw [← c22R2PrimeCharacter_add hξ]
    apply congrArg (χ ξ)
    rw [← hU]; ring
  calc
    _ = P.commonScale x * (algebraMap ℤ K (c22R2IntegerSign P.signClass u) *
        ((χ ξ (d * h) - 1) * (χ ξ (P.x0 * h) * χ ξ (-(x * h))))) := by
      rw [hA, hB, hInverse]
      unfold C22R2PaleyFrame.commonScale
      ring
    _ = _ := by rw [hPhase, sub_mul, one_mul, hShift]

/-- The actual inverse coefficient equals the signed-sum difference with
the same nonzero scale on both terms. -/
theorem c22R2_scaled_signedSum_pullback {K : Type*} [Field K] {ξ : K}
    (hξ : IsPrimitiveRoot ξ 11) {a b : ZMod 11 → K} (P : C22R2PaleyFrame ξ a b)
    (x : ZMod 11) :
    (11 : K) * a x =
      P.commonScale x * (c22R2SignedSum ξ P.signClass (1 - P.timeKey x) -
        c22R2SignedSum ξ P.signClass (-(P.timeKey x))) := by
  let f : ZMod 11 → K := fun u =>
    algebraMap ℤ K (c22R2IntegerSign P.signClass u) *
      (χ ξ ((1 - P.timeKey x) * u) - χ ξ ((-(P.timeKey x)) * u))
  have hReindex : (∑ y : ZMod 11, f (P.frequencyKey y)) = ∑ u : ZMod 11, f u :=
    (c22R2FrequencyEquiv P).sum_comp f
  calc
    _ = fourierEval (ξ⁻¹) (fourierEval ξ a) x :=
      (c22PrimeEleven_fourierEval_inverse_comp_apply hξ a x).symm
    _ = ∑ y : ZMod 11, fourierEval ξ a y * (ξ⁻¹) ^ (x.val * y.val) := rfl
    _ = ∑ y : ZMod 11, P.commonScale x * f (P.frequencyKey y) := by
      refine Finset.sum_congr rfl ?_
      intro y _
      exact c22R2_inverseSummand_eq hξ P x y
    _ = P.commonScale x * (∑ y : ZMod 11, f (P.frequencyKey y)) := by rw [Finset.mul_sum]
    _ = _ := by
      rw [hReindex]
      simp only [f, c22R2SignedSum, c22R2PrimeCharacter, mul_sub, Finset.sum_sub_distrib]

theorem c22R2_signedSum_eq_of_actual_zero {K : Type*} [Field K] {ξ : K}
    (hξ : IsPrimitiveRoot ξ 11) {a b : ZMod 11 → K} (P : C22R2PaleyFrame ξ a b)
    (x : ZMod 11) (hZero : a x = 0) :
    c22R2SignedSum ξ P.signClass (1 - P.timeKey x) =
      c22R2SignedSum ξ P.signClass (-(P.timeKey x)) := by
  have h := c22R2_scaled_signedSum_pullback hξ P x
  rw [hZero, mul_zero] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left (P.commonScale_ne_zero hξ x))

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
