module

public import Cyc22RankTwentySingletonPrimeFourier
public import Cyc22R2SignedSumCoefficientImages
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Int.Cast.Lemmas

public section

/-! The width-eleven nonconstant-sign step of the C22 rank-twenty two-site projection argument
(written size11-circuit L26). The sign word occupies all eleven keys. At the zero frequency its
sum is odd. At a nonzero frequency multiplication permutes the same eleven coefficient sites, so
the characteristic-zero cyclotomic comparison excludes a zero. The normalized inverse formula
uses j−x, with x and the delta site j unchanged. No cap-ten omitted key or residue-field
evaluation is used. -/

noncomputable section
open scoped BigOperators
open Polynomial
open Legendre.Kary.Signed.Cyclic22Phi11

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open Legendre.Kary.Signed.Laurent.FourierNewton (fourierEval supportSites)

attribute [local instance] c22CanonicalElevenNonzero

theorem c22_rankTwenty_signedSum_at_zero {K : Type*} [Field K]
    (ξ : K) (T : Finset (ZMod 11)) :
    c22R2SignedSum ξ T 0 = algebraMap ℤ K (11 - 2 * (T.card : ℤ)) := by
  have hFilter : (Finset.univ : Finset (ZMod 11)).filter (fun y => y ∈ T) = T := by
    ext y
    simp
  have hIndicator : (∑ y : ZMod 11, if y ∈ T then (1 : ℤ) else 0) = (T.card : ℤ) := by
    rw [Finset.sum_boole, hFilter]
  have hInt : (∑ y : ZMod 11, c22R2IntegerSign T y) = 11 - 2 * (T.card : ℤ) := by
    calc
      _ = ∑ y : ZMod 11, ((1 : ℤ) - 2 * (if y ∈ T then 1 else 0)) := by
        refine Finset.sum_congr rfl ?_
        intro y _
        by_cases hy : y ∈ T <;> simp [c22R2IntegerSign, hy]
      _ = _ := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hIndicator]
        simp only [Finset.sum_const, nsmul_one, Finset.card_univ, ZMod.card,
          Nat.cast_ofNat]
  simpa only [c22R2SignedSum, zero_mul, ZMod.val_zero, pow_zero, mul_one, map_sum] using
    congrArg (algebraMap ℤ K) hInt

theorem c22_rankTwenty_signedSum_ne_zero {K : Type*} [Field K] [CharZero K]
    {ξ : K} (hξ : IsPrimitiveRoot ξ 11) (T : Finset (ZMod 11))
    (hYes : T.Nonempty) (hNo : ∃ w : ZMod 11, w ∉ T) (j : ZMod 11) :
    c22R2SignedSum ξ T j ≠ 0 := by
  intro hZero
  by_cases hj : j = 0
  · subst j
    rw [c22_rankTwenty_signedSum_at_zero] at hZero
    change ((11 - 2 * (T.card : ℤ) : ℤ) : K) = 0 at hZero
    have hInt : (11 : ℤ) - 2 * (T.card : ℤ) = 0 := Int.cast_eq_zero.mp hZero
    omega
  · let c := c22R2SignedVector T j
    have hEval : aeval ξ (ofCoeffVector c) =
        aeval ξ (ofCoeffVector (fun _ : Fin 11 => (0 : ℤ))) := by
      change aeval ξ (ofCoeffVector (c22R2SignedVector T j)) = _
      rw [c22R2SignedCoeff_aeval_eq, hZero]
      simp [ofCoeffVector]
    have hNorm := (normalize11_eq_iff_aeval_eq hξ c (fun _ : Fin 11 => (0 : ℤ))).2 hEval
    have hSlots (i : Fin 11) : c i = c (Fin.last 10) := by
      by_cases hi : i.val < 10
      · let k : Fin 10 := ⟨i.val, hi⟩
        have hk : k.castSucc = i := Fin.ext rfl
        have h := congrFun hNorm k
        change c k.castSucc - c (Fin.last 10) = (0 : ℤ) - 0 at h
        rw [hk] at h
        omega
      · have hk : i = Fin.last 10 := by
          apply Fin.ext
          have hi' := i.isLt
          change i.val = 10
          omega
        rw [hk]
    let e : Fin 11 ≃ ZMod 11 := (ZMod.finEquiv 11).toEquiv
    have hCoeff (z : ZMod 11) : c22R2SignedCoeff T j z = c (Fin.last 10) := by
      have he : (ZMod.finEquiv 11) (e.symm z) = z := e.apply_symm_apply z
      simpa only [c, c22R2SignedVector, he] using hSlots (e.symm z)
    obtain ⟨u, hu⟩ := hYes
    obtain ⟨w, hw⟩ := hNo
    let : Fact (Nat.Prime 11) := ⟨Nat.prime_eleven⟩
    have hinv : j⁻¹ * j = 1 := (mul_comm _ _).trans (mul_inv_cancel₀ hj)
    have hSigns : (-1 : ℤ) = 1 := by
      simpa only [c22R2SignedCoeff, ite_eq_right hj, ← mul_assoc, hinv, one_mul,
        c22R2IntegerSign, ite_eq_left hu,
          ite_eq_right hw] using (hCoeff (j * u)).trans (hCoeff (j * w)).symm
    omega

/-- The inverse coefficient of the mate at original x is the signed
sum at j−x with only the original delta coefficient outside the sum. -/
theorem c22_rankTwenty_delta_mate_inverse_readback {K : Type*} [Field K]
    {ξ : K} (hξ : IsPrimitiveRoot ξ 11) (δ w : ZMod 11 → K) (j : ZMod 11)
    (hDelta : supportSites δ = {j}) (T : Finset (ZMod 11))
    (hSign : ∀ y, fourierEval ξ w y =
      algebraMap ℤ K (c22R2IntegerSign T y) * fourierEval ξ δ y) (x : ZMod 11) :
    (11 : K) * w x = δ j * c22R2SignedSum ξ T (j - x) := by
  classical
  have hOff (z : ZMod 11) (hz : z ≠ j) : δ z = 0 := by
    by_contra hn
    have hm := (c22R2_mem_supportSites δ z).2 hn
    rw [hDelta, Finset.mem_singleton] at hm
    exact hz hm
  have hVal (y : ZMod 11) : ξ ^ (y.val * j.val) = c22R2PrimeCharacter ξ (j * y) := by
    unfold c22R2PrimeCharacter
    rw [Nat.mul_comm y.val j.val, ZMod.val_mul]
    simpa only [hξ.eq_orderOf] using (pow_mod_orderOf ξ (j.val * y.val)).symm
  calc
    _ = fourierEval (ξ⁻¹) (fourierEval ξ w) x :=
      (c22PrimeEleven_fourierEval_inverse_comp_apply hξ w x).symm
    _ = ∑ y : ZMod 11, fourierEval ξ w y * (ξ⁻¹) ^ (x.val * y.val) := rfl
    _ = ∑ y : ZMod 11, δ j * (algebraMap ℤ K (c22R2IntegerSign T y) * ξ ^ ((j - x) * y).val) := by
      refine Finset.sum_congr rfl ?_
      intro y _
      rw [hSign y, c22_rank20_singleton_primeFourier_apply ξ δ j hOff y, hVal y,
        c22R2_inversePower_eq_negativeCharacter hξ x y]
      have hExp : j * y + -(x * y) = (j - x) * y := by ring
      calc
        _ = δ j * (algebraMap ℤ K (c22R2IntegerSign T y) *
            (c22R2PrimeCharacter ξ (j * y) * c22R2PrimeCharacter ξ (-(x * y)))) := by ring
        _ = _ := by rw [← c22R2PrimeCharacter_add hξ, hExp]; rfl
    _ = _ := by rw [c22R2SignedSum, Finset.mul_sum]

theorem c22_rankTwenty_delta_mate_nonzero_at_every_key {K : Type*} [Field K] [CharZero K]
    {ξ : K} (hξ : IsPrimitiveRoot ξ 11) (δ w : ZMod 11 → K) (j : ZMod 11)
    (hDelta : supportSites δ = {j}) (T : Finset (ZMod 11))
    (hYes : T.Nonempty) (hNo : ∃ y : ZMod 11, y ∉ T)
    (hSign : ∀ y, fourierEval ξ w y =
      algebraMap ℤ K (c22R2IntegerSign T y) * fourierEval ξ δ y) (x : ZMod 11) :
    w x ≠ 0 := by
  have hj : δ j ≠ 0 := (c22R2_mem_supportSites δ j).1 (by rw [hDelta]; simp)
  intro hx
  have h := c22_rankTwenty_delta_mate_inverse_readback hξ δ w j hDelta T hSign x
  rw [hx, mul_zero] at h
  exact (mul_ne_zero hj (c22_rankTwenty_signedSum_ne_zero hξ T hYes hNo (j - x))) h.symm

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
