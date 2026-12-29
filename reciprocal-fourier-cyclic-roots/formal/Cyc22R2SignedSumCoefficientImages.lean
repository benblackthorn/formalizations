module

public import Cyclic22Phi11CoefficientReceiver
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Finset.Card

public section

/-! Degree is below eleven, including the frequency-zero case (one constant coefficient, the sum
of the signs). No input-word Fourier pullback in this leaf. -/

noncomputable section
open scoped BigOperators
open Polynomial
open Legendre.Kary.Signed.Cyclic22Phi11

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

/-- Integral sign negative on the selected class and positive off it. -/
@[expose] def c22R2IntegerSign (T : Finset (ZMod 11)) (z : ZMod 11) : ℤ :=
  if z ∈ T then -1 else 1

/-- Fourier sum of the integer sign pattern embedded in the coefficient field. -/
@[expose] def c22R2SignedSum {K : Type*} [Field K] (ξ : K)
    (T : Finset (ZMod 11)) (j : ZMod 11) : K :=
  ∑ y : ZMod 11, algebraMap ℤ K (c22R2IntegerSign T y) * ξ ^ (j * y).val

/-- Signed multiplicity of an exponent with all terms combined at frequency zero. -/
@[expose] def c22R2SignedCoeff (T : Finset (ZMod 11)) (j z : ZMod 11) : ℤ :=
  if j = 0 then (if z = 0 then ∑ y : ZMod 11, c22R2IntegerSign T y else 0)
  else c22R2IntegerSign T (j⁻¹ * z)

/-- Eleven signed exponent counts in the canonical residue order. -/
@[expose] def c22R2SignedVector (T : Finset (ZMod 11)) (j : ZMod 11) (i : Fin 11) : ℤ :=
  c22R2SignedCoeff T j ((ZMod.finEquiv 11) i)

private theorem c22R2_inv_mul_self (j : ZMod 11) (hj : j ≠ 0) : j⁻¹ * j = 1 := by
  let : Fact (Nat.Prime 11) := ⟨Nat.prime_eleven⟩
  exact (mul_comm _ _).trans (mul_inv_cancel₀ hj)

private def c22R2ScaleEquiv (j : ZMod 11) (hj : j ≠ 0) : ZMod 11 ≃ ZMod 11 where
  toFun z := j * z
  invFun z := j⁻¹ * z
  left_inv z := by
    change j⁻¹ * (j * z) = z
    rw [← mul_assoc, c22R2_inv_mul_self j hj, one_mul]
  right_inv z := by
    let : Fact (Nat.Prime 11) := ⟨Nat.prime_eleven⟩
    exact mul_inv_cancel_left₀ hj z

/-- Read each signed sum as evaluation of this literal eleven-slot integer vector. -/
theorem c22R2SignedCoeff_aeval_eq {K : Type*} [Field K] (ξ : K)
    (T : Finset (ZMod 11)) (j : ZMod 11) :
    aeval ξ (ofCoeffVector (c22R2SignedVector T j)) = c22R2SignedSum ξ T j := by
  have hAt : aeval ξ (ofCoeffVector (c22R2SignedVector T j)) =
      ∑ z : ZMod 11, algebraMap ℤ K (c22R2SignedCoeff T j z) * ξ ^ z.val := by
    calc
      _ = ∑ i : Fin 11, algebraMap ℤ K (c22R2SignedVector T j i) * ξ ^ i.val := by
        simp only [ofCoeffVector, map_sum, map_mul, map_pow, aeval_C, aeval_X]
      _ = ∑ i : Fin 11, algebraMap ℤ K (c22R2SignedCoeff T j ((ZMod.finEquiv 11) i)) *
          ξ ^ ((ZMod.finEquiv 11) i).val := rfl
      _ = _ := (ZMod.finEquiv 11).toEquiv.sum_comp
        (fun z : ZMod 11 => algebraMap ℤ K (c22R2SignedCoeff T j z) * ξ ^ z.val)
  rw [hAt]
  by_cases hj : j = 0
  · subst j
    calc
      _ = algebraMap ℤ K (c22R2SignedCoeff T 0 0) * ξ ^ (0 : ZMod 11).val := by
        refine Finset.sum_eq_single_of_mem 0 (Finset.mem_univ 0) ?_
        intro z _ hz
        simp only [c22R2SignedCoeff, ite_true, ite_eq_right hz, map_zero, zero_mul]
      _ = algebraMap ℤ K (∑ y : ZMod 11, c22R2IntegerSign T y) := by
        simp only [c22R2SignedCoeff, ite_true, ZMod.val_zero, pow_zero, mul_one]
      _ = _ := by
        simp only [c22R2SignedSum, zero_mul, ZMod.val_zero, pow_zero, mul_one, map_sum]
  · calc
      _ = ∑ y : ZMod 11, algebraMap ℤ K (c22R2SignedCoeff T j (j * y)) *
          ξ ^ (j * y).val :=
        ((c22R2ScaleEquiv j hj).sum_comp
          (fun z : ZMod 11 => algebraMap ℤ K (c22R2SignedCoeff T j z) * ξ ^ z.val)).symm
      _ = _ := by
        unfold c22R2SignedSum
        refine Finset.sum_congr rfl ?_
        intro y _
        simp only [c22R2SignedCoeff, ite_eq_right hj, ← mul_assoc, c22R2_inv_mul_self j hj, one_mul]

/-- Equality of signed sums makes the integer coefficient difference constant,
here read relative to the literal site zero rather than the last Fin slot. -/
theorem c22R2SignedCoeff_sub_eq_at_zero {K : Type*} [Field K] [CharZero K]
    {ξ : K} (hξ : IsPrimitiveRoot ξ 11) (T : Finset (ZMod 11)) (j k : ZMod 11)
    (hSum : c22R2SignedSum ξ T j = c22R2SignedSum ξ T k) (z : ZMod 11) :
    c22R2SignedCoeff T j z - c22R2SignedCoeff T k z =
      c22R2SignedCoeff T j 0 - c22R2SignedCoeff T k 0 := by
  let c := c22R2SignedVector T j
  let d := c22R2SignedVector T k
  have hEval : aeval ξ (ofCoeffVector c) = aeval ξ (ofCoeffVector d) :=
    (c22R2SignedCoeff_aeval_eq ξ T j).trans (hSum.trans (c22R2SignedCoeff_aeval_eq ξ T k).symm)
  have hNorm := (normalize11_eq_iff_aeval_eq hξ c d).2 hEval
  have hLast (i : Fin 11) : c i - d i = c (Fin.last 10) - d (Fin.last 10) := by
    by_cases hi : i.val < 10
    · let m : Fin 10 := ⟨i.val, hi⟩
      have hm : m.castSucc = i := Fin.ext rfl
      have hh := congrFun hNorm m
      change c m.castSucc - c (Fin.last 10) = d m.castSucc - d (Fin.last 10) at hh
      rw [hm] at hh
      omega
    · have hm : i = Fin.last 10 := by
        apply Fin.ext
        change i.val = 10
        have hi' := i.isLt
        omega
      rw [hm]
  let e : Fin 11 ≃ ZMod 11 := (ZMod.finEquiv 11).toEquiv
  have he : (ZMod.finEquiv 11) (e.symm z) = z := e.apply_symm_apply z
  have he0 : (ZMod.finEquiv 11) (0 : Fin 11) = 0 := map_zero _
  simpa only [c, d, c22R2SignedVector, he, he0] using
    (hLast (e.symm z)).trans (hLast 0).symm

private theorem c22R2_sign_eq_neg_one_iff (T : Finset (ZMod 11)) (z : ZMod 11) :
    c22R2IntegerSign T z = -1 ↔ z ∈ T := by
  by_cases hz : z ∈ T
  · rw [c22R2IntegerSign, ite_eq_left hz]
    exact ⟨fun _ => hz, fun _ => rfl⟩
  · rw [c22R2IntegerSign, ite_eq_right hz]
    exact ⟨fun h => ((by decide : (1 : ℤ) ≠ -1) h).elim, fun h => (hz h).elim⟩

private theorem c22R2_mem_image_mul_iff (T : Finset (ZMod 11))
    (j : ZMod 11) (hj : j ≠ 0) (z : ZMod 11) :
    z ∈ T.image (fun y => j * y) ↔ j⁻¹ * z ∈ T := by
  constructor
  · intro hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
    simpa only [← mul_assoc, c22R2_inv_mul_self j hj, one_mul] using hy
  · intro hz
    let : Fact (Nat.Prime 11) := ⟨Nat.prime_eleven⟩
    exact Finset.mem_image.mpr ⟨j⁻¹ * z, hz, mul_inv_cancel_left₀ hj z⟩

theorem c22R2SignedSum_eq_image_of_nonzero {K : Type*} [Field K] [CharZero K]
    {ξ : K} (hξ : IsPrimitiveRoot ξ 11) (T : Finset (ZMod 11))
    (hT0 : (0 : ZMod 11) ∉ T) (j k : ZMod 11) (hj : j ≠ 0) (hk : k ≠ 0)
    (hSum : c22R2SignedSum ξ T j = c22R2SignedSum ξ T k) :
    T.image (fun y => j * y) = T.image (fun y => k * y) := by
  apply Finset.ext
  intro z
  have hAt0 : c22R2SignedCoeff T j 0 - c22R2SignedCoeff T k 0 = 0 := by
    simp only [c22R2SignedCoeff, ite_eq_right hj, ite_eq_right hk, mul_zero, c22R2IntegerSign,
      ite_eq_right hT0, sub_self]
  have hAt := c22R2SignedCoeff_sub_eq_at_zero hξ T j k hSum z
  rw [hAt0, sub_eq_zero] at hAt
  have hSign : c22R2IntegerSign T (j⁻¹ * z) = c22R2IntegerSign T (k⁻¹ * z) := by
    simpa only [c22R2SignedCoeff, ite_eq_right hj, ite_eq_right hk] using hAt
  rw [c22R2_mem_image_mul_iff T j hj, c22R2_mem_image_mul_iff T k hk,
    ← c22R2_sign_eq_neg_one_iff T (j⁻¹ * z), ← c22R2_sign_eq_neg_one_iff T (k⁻¹ * z), hSign]

/-- Frequency zero cannot give the same value as a nonzero frequency when
both signs are present at nonzero sites. The zero-frequency vector is zero
at both of the distinct-sign coefficient sites. -/
theorem c22R2SignedSum_ne_zeroFreq {K : Type*} [Field K] [CharZero K]
    {ξ : K} (hξ : IsPrimitiveRoot ξ 11) (T : Finset (ZMod 11)) (j : ZMod 11) (hj : j ≠ 0)
    (u w : ZMod 11) (hu : u ∈ T) (hw : w ∉ T) (hu0 : u ≠ 0) (hw0 : w ≠ 0) :
    c22R2SignedSum ξ T j ≠ c22R2SignedSum ξ T 0 := by
  let : Fact (Nat.Prime 11) := ⟨Nat.prime_eleven⟩
  intro hSum
  have hDiff := c22R2SignedCoeff_sub_eq_at_zero hξ T j 0 hSum
  have h := (hDiff (j * u)).trans (hDiff (j * w)).symm
  have hju : j * u ≠ 0 := mul_ne_zero hj hu0
  have hjw : j * w ≠ 0 := mul_ne_zero hj hw0
  have hInt : (-1 : ℤ) = 1 := by
    simpa only [c22R2SignedCoeff, ite_eq_right hj, ite_true, ← mul_assoc,
      c22R2_inv_mul_self j hj, one_mul, ite_eq_right hju, ite_eq_right hjw, c22R2IntegerSign,
      ite_eq_left hu, ite_eq_right hw, sub_zero] using h
  omega

/-- The exact input for the four-site scalar-invariance receiver. -/
theorem c22R2SignedSum_eq_gives_literal_images {K : Type*} [Field K] [CharZero K]
    {ξ : K} (hξ : IsPrimitiveRoot ξ 11) (T : Finset (ZMod 11))
    (hCard : T.card = 4) (hT0 : (0 : ZMod 11) ∉ T) (v : ZMod 11)
    (hSum : c22R2SignedSum ξ T (1 - v) = c22R2SignedSum ξ T (-v)) :
    v ≠ 0 ∧ v ≠ 1 ∧ T.image (fun y => (1 - v) * y) = T.image (fun y => (-v) * y) := by
  have hTne : T.Nonempty := Finset.card_pos.mp (by rw [hCard]; decide)
  obtain ⟨u, hu⟩ := hTne
  have hu0 : u ≠ 0 := fun h => hT0 (by simpa only [h] using hu)
  have hBig : T.card < ((Finset.univ : Finset (ZMod 11)).erase 0).card := by
    rw [hCard, Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod 11)),
      Finset.card_univ, ZMod.card]; decide
  obtain ⟨w, hw, hwT⟩ := Finset.exists_mem_notMem_of_card_lt_card hBig
  have hw0 : w ≠ 0 := (Finset.mem_erase.mp hw).1
  have hNe (j : ZMod 11) (hj : j ≠ 0) : c22R2SignedSum ξ T j ≠ c22R2SignedSum ξ T 0 :=
    c22R2SignedSum_ne_zeroFreq hξ T j hj u w hu hwT hu0 hw0
  have hv0 : v ≠ 0 := by
    intro h
    subst v
    exact hNe 1 (by decide) (by simpa only [sub_zero, neg_zero] using hSum)
  have hv1 : v ≠ 1 := by
    intro h
    subst v
    exact hNe (-1) (by decide) (by simpa only [sub_self] using hSum.symm)
  exact ⟨hv0, hv1, c22R2SignedSum_eq_image_of_nonzero hξ T hT0 (1 - v) (-v)
    (sub_ne_zero.mpr (Ne.symm hv1)) (neg_ne_zero.mpr hv0) hSum⟩

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

end
