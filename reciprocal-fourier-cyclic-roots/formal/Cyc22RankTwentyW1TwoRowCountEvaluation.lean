module

public import Cyclic22Phi11ZeroSumCoefficientComparison
public import Cyc22RankTwentyW1TwoRowSignedCountMoments
public import Cyc22RankTwentyW1RectangleKernel

public section

/-! Partition the literal signed counts into their residue coordinates.
Their evaluations are the row-zero minus row-one kernel values. No choice
of affine chart or calculation of moments is used here. -/

open scoped BigOperators

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

private theorem sum_cast_indicator_mul_weight {R : Type*} [Ring R]
    (T : Finset (ZMod 11)) (f : ZMod 11 → ZMod 11) (w : ZMod 11 → R) :
    (∑ r : ZMod 11, ((∑ t ∈ T, if f t = r then (1 : ℤ) else 0) : R) * w r) =
      ∑ t ∈ T, w (f t) := by
  calc
    _ = ∑ r : ZMod 11, ∑ t ∈ T, ((if f t = r then (1 : ℤ) else 0) : R) * w r := by
      simp only [Finset.sum_mul]
    _ = ∑ t ∈ T, ∑ r : ZMod 11, ((if f t = r then (1 : ℤ) else 0) : R) * w r :=
      Finset.sum_comm
    _ = _ := by
      refine Finset.sum_congr rfl (fun t _ => ?_)
      calc
        _ = ((if f t = f t then (1 : ℤ) else 0) : R) * w (f t) :=
          Finset.sum_eq_single_of_mem (f t) (Finset.mem_univ _) (by
            intro r _ hr
            simp [Ne.symm hr])
        _ = _ := by simp

private theorem sum_cast_twoRowCount_mul_weight {R : Type*} [Ring R]
    (T : Finset (ZMod 11)) (j : ZMod 11) (w : ZMod 11 → R) :
    (∑ r : ZMod 11, (c22RankTwentyW1TwoRowExponentCount T j r : R) * w r) =
      (∑ t ∈ T, w (j*t)) - (∑ t ∈ T, w ((j-1)*t+1)) := by
  unfold c22RankTwentyW1TwoRowExponentCount
  simp only [Int.cast_sub, Int.cast_sum, Int.cast_ite, Int.cast_zero,
    sub_mul (α := R), Finset.sum_sub_distrib]
  rw [sum_cast_indicator_mul_weight T (fun t => j*t) w,
    sum_cast_indicator_mul_weight T (fun t => (j-1)*t+1) w]

/-- Exponent i.val is the least representative of the residue indexed by i. -/
def c22RankTwentyW1TwoRowExponentWord (T : Finset (ZMod 11)) (j : ZMod 11)
    (i : Fin 11) : ℤ :=
  c22RankTwentyW1TwoRowExponentCount T j (ZMod.finEquiv 11 i)

theorem c22RankTwentyW1_twoRowExponentWord_sum_zero
    (T : Finset (ZMod 11)) (j : ZMod 11) :
    (∑ i : Fin 11, c22RankTwentyW1TwoRowExponentWord T j i) = 0 := by
  calc
    _ = ∑ r : ZMod 11, c22RankTwentyW1TwoRowExponentCount T j r :=
      Fintype.sum_equiv (ZMod.finEquiv 11).toEquiv _ _ (fun _ => rfl)
    _ = 0 := by
      simpa using sum_cast_twoRowCount_mul_weight (R := ℤ) T j (fun _ => 1)

theorem c22RankTwentyW1_twoRowExponentWord_eval (ζ : ℂ)
    (T : Finset (ZMod 11)) (j : ZMod 11) :
    (∑ i : Fin 11, (c22RankTwentyW1TwoRowExponentWord T j i : ℂ) * ζ ^ i.val) =
      c22RankTwentyW1RectangleKernel ζ T 0 j - c22RankTwentyW1RectangleKernel ζ T 1 j := by
  have h0 : (∑ t ∈ T, ζ ^ (j*t).val) = c22RankTwentyW1RectangleKernel ζ T 0 j := by
    unfold c22RankTwentyW1RectangleKernel
    exact Finset.sum_congr rfl (fun t _ => by rw [mul_zero, sub_zero, mul_comm j t])
  have h1 : (∑ t ∈ T, ζ ^ ((j-1)*t+1).val) = c22RankTwentyW1RectangleKernel ζ T 1 j := by
    unfold c22RankTwentyW1RectangleKernel
    refine Finset.sum_congr rfl (fun t _ => ?_)
    rw [show (j-1)*t+1 = t*j-(t-1)*1 from by ring]
  calc
    _ = ∑ r : ZMod 11, (c22RankTwentyW1TwoRowExponentCount T j r : ℂ) * ζ ^ r.val :=
      Fintype.sum_equiv (ZMod.finEquiv 11).toEquiv _ _ (fun _ => rfl)
    _ = (∑ t ∈ T, ζ ^ (j*t).val) - (∑ t ∈ T, ζ ^ ((j-1)*t+1).val) :=
      sum_cast_twoRowCount_mul_weight T j (fun r => ζ ^ r.val)
    _ = _ := by rw [h0, h1]

/-- Equality of two row differences gives equality of all signed integer counts. -/
theorem c22RankTwentyW1_twoRowExponentCount_eq_of_rowDiff_eq {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ 11) (T : Finset (ZMod 11)) (j k : ZMod 11)
    (h : c22RankTwentyW1RectangleKernel ζ T 0 j - c22RankTwentyW1RectangleKernel ζ T 1 j =
      c22RankTwentyW1RectangleKernel ζ T 0 k - c22RankTwentyW1RectangleKernel ζ T 1 k) :
    ∀ r : ZMod 11, c22RankTwentyW1TwoRowExponentCount T j r =
      c22RankTwentyW1TwoRowExponentCount T k r := by
  have hw := (Legendre.Kary.Signed.Cyclic22Phi11.signedCount_eval_eq_iff_of_zero_sums hζ
    (c22RankTwentyW1TwoRowExponentWord T j) (c22RankTwentyW1TwoRowExponentWord T k)
    (c22RankTwentyW1_twoRowExponentWord_sum_zero T j)
    (c22RankTwentyW1_twoRowExponentWord_sum_zero T k)).mp
    ((c22RankTwentyW1_twoRowExponentWord_eval ζ T j).trans
      (h.trans (c22RankTwentyW1_twoRowExponentWord_eval ζ T k).symm))
  intro r
  have hr := congrFun hw ((ZMod.finEquiv 11).symm r)
  simpa only [c22RankTwentyW1TwoRowExponentWord, (ZMod.finEquiv 11).apply_symm_apply r] using hr

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
