/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Counting.SingleScale.SingleScaleRates
import HadamardCount.Counting.PaddedRows
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The trace-cap bound from square matrices

The rates of Theorem 3.3 change by at most a constant factor when the order is
multiplied by a fixed `c` (`dilation_loglog`). Padding with zeros keeps the trace, so
the trace-cap bound for square matrices with `tr G ≤ n²` gives the first bound of
Theorem 3.3 (`full_trace_of_square`).
-/

public section

namespace HadamardCount.Counting

/-- For a fixed `c ≥ 1`, both rates of Theorem 3.3 at order `c n` are at most a constant
`D` times the rates at order `n`, for every `n ≥ 2`. -/
theorem dilation_loglog (c : ℕ) (hc : 1 ≤ c) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, 2≤n →
      singleScaleRate (c*n) ≤ D*singleScaleRate n ∧
      singleScaleTraceCapRate (c*n) ≤ D*singleScaleTraceCapRate n := by
  let a := Real.log (Real.log 3)
  let B := 1+Real.log (c:ℝ)/a
  have ha : 0<a := Real.log_pos log_three_gt_one
  have hcr : (1:ℝ)≤c := by exact_mod_cast hc
  have hcp : (0:ℝ)<c := lt_of_lt_of_le zero_lt_one hcr
  have hlc : 0≤Real.log (c:ℝ) := Real.log_nonneg hcr
  have hB : 1≤B := by dsimp [B]; linarith [div_nonneg hlc ha.le]
  have hB' : 0<B := zero_lt_one.trans_le hB
  refine ⟨(c:ℝ)^2*B^2, mul_pos (sq_pos_of_pos hcp) (sq_pos_of_pos hB'), ?_⟩
  intro n _hn
  let L := Real.log (3+(n:ℝ))
  let M := Real.log (3+((c*n:ℕ):ℝ))
  let u := Real.log L
  let v := Real.log M
  have hn : (0:ℝ)≤n := Nat.cast_nonneg _
  have hL : Real.log 3 ≤ L := Real.log_le_log (by norm_num) (by linarith)
  have hL1 : 1<L := log_three_gt_one.trans_le hL
  have hLM : L ≤ M := by
    apply Real.log_le_log (by positivity)
    push_cast
    nlinarith [mul_nonneg (sub_nonneg.mpr hcr) hn]
  have hv0 : 0≤v := Real.log_nonneg (hL1.le.trans hLM)
  have hu : a≤u := Real.log_le_log (zero_lt_one.trans log_three_gt_one) hL
  have hu0 : 0≤u := ha.le.trans hu
  have hLM' : M ≤ Real.log (c:ℝ)+L := by
    rw [← Real.log_mul hcp.ne' (by positivity : (3+(n:ℝ))≠0)]
    apply Real.log_le_log (by positivity)
    push_cast
    nlinarith
  have hML : M ≤ (c:ℝ)*L := hLM'.trans (by
    nlinarith [Real.log_le_sub_one_of_pos hcp,
      mul_nonneg (sub_nonneg.mpr hcr) (sub_nonneg.mpr hL1.le)])
  have hv : v ≤ B*u := by
    have h1 := Real.log_le_log (zero_lt_one.trans_le (hL1.le.trans hLM)) hML
    rw [Real.log_mul hcp.ne' (zero_lt_one.trans hL1).ne'] at h1
    have h2 := mul_le_mul_of_nonneg_left hu (div_nonneg hlc ha.le)
    have h3 : (Real.log (c:ℝ)/a)*a = Real.log (c:ℝ) := div_mul_cancel₀ _ ha.ne'
    rw [h3] at h2
    change v ≤ (1+Real.log (c:ℝ)/a)*u
    change v ≤ Real.log (c:ℝ)+u at h1
    linarith [show (1+Real.log (c:ℝ)/a)*u = u+(Real.log (c:ℝ)/a)*u by ring]
  have hu1 : B*u ≤ B^2*u := mul_le_mul_of_nonneg_right
    (by nlinarith [mul_nonneg hB'.le (sub_nonneg.mpr hB)]) hu0
  have hv2 : v^2 ≤ B^2*u^2 := by simpa [mul_pow] using pow_le_pow_left₀ hv0 hv 2
  have hsq : (((c*n:ℕ):ℝ))^2 = (c:ℝ)^2*(n:ℝ)^2 := by push_cast; ring
  have scale (x y : ℝ) (hx : 0≤x) (h : x≤B^2*y) :
      (((c*n:ℕ):ℝ))^2*x/M ≤ ((c:ℝ)^2*B^2)*((n:ℝ)^2*y/L) := by
    calc
      _ ≤ (((c*n:ℕ):ℝ))^2*x/L := div_le_div_of_nonneg_left (mul_nonneg (sq_nonneg _) hx)
          (zero_lt_one.trans hL1) hLM
      _ ≤ (((c*n:ℕ):ℝ))^2*(B^2*y)/L := by
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (sq_nonneg _))
          (zero_lt_one.trans hL1).le
      _ = _ := by rw [hsq]; ring
  exact ⟨scale v u hv0 (hv.trans hu1),scale (v^2) (u^2) (sq_nonneg _) hv2⟩

private theorem trace_padGram {N t : ℕ} (ht : t≤N) (G : ZMat t t) :
    Matrix.trace (Sharpness.padGram (n := N) G) = Matrix.trace G := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ht
  simp [Matrix.trace,Matrix.diag,Fin.sum_univ_add,Sharpness.padGram,Fin.castAdd,Fin.natAdd]

private theorem count_into_pad {n t : ℕ} (d : ℕ) (ht : t≤n) (G : ZMat t t) :
    realizationCount t n G ≤ realizationCount (n+d) (n+d) (Sharpness.padGram (n := n+d) G) := by
  have hi : padMatrix d '' realizations t n G ⊆
      realizations (n+d) (n+d) (Sharpness.padGram (n := n+d) G) := by
    rintro _ ⟨A,hA,rfl⟩
    exact (padMatrix_gram d A).trans (congrArg (Sharpness.padGram (n := n+d)) hA)
  calc
    _ = (padMatrix d '' realizations t n G).ncard :=
      (padMatrix_injective d ht).injOn.ncard_image.symm
    _ ≤ _ := Set.ncard_le_ncard hi (realizations_finite ..)

/-- The trace-cap bound for square matrices gives the first bound of Theorem 3.3. A `t × n`
realization pads with zeros to order `(⌈K⌉ + 1) n`; the trace stays at most
`K² n² ≤ ((⌈K⌉ + 1) n)²`. -/
theorem full_trace_of_square (H : SquareTraceCap) : SingleScaleTraceCapBound := by
  obtain ⟨C,hC,H⟩ := H
  intro K hK
  let q := Nat.ceil K
  let c := q+1
  have hc : 1≤c := by dsimp [c]; omega
  obtain ⟨D,hD,hd⟩ := dilation_loglog c hc
  refine ⟨C*D,mul_pos hC hD,?_⟩
  intro n t hn _ht ht G _hg hlo hup
  let d := q*n
  have he : n+d=c*n := by dsimp [c,d]; rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
  have hks : K ≤ (c:ℝ) := (Nat.le_ceil K).trans (by dsimp [c,q]; push_cast; linarith)
  have hr : ((n+d:ℕ):ℝ) = (c:ℝ)*(n:ℝ) := by exact_mod_cast he
  have htN : t≤n+d := by omega
  have hKN : K*(n:ℝ)≤((n+d:ℕ):ℝ) :=
    hr ▸ mul_le_mul_of_nonneg_right hks (Nat.cast_nonneg _)
  have hKN2 : K^2*(n:ℝ)^2 ≤ ((n+d:ℕ):ℝ)^2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (mul_nonneg (by linarith : 0≤K)
      (Nat.cast_nonneg n)) hKN 2
  have hu := H (n+d) (by omega) (Sharpness.padGram (n := n+d) G)
    (by simpa [trace_padGram htN] using hlo)
    (by simpa [trace_padGram htN] using hup.trans hKN2)
  calc
    logCount (realizationCount t n G) ≤ _ := logCount_mono (count_into_pad d ht G)
    _ ≤ _ := hu
    _ ≤ C*(D*singleScaleTraceCapRate n) := mul_le_mul_of_nonneg_left (he ▸ (hd n hn).2) hC.le
    _ = _ := by ring

end HadamardCount.Counting
