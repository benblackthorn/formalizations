/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Polynomial approximation of e^{ix} by a truncated Hermite expansion

`hermiteCoefficient v j` is the coefficient of `z^j` in `exp(ixz + vz²/2)`, a
polynomial in `x` of degree at most `j`, and `truncatedHermite v q` is `e^{-v/2}` times
the sum of these coefficients over `j < q`. At `z = 1` the series sums to `e^{v/2}e^{ix}`.
Bessel's inequality on the circle `|z| = √ρ` bounds the weighted sum of squared
coefficients. This controls the truncation error at each `x`. The subgaussian hypothesis
then gives the basic mean-square bound of Lemma 2.2 (`mgf_character_approximation_mean_square`).
The file also proves the numerical bound at `ρ = 2` and `q = d + 1` that the proof of
Proposition 2.3 uses.
-/

public section

noncomputable section
open MeasureTheory Filter
open scoped BigOperators InnerProductSpace Topology

namespace HadamardCount.LatticePoints

/-- Coefficient of `z^j` in `exp(vz²/2)`. -/
@[expose]
def quadraticCoefficient (v : ℝ) (j : ℕ) : ℂ :=
  if j % 2 = 0 then ((v / 2 : ℝ) : ℂ) ^ (j / 2) / (j / 2).factorial else 0

/-- Coefficient of `z^j` in `exp(ixz + vz²/2)`, as a polynomial in `x`. -/
@[expose]
def hermiteCoefficient (v : ℝ) (j : ℕ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (j + 1),
    Polynomial.C (quadraticCoefficient v (j - k) * Complex.I ^ k / k.factorial) *
      Polynomial.X ^ k

/-- `e^{-v/2}` times the sum of `hermiteCoefficient v j` over `j < q`: the polynomial
`P_{v,ℓ}` of Lemma 2.2 with `ℓ = q`. It depends only on `v` and `q`. -/
@[expose]
def truncatedHermite (v : ℝ) (q : ℕ) : Polynomial ℂ :=
  Polynomial.C (Real.exp (-v / 2) : ℂ) * ∑ j ∈ Finset.range q, hermiteCoefficient v j

theorem hermiteCoefficient_natDegree_le (v : ℝ) (j : ℕ) :
    (hermiteCoefficient v j).natDegree ≤ j := by
  unfold hermiteCoefficient
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro k hk
  apply Polynomial.natDegree_mul_le.trans
  simpa only [Polynomial.natDegree_C, Polynomial.natDegree_X_pow, zero_add] using
    Nat.le_of_lt_succ (Finset.mem_range.mp hk)

theorem truncatedHermite_natDegree_le (v : ℝ) (q : ℕ) :
    (truncatedHermite v q).natDegree ≤ q - 1 := by
  unfold truncatedHermite
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_C, zero_add]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  exact (hermiteCoefficient_natDegree_le v j).trans (by
    have := Finset.mem_range.mp hj
    omega)

private def hermiteExp (v x : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((x : ℂ) * Complex.I * z + ((v / 2 : ℝ) : ℂ) * z ^ 2)

private theorem hasSum_double {A : Type*} [AddCommMonoid A] [TopologicalSpace A]
    {f : ℕ → A} {a : A} (h : HasSum f a) :
    HasSum (fun j : ℕ => if j % 2 = 0 then f (j / 2) else 0) a := by
  let g (k : ℕ) := 2 * k
  let F (j : ℕ) := if j % 2 = 0 then f (j / 2) else 0
  have hg : Function.Injective g := by
    intro i j h'
    dsimp [g] at h'
    omega
  have hzero (j : ℕ) (hj : j ∉ Set.range g) : F j = 0 := by
    apply ite_eq_right
    intro he
    apply hj
    exact ⟨j / 2, by dsimp [g]; omega⟩
  have hcomp : F ∘ g = f := by
    funext j
    simp [F, g]
  exact (hg.hasSum_iff hzero).mp (hcomp.symm ▸ h)

private theorem summable_norm_expSeries (w : ℂ) :
    Summable (fun j : ℕ => ‖w ^ j / (j.factorial : ℂ)‖) := by
  simpa only [div_eq_mul_inv, smul_eq_mul, mul_comm] using
    (NormedSpace.norm_expSeries_summable' (𝕂 := ℂ) w)

private theorem hermiteCoefficient_eval_mul_pow (v x : ℝ) (z : ℂ) (j : ℕ) :
    (hermiteCoefficient v j).eval (x : ℂ) * z ^ j =
      ∑ k ∈ Finset.range (j + 1),
        (((x : ℂ) * Complex.I * z) ^ k / (k.factorial : ℂ)) *
          (if (j - k) % 2 = 0 then
            (((v / 2 : ℝ) : ℂ) * z ^ 2) ^ ((j - k) / 2) / (((j - k) / 2).factorial : ℂ)
          else 0) := by
  simp only [hermiteCoefficient, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  dsimp only [quadraticCoefficient]
  split <;> rename_i h
  · have he : 2 * ((j - k) / 2) = j - k := by omega
    have hz : z ^ j = z ^ k * z ^ (j - k) := by rw [← pow_add, Nat.add_sub_of_le hk']
    have hz2 : (z ^ 2) ^ ((j - k) / 2) = z ^ (j - k) := by rw [← pow_mul, he]
    simp only [mul_pow, hz2]
    rw [hz]
    ring
  · simp only [zero_mul, zero_div, mul_zero]

private theorem hasSum_hermiteExp (v x : ℝ) (z : ℂ) :
    HasSum (fun j : ℕ => (hermiteCoefficient v j).eval (x : ℂ) * z ^ j)
      (hermiteExp v x z) ∧
    Summable (fun j : ℕ => ‖(hermiteCoefficient v j).eval (x : ℂ) * z ^ j‖) := by
  let a := (x : ℂ) * Complex.I * z
  let b := ((v / 2 : ℝ) : ℂ) * z ^ 2
  let f (j : ℕ) := a ^ j / (j.factorial : ℂ)
  let g (j : ℕ) := if j % 2 = 0 then b ^ (j / 2) / ((j / 2).factorial : ℂ) else 0
  have hf : HasSum f (Complex.exp a) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp a
  have hb : HasSum (fun j : ℕ => b ^ j / (j.factorial : ℂ)) (Complex.exp b) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact NormedSpace.expSeries_div_hasSum_exp b
  have hg : HasSum g (Complex.exp b) := by
    unfold g
    exact hasSum_double (f := fun j : ℕ => b ^ j / (j.factorial : ℂ)) hb
  have hfn : Summable (fun j => ‖f j‖) := summable_norm_expSeries a
  have hgn : Summable (fun j => ‖g j‖) := by
    simpa only [g, apply_ite, norm_zero] using
      (hasSum_double (f := fun j : ℕ => ‖b ^ j / (j.factorial : ℂ)‖)
        (summable_norm_expSeries b).hasSum).summable
  have hterm (j : ℕ) :
      (hermiteCoefficient v j).eval (x : ℂ) * z ^ j =
        ∑ k ∈ Finset.range (j + 1), f k * g (j - k) :=
    hermiteCoefficient_eval_mul_pow v x z j
  constructor
  · rw [hermiteExp]
    have h1 := hasSum_sum_range_mul_of_summable_norm hfn hgn
    rw [hf.tsum_eq, hg.tsum_eq, ← Complex.exp_add] at h1
    simpa only [← hterm] using h1
  · have h2 := summable_norm_sum_mul_range_of_summable_norm hfn hgn
    simpa only [← hterm] using h2

private abbrev UnitCircle := AddCircle (1 : ℝ)

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private abbrev circleHaar : Measure UnitCircle := AddCircle.haarAddCircle

private def circleArgument (r : ℝ) : C(UnitCircle, ℂ) :=
  (r : ℂ) • fourier 1

private def hermiteCircleSum (v x r : ℝ) : C(UnitCircle, ℂ) :=
  ⟨fun t => hermiteExp v x (circleArgument r t), by unfold hermiteExp; fun_prop⟩

private theorem norm_circleArgument (r : ℝ) (hr : 0 ≤ r) (t : UnitCircle) :
    ‖circleArgument r t‖ = r := by
  change ‖(r : ℂ) * fourier 1 t‖ = r
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr]
  rw [fourier_apply, Circle.norm_coe, mul_one]

private theorem fourier_nat_pow (t : UnitCircle) (j : ℕ) :
    (fourier 1 t) ^ j = fourier (j : ℤ) t := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ, ih, Nat.cast_succ, fourier_add]

/-- On the circle of radius `r`, the power series of `exp(ixz + vz²/2)` is the Fourier
series of `hermiteCircleSum v x r`, and it converges to that function uniformly. -/
private theorem hasSum_hermiteCircleSum (v x r : ℝ) :
    HasSum (fun j : ℕ => ((hermiteCoefficient v j).eval (x : ℂ) * (r : ℂ) ^ j) •
        (fourier (j : ℤ) : C(UnitCircle, ℂ))) (hermiteCircleSum v x r) := by
  let d (j : ℕ) := (hermiteCoefficient v j).eval (x : ℂ) * (r : ℂ) ^ j
  let u (j : ℕ) := d j • (fourier (j : ℤ) : C(UnitCircle, ℂ))
  have hnorm : Summable (fun j => ‖u j‖) := by
    simpa only [u, norm_smul, fourier_norm, mul_one] using (hasSum_hermiteExp v x (r : ℂ)).2
  have hu := hnorm.of_norm.hasSum
  have hsum : ∑' j, u j = hermiteCircleSum v x r := by
    apply ContinuousMap.ext
    intro t
    have h := (ContinuousMap.evalCLM ℂ t).hasSum hu
    have he : ∀ j, (ContinuousMap.evalCLM ℂ t) (u j) =
        (hermiteCoefficient v j).eval (x : ℂ) * (circleArgument r t) ^ j := by
      intro j
      change d j * fourier (j : ℤ) t =
        (hermiteCoefficient v j).eval (x : ℂ) * ((r : ℂ) * fourier 1 t) ^ j
      rw [mul_pow, fourier_nat_pow, ← mul_assoc]
    simp_rw [he] at h
    exact h.unique (hasSum_hermiteExp v x (circleArgument r t)).1
  exact hsum ▸ hu

private def circleLp (f : C(UnitCircle, ℂ)) : Lp ℂ 2 circleHaar :=
  ContinuousMap.toLp 2 circleHaar ℂ f

/-- By Bessel's inequality, each partial sum of `r^{2j} |c_j(x)|²` is at most the mean of
`|exp(ixz + vz²/2)|²` over the circle `|z| = r`. -/
private theorem hermiteCoefficient_square_sum (v x r : ℝ) (hr : 0 ≤ r) (m : ℕ) :
    (∑ j ∈ Finset.range m, r ^ (2 * j) * ‖(hermiteCoefficient v j).eval (x : ℂ)‖ ^ 2) ≤
      ∫ t : UnitCircle, ‖hermiteCircleSum v x r t‖ ^ 2 ∂circleHaar := by
  let d (j : ℕ) := (hermiteCoefficient v j).eval (x : ℂ) * (r : ℂ) ^ j
  let u (j : ℕ) := @fourierLp 1 _ 2 _ (j : ℤ)
  let f := circleLp (hermiteCircleSum v x r)
  have horth : Orthonormal ℂ u :=
    (@orthonormal_fourier 1 _).comp (fun j : ℕ => (j : ℤ)) (by
      intro i j hij
      exact Int.ofNat.inj hij)
  have hsum : HasSum (fun j : ℕ => d j • u j) f := by
    simpa only [map_smul, f, circleLp, u, d, fourierLp, circleHaar] using
      (ContinuousMap.toLp (E := ℂ) 2 circleHaar ℂ).hasSum (hasSum_hermiteCircleSum v x r)
  have hc (j : ℕ) : ⟪u j, f⟫_ℂ = d j := by
    have h := (innerSL ℂ (u j)).hasSum hsum
    have he : HasSum (fun i : ℕ => (innerSL ℂ (u j)) (d i • u i)) (d j) := by
      have hj : (innerSL ℂ (u j)) (d j • u j) = d j := by
        rw [innerSL_apply_apply, inner_smul_right, orthonormal_iff_ite.mp horth,
          ite_eq_left rfl, mul_one]
      rw [← hj]
      refine hasSum_single j (fun i hi => ?_)
      rw [innerSL_apply_apply, inner_smul_right, horth.inner_eq_zero (Ne.symm hi), mul_zero]
    exact h.unique he
  have hnorm : ‖f‖ ^ 2 = ∫ t, ‖hermiteCircleSum v x r t‖ ^ 2 ∂circleHaar := by
    calc
      _ = RCLike.re ⟪f, f⟫_ℂ := norm_sq_eq_re_inner (𝕜 := ℂ) f
      _ = ∫ t, RCLike.re ⟪f t, f t⟫_ℂ ∂circleHaar := by
        rw [MeasureTheory.L2.inner_def, integral_re (L2.integrable_inner (𝕜 := ℂ) f f)]
      _ = _ := by
        apply integral_congr_ae
        filter_upwards
          [ContinuousMap.coeFn_toLp (𝕜 := ℂ) (p := 2) circleHaar
            (hermiteCircleSum v x r)] with t ht
        change f t = _ at ht
        rw [ht]
        exact (norm_sq_eq_re_inner (𝕜 := ℂ) _).symm
  have H := horth.sum_inner_products_le (x := f) (s := Finset.range m)
  rw [hnorm] at H
  simp_rw [hc, d, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr] at H
  convert H using 1
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_pow, ← pow_mul, Nat.mul_comm j 2, mul_comm]

private theorem hermiteTail_pointwise (v x ρ : ℝ) (hρ : 1 < ρ) (q : ℕ) :
    ‖hermiteExp v x 1 - ∑ j ∈ Finset.range q,
      (hermiteCoefficient v j).eval (x : ℂ)‖ ^ 2 ≤
      ρ⁻¹ ^ q / (1 - ρ⁻¹) *
        (∫ t : UnitCircle, ‖hermiteCircleSum v x (Real.sqrt ρ) t‖ ^ 2 ∂circleHaar) := by
  let c (j : ℕ) := (hermiteCoefficient v j).eval (x : ℂ)
  let r := Real.sqrt ρ
  let a (j : ℕ) := r⁻¹ ^ (j + q)
  let b (j : ℕ) := r ^ (j + q) * ‖c (j + q)‖
  let mass := ∫ t : UnitCircle, ‖hermiteCircleSum v x r t‖ ^ 2 ∂circleHaar
  have hpos : 0 < ρ := lt_trans zero_lt_one hρ
  have hr : 0 < r := Real.sqrt_pos.2 hpos
  have hr2 : r ^ 2 = ρ := Real.sq_sqrt hpos.le
  have hAi (j : ℕ) : a j ^ 2 = ρ⁻¹ ^ (j + q) := by
    dsimp only [a]
    rw [← pow_mul, Nat.mul_comm (j + q) 2, pow_mul, inv_pow, hr2]
  have hBi (j : ℕ) : b j ^ 2 = r ^ (2 * (j + q)) * ‖c (j + q)‖ ^ 2 := by
    dsimp only [b]
    rw [mul_pow, ← pow_mul, Nat.mul_comm (j + q) 2]
  have hAB (j : ℕ) : a j * b j = ‖c (j + q)‖ := by
    dsimp only [a, b]
    rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hr.ne'), one_mul]
  have hi0 : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hpos.le
  have hi1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
  have hgeom : HasSum (fun j : ℕ => ρ⁻¹ ^ (j + q)) (ρ⁻¹ ^ q / (1 - ρ⁻¹)) := by
    simpa only [pow_add, div_eq_inv_mul] using
      (hasSum_geometric_of_lt_one hi0 hi1).mul_right (ρ⁻¹ ^ q)
  have hA (m : ℕ) : (∑ j ∈ Finset.range m, a j ^ 2) ≤ ρ⁻¹ ^ q / (1 - ρ⁻¹) := by
    simp_rw [hAi]
    rw [← hgeom.tsum_eq]
    exact hgeom.summable.sum_le_tsum _ (fun j _ => pow_nonneg hi0 _)
  have hB (m : ℕ) : (∑ j ∈ Finset.range m, b j ^ 2) ≤ mass := by
    simp_rw [hBi]
    refine le_trans ?_ (hermiteCoefficient_square_sum v x r hr.le (q + m))
    rw [Finset.sum_range_add]
    simp_rw [Nat.add_comm q]
    exact le_add_of_nonneg_left (Finset.sum_nonneg fun j _ => by positivity)
  have hpartial (m : ℕ) : ‖∑ j ∈ Finset.range m, c (j + q)‖ ^ 2 ≤
      ρ⁻¹ ^ q / (1 - ρ⁻¹) * mass := by
    calc
      _ ≤ (∑ j ∈ Finset.range m, ‖c (j + q)‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ = (∑ j ∈ Finset.range m, a j * b j) ^ 2 := by simp only [hAB]
      _ ≤ (∑ j ∈ Finset.range m, a j ^ 2) * ∑ j ∈ Finset.range m, b j ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ a b
      _ ≤ _ := mul_le_mul (hA m) (hB m) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (div_nonneg (pow_nonneg hi0 _) (sub_nonneg.mpr hi1.le))
  have hs : HasSum c (hermiteExp v x 1) := by
    simpa only [c, one_pow, mul_one] using (hasSum_hermiteExp v x 1).1
  have ht := ((hasSum_nat_add_iff' q).mpr hs).tendsto_sum_nat
  exact le_of_tendsto' (ht.norm.pow 2) hpartial

private theorem truncatedHermite_error_pointwise (v x ρ : ℝ) (hρ : 1 < ρ) (q : ℕ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) -
      (truncatedHermite v q).eval (x : ℂ)‖ ^ 2 ≤
      (Real.exp (-v) * (ρ⁻¹ ^ q / (1 - ρ⁻¹))) *
        (∫ t : UnitCircle, ‖hermiteCircleSum v x (Real.sqrt ρ) t‖ ^ 2 ∂circleHaar) := by
  let a : ℂ := (Real.exp (-v/2) : ℝ)
  have hF : a * hermiteExp v x 1 = Complex.exp ((x : ℂ) * Complex.I) := by
    rw [show a = Complex.exp (((-v/2 : ℝ):ℂ)) by
      dsimp only [a]; exact Complex.ofReal_exp _]
    rw [hermiteExp, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hC : ‖a‖ ^ 2 = Real.exp (-v) := by
    dsimp only [a]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [← hF]
  simp only [truncatedHermite, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_finsetSum]
  change ‖a * _ - a * _‖ ^ 2 ≤ _
  rw [← mul_sub, norm_mul, mul_pow, hC, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hermiteTail_pointwise v x ρ hρ q) (Real.exp_nonneg _)

private theorem hermiteExp_norm_sq (v x : ℝ) (z : ℂ) :
    ‖hermiteExp v x z‖ ^ 2 =
      Real.exp (v * (z.re ^ 2 - z.im ^ 2)) * Real.exp ((-2*z.im) * x) := by
  rw [hermiteExp, Complex.norm_exp, pow_two, ← Real.exp_add, ← Real.exp_add]
  congr 1
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, pow_two]
  ring

section MeanSquare

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem hermiteCircleSum_mass_bound (μ : Measure Ω) [IsFiniteMeasure μ]
    (X : Ω → ℝ) (hX : Measurable X) (v : ℝ) (hv : 0 < v)
    (hmgf : ∀ u : ℝ, Integrable (fun ω => Real.exp (u * X ω)) μ ∧
      (∫ ω, Real.exp (u * X ω) ∂μ) ≤ Real.exp (v*u^2/2))
    (ρ : ℝ) (hρ : 1 < ρ) :
    Integrable (fun ω => ∫ t : UnitCircle, ‖hermiteCircleSum v (X ω) (Real.sqrt ρ) t‖ ^ 2
        ∂circleHaar) μ ∧
      (∫ ω, ∫ t : UnitCircle,
        ‖hermiteCircleSum v (X ω) (Real.sqrt ρ) t‖ ^ 2 ∂circleHaar ∂μ)
        ≤ Real.exp (v*ρ) := by
  let r := Real.sqrt ρ
  let z (t : UnitCircle) := circleArgument r t
  let f (t : UnitCircle) (ω : Ω) := ‖hermiteCircleSum v (X ω) r t‖ ^ 2
  have hnorm (t : UnitCircle) : ‖z t‖ = r := norm_circleArgument _ (Real.sqrt_nonneg _) t
  have hnormsq (t : UnitCircle) : (z t).re ^ 2 + (z t).im ^ 2 = ρ := by
    rw [show (z t).re ^ 2 + (z t).im ^ 2 = Complex.normSq (z t) by
      rw [Complex.normSq_apply, pow_two, pow_two],
      Complex.normSq_eq_norm_sq, hnorm, Real.sq_sqrt]
    exact le_trans zero_le_one hρ.le
  have hf (t : UnitCircle) (ω : Ω) :
      f t ω = Real.exp (v * ((z t).re^2 - (z t).im^2)) * Real.exp ((-2*(z t).im) * X ω) :=
    hermiteExp_norm_sq _ _ _
  have hf_int : Integrable (Function.uncurry f) (circleHaar.prod μ) := by
    let m (ω : Ω) := Real.exp (v*ρ) * (Real.exp ((2*r)*X ω) + Real.exp ((-2*r)*X ω))
    have hm : Integrable m μ :=
      ((hmgf (2*r)).1.add (hmgf (-2*r)).1).const_mul _
    have hZm : Measurable z := (circleArgument r).continuous.measurable
    refine (hm.comp_snd circleHaar).mono' ?_ (Filter.Eventually.of_forall ?_)
    · suffices Measurable (Function.uncurry f) from this.aestronglyMeasurable
      change Measurable (fun p : UnitCircle × Ω =>
        ‖Complex.exp ((X p.2 : ℂ) * Complex.I * z p.1 +
          ((v/2 : ℝ):ℂ) * (z p.1)^2)‖ ^ 2)
      fun_prop
    · rintro ⟨t, ω⟩
      change ‖f t ω‖ ≤ m ω
      have hnneg : 0 ≤ f t ω := sq_nonneg _
      rw [Real.norm_of_nonneg hnneg, hf]
      apply mul_le_mul _ _ (Real.exp_nonneg _) (Real.exp_nonneg _)
      · apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left _ hv.le
        nlinarith [hnormsq t, sq_nonneg (z t).im]
      · have him : |(z t).im| ≤ r := (Complex.abs_im_le_norm _).trans_eq (hnorm t)
        have hact :
            (-2 * (z t).im) * X ω ≤ (2*r)*|X ω| := by
          calc
            _ ≤ |(-2 * (z t).im) * X ω| := le_abs_self _
            _ = (2 * |(z t).im|) * |X ω| := by rw [abs_mul, abs_mul]; norm_num
            _ ≤ _ := by gcongr
        apply (Real.exp_le_exp.mpr hact).trans
        rcases le_total 0 (X ω) with h|h
        · rw [abs_of_nonneg h]
          exact le_add_of_nonneg_right (Real.exp_nonneg _)
        · rw [show (2*r)*|X ω| = (-2*r)*X ω by rw [abs_of_nonpos h]; ring]
          exact le_add_of_nonneg_left (Real.exp_nonneg _)
  refine ⟨hf_int.swap.integral_prod_left, ?_⟩
  change (∫ ω, ∫ t, f t ω ∂circleHaar ∂μ) ≤ _
  rw [← integral_integral_swap hf_int]
  calc
    _ ≤ ∫ _ : UnitCircle, Real.exp (v*ρ) ∂circleHaar := by
      refine integral_mono hf_int.integral_prod_left (integrable_const _) ?_
      intro t
      simp_rw [hf]
      rw [integral_const_mul]
      calc
        _ ≤ Real.exp (v * ((z t).re^2 - (z t).im^2)) * Real.exp (v*(-2*(z t).im)^2/2) :=
          mul_le_mul_of_nonneg_left (hmgf _).2 (Real.exp_nonneg _)
        _ = _ := by
          rw [← Real.exp_add]
          congr 1
          rw [← hnormsq t]
          ring
    _ = _ := by simp

/-- Let `μ` be a finite measure, `X` a measurable real function and `v > 0`. Suppose
`e^{uX}` is integrable and `∫ e^{uX} dμ ≤ e^{vu²/2}` for each real `u`.
The squared error `|e^{iX} - truncatedHermite v q (X)|²` is integrable. For every `ρ > 1`,
its integral is at most `e^{v(ρ-1)} ρ^{-q} / (1 - ρ^{-1})`. -/
theorem mgf_character_approximation_mean_square
    (μ : Measure Ω) [IsFiniteMeasure μ] (X : Ω → ℝ) (hX : Measurable X)
    (v : ℝ) (hv : 0 < v)
    (hmgf : ∀ u : ℝ, Integrable (fun ω => Real.exp (u * X ω)) μ ∧
      (∫ ω, Real.exp (u * X ω) ∂μ) ≤ Real.exp (v*u^2/2))
    (q : ℕ) (ρ : ℝ) (hρ : 1 < ρ) :
    Integrable (fun ω => ‖Complex.exp ((X ω : ℂ) * Complex.I) -
      (truncatedHermite v q).eval (X ω : ℂ)‖ ^ 2) μ ∧
      (∫ ω, ‖Complex.exp ((X ω : ℂ) * Complex.I) -
        (truncatedHermite v q).eval (X ω : ℂ)‖ ^ 2 ∂μ) ≤
        Real.exp (v * (ρ - 1)) * ρ⁻¹ ^ q / (1 - ρ⁻¹) := by
  let g := Real.exp (-v) * (ρ⁻¹ ^ q / (1 - ρ⁻¹))
  have hg : 0 ≤ g := by
    apply mul_nonneg (Real.exp_nonneg _)
    have hp : 0 < ρ := zero_lt_one.trans hρ
    exact div_nonneg (pow_nonneg (inv_nonneg.mpr hp.le) _)
      (sub_nonneg.mpr (inv_lt_one_of_one_lt₀ hρ).le)
  obtain ⟨hint, hbound⟩ := hermiteCircleSum_mass_bound μ X hX v hv hmgf ρ hρ
  have hXcomplex : Measurable (fun ω => (X ω : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp hX
  have hp : Continuous ((truncatedHermite v q).eval : ℂ → ℂ) :=
    Polynomial.continuous _
  have hm : Measurable (fun ω => ‖Complex.exp ((X ω : ℂ) * Complex.I) -
      (truncatedHermite v q).eval (X ω : ℂ)‖^2) := by fun_prop
  have hi : Integrable (fun ω => ‖Complex.exp ((X ω : ℂ) * Complex.I) -
      (truncatedHermite v q).eval (X ω : ℂ)‖^2) μ :=
    (hint.const_mul g).mono_nonneg hm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall fun ω => truncatedHermite_error_pointwise v (X ω) ρ hρ q)
  refine ⟨hi, ?_⟩
  calc
    _ ≤ ∫ ω, g * (∫ t : UnitCircle,
      ‖hermiteCircleSum v (X ω) (Real.sqrt ρ) t‖^2 ∂circleHaar) ∂μ :=
      integral_mono hi (hint.const_mul g) (fun ω =>
        truncatedHermite_error_pointwise v (X ω) ρ hρ q)
    _ ≤ g * Real.exp (v*ρ) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hbound hg
    _ = _ := by
      dsimp only [g]
      rw [show Real.exp (v*(ρ-1)) = Real.exp (-v) * Real.exp (v*ρ) by
        rw [← Real.exp_add]; congr 1; ring]
      ring

/-- The numerical step of the proof of Proposition 2.3: for `v ≥ 2` and `d ≥ 2v`, the
bound of Lemma 2.2 at `ρ = 2` and `q = d + 1` is at most `1/2`. -/
theorem character_approximation_half (v : ℝ) (d : ℕ) (hv : 2 ≤ v) (hd : 2*v ≤ (d:ℝ)) :
    Real.exp (v*((2:ℝ)-1))*((2:ℝ)⁻¹)^(d+1)/(1-(2:ℝ)⁻¹) ≤ 1/2 := by
  have h4 : 4 ≤ d := by exact_mod_cast (show (4 : ℝ) ≤ d by linarith)
  have hx : Real.exp (1/2) ^ 2 = Real.exp 1 := by
    rw [pow_two, ← Real.exp_add]
    norm_num
  have he : Real.exp (1/2) ≤ 5/3 := by
    by_contra! h
    have hs := pow_lt_pow_left₀ h (by norm_num : (0:ℝ) ≤ 5/3) (by decide : 2 ≠ 0)
    rw [hx] at hs
    linarith [Real.exp_one_lt_d9]
  calc
    _ = Real.exp v * ((2:ℝ)⁻¹)^d := by norm_num [pow_succ]; ring
    _ ≤ Real.exp ((d:ℝ)/2) * ((2:ℝ)⁻¹)^d := by
      exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    _ = (Real.exp (1/2) / 2)^d := by
      rw [div_eq_mul_inv (Real.exp (1/2)), mul_pow, ← Real.exp_nat_mul]
      rw [show ((d:ℝ)/2) = (d:ℝ)*(1/2) by ring]
    _ ≤ (5/6 : ℝ)^d := pow_le_pow_left₀ (by positivity) (by linarith) _
    _ ≤ (5/6 : ℝ)^4 := pow_le_pow_of_le_one (by norm_num) (by norm_num) h4
    _ ≤ 1/2 := by norm_num

end MeanSquare

end HadamardCount.LatticePoints
