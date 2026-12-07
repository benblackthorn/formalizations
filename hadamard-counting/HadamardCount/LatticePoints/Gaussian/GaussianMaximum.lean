/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.LatticePoints.Gaussian.GaussianConvergence
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# The Gaussian mass of a translate is largest at the lattice

`G = basisGaussianMass T a` is periodic modulo the lattice. For positive precision `a`,
it is bounded and satisfies `G(x) ≤ G(0)`.
For `u = G/G(0)`, the translate comparison at `x = y` gives `u(x)^4 ≤ u(2x)`, so the
supremum `m` of `u` satisfies `m ≤ m^{1/4}`, hence `m ≤ 1`.
-/

public section

noncomputable section
open Set
open scoped ENNReal InnerProductSpace
namespace HadamardCount.LatticePoints

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
variable (T : (Fin n → ℝ) ≃L[ℝ] E) (a : ℝ)

theorem basisGaussianMass_periodic (x : E) (k : Fin n → ℤ) :
    basisGaussianMass T a (basisIntegerMap T k + x) = basisGaussianMass T a x := by
  unfold basisGaussianMass
  have h := (Equiv.addRight k).tsum_eq (fun z => Real.exp (-a*‖basisIntegerMap T z+x‖^2))
  change (∑' z, Real.exp (-a*‖basisIntegerMap T (z+k)+x‖^2)) = _ at h
  simpa only [map_add, add_assoc] using h

/-- For positive precision `a`, the Gaussian mass of a translate is bounded in `x`.
Periodicity reduces the bound to points with coordinates in `[0, 1)`. -/
theorem basisGaussianMass_bounded (ha : 0 < a) :
    ∃ C : ℝ, ∀ x, basisGaussianMass T a x ≤ C := by
  let M := ‖(T : (Fin n → ℝ) →L[ℝ] E)‖
  refine ⟨Real.exp (a*M^2) * basisGaussianMass T (a/2) 0, ?_⟩
  intro x
  let k : Fin n → ℤ := fun i => ⌊T.symm x i⌋
  let r : Fin n → ℝ := fun i => Int.fract (T.symm x i)
  have hnormr : ‖r‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => by
    change |Int.fract _| ≤ 1
    rw [abs_of_nonneg (Int.fract_nonneg _)]
    exact (Int.fract_lt_one _).le)
  have hxy : basisIntegerMap T k + T r = x := by
    calc
      _ = T ((fun i => (k i : ℝ)) + r) := (T.map_add _ _).symm
      _ = T (T.symm x) := by
        congr 1
        funext i
        change (⌊T.symm x i⌋ : ℝ) + (T.symm x i - (⌊T.symm x i⌋ : ℝ)) = T.symm x i
        ring
      _ = x := T.apply_symm_apply x
  have hr : ‖T r‖ ≤ M := ((T : (Fin n → ℝ) →L[ℝ] E).le_opNorm r).trans
    ((mul_le_mul_of_nonneg_left hnormr (norm_nonneg _)).trans_eq (mul_one _))
  rw [← hxy, basisGaussianMass_periodic]
  have hM : 0 ≤ M := norm_nonneg _
  have hmajor (z) : Real.exp (-a*‖basisIntegerMap T z+T r‖^2) ≤
      Real.exp (a*M^2) * Real.exp (-(a/2)*‖basisIntegerMap T z+0‖^2) := by
    rw [← Real.exp_add, add_zero]
    apply Real.exp_le_exp.mpr
    let p := basisIntegerMap T z
    let q := ‖p+T r‖
    have ht := norm_sub_le (p+T r) (T r)
    rw [add_sub_cancel_right] at ht
    have hsq : ‖p‖^2 ≤ (q+M)^2 := by
      apply pow_le_pow_left₀ (norm_nonneg _)
      exact ht.trans (add_le_add (le_refl q) hr)
    have haux : ‖p‖^2 ≤ 2*q^2+2*M^2 := by nlinarith [sq_nonneg (q-M)]
    change -a*q^2 ≤ a*M^2 + -(a/2)*‖p‖^2
    nlinarith [mul_le_mul_of_nonneg_left haux ha.le]
  unfold basisGaussianMass
  rw [← tsum_mul_left]
  exact (summable_basis_gaussian T a ha (T r)).tsum_le_tsum hmajor
    ((summable_basis_gaussian T (a/2) (by positivity) 0).mul_left _)

/-- For positive precision `a`, the Gaussian mass is largest for the lattice itself,
so `G(x) ≤ G(0)`. The proof applies the translate comparison at `x = y`. -/
theorem basisGaussianMass_le_center (ha : 0 < a) (x : E) : basisGaussianMass T a x ≤
    basisGaussianMass T a 0 := by
  let d := basisGaussianMass T a 0
  have hd : 0 < d := basisGaussianMass_pos T a ha 0
  let u := fun y => basisGaussianMass T a y / d
  have h4 (y : E) : u y ^ 4 ≤ u (y+y) := by
    have h := gaussian_translate_comparison_basis_sq T a ha y y
    rw [sub_self] at h
    simp only [← basisGaussianMass_eq_toReal T a ha] at h
    change (basisGaussianMass T a y * basisGaussianMass T a y)^2 ≤
      d^2 * (basisGaussianMass T a (y+y)*d) at h
    dsimp only [u]
    rw [div_pow]
    apply (div_le_div_iff₀ (pow_pos hd _) hd).mpr
    nlinarith [mul_le_mul_of_nonneg_right h hd.le]
  obtain ⟨C,hC⟩ := basisGaussianMass_bounded T a ha
  have hb : BddAbove (range u) :=
    ⟨C/d, fun _ ⟨y,hy⟩ => hy ▸ div_le_div_of_nonneg_right (hC y) hd.le⟩
  let m := sSup (range u)
  have hu (y:E) : u y ≤ m := le_csSup hb ⟨y, rfl⟩
  have hm : m ≤ Real.sqrt (Real.sqrt m) := by
    apply csSup_le (range_nonempty u)
    rintro _ ⟨y,rfl⟩
    apply Real.le_sqrt_of_sq_le
    apply Real.le_sqrt_of_sq_le
    calc (u y ^ 2) ^ 2 = u y ^ 4 := by ring
      _ ≤ u (y + y) := h4 y
      _ ≤ m := hu (y + y)
  have hm1 : m ≤ 1 := by
    by_contra! hn
    have hs : Real.sqrt m < m :=
      (Real.sqrt_lt' (by linarith)).mpr (by
        nlinarith [mul_pos (sub_pos.mpr hn) (by linarith : 0<m)])
    have hss := Real.sqrt_lt_sqrt (Real.sqrt_nonneg m) hs
    linarith
  have hx := (hu x).trans hm1
  exact (div_le_one hd).mp hx

end HadamardCount.LatticePoints
