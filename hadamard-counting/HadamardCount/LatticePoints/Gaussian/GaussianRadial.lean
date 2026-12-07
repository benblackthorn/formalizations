/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.LatticePoints.Gaussian.GaussianConvergence
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The moment ratio of a lattice Gaussian

`basisMomentRatio T a v = e^{a‖v‖²} G(v)/G(0)`, with `G = basisGaussianMass T a`.
For `a > 0`, lattice symmetry gives `m(v)` as the mean of `cosh(2a⟨z, v⟩)` under
the weights `e^{-a‖z‖²}/G(0)`. Thus `m(v) ≥ 1 + 2a² X`, where `X` is the second moment
in direction `v` under these weights. The translate comparison at `x = y = v` gives
`m(v)^4 ≤ m(2v)`.
-/

public section

noncomputable section
open Set
open scoped InnerProductSpace BigOperators
namespace HadamardCount.LatticePoints
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
variable (T : (Fin n → ℝ) ≃L[ℝ] E) (a : ℝ)

private lemma two_exp_quadratic_of_nonneg (x : ℝ) (hx : 0 ≤ x) :
    1+x^2/2 ≤ (Real.exp x + Real.exp (-x))/2 := by
  let p := Real.exp (x/2)
  let m := Real.exp (-(x/2))
  have h1 : x ≤ p-m := by
    have hs := Real.self_le_sinh_iff.mpr (show 0 ≤ x/2 by positivity)
    rw [Real.sinh_eq] at hs
    change x/2 ≤ (p-m)/2 at hs
    linarith
  have hm : p*m=1 := by dsimp only [p,m]; rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  have hp2 : p^2=Real.exp x := by
    dsimp only [p]; rw [sq,←Real.exp_add]; congr 1; ring
  have hm2 : m^2=Real.exp (-x) := by
    dsimp only [m]; rw [sq,←Real.exp_add]; congr 1; ring
  nlinarith [pow_le_pow_left₀ hx h1 2]

private lemma two_exp_quadratic (x : ℝ) :
    1+x^2/2 ≤ (Real.exp x + Real.exp (-x))/2 := by
  rcases le_total 0 x with h | h
  · exact two_exp_quadratic_of_nonneg _ h
  · simpa only [neg_sq, neg_neg, add_comm] using
      two_exp_quadratic_of_nonneg (-x) (by linarith)

/-- The moment ratio `e^{a‖v‖²} G(v)/G(0)`, with `G = basisGaussianMass T a`. -/
@[expose]
def basisMomentRatio (v:E) : ℝ := Real.exp (a*‖v‖^2)*basisGaussianMass T a v/basisGaussianMass T a 0

theorem basisMomentRatio_pos (ha : 0<a) (v:E) : 0 < basisMomentRatio T a v :=
  div_pos (mul_pos (Real.exp_pos _) (basisGaussianMass_pos T a ha _))
    (basisGaussianMass_pos T a ha _)

theorem gaussian_weighted_square_summable (ha : 0<a) (v:E) :
    Summable (fun z =>
      Real.exp (-a*‖basisIntegerMap T z‖^2)*⟪basisIntegerMap T z,v⟫_ℝ^2) := by
  let C := (2/a)*‖v‖^2
  have H := (summable_basis_gaussian T (a/2) (by positivity) 0).mul_left C
  simp only [add_zero] at H
  refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) ?_ H
  intro z
  let p := basisIntegerMap T z
  have hp := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm p v) 2
  rw [sq_abs,mul_pow] at hp
  have hnorm : ‖p‖^2 ≤ (2/a)*Real.exp ((a/2)*‖p‖^2) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ha]
    linarith [Real.add_one_le_exp ((a/2)*‖p‖^2)]
  refine (mul_le_mul_of_nonneg_left (hp.trans (mul_le_mul_of_nonneg_right hnorm (sq_nonneg _)))
    (Real.exp_pos _).le).trans_eq ?_
  change Real.exp (-a*‖p‖^2)*((2/a*Real.exp (a/2*‖p‖^2))*‖v‖^2) =
    C*Real.exp (-(a/2)*‖p‖^2)
  calc _ = C*(Real.exp (-a*‖p‖^2)*Real.exp (a/2*‖p‖^2)) := by dsimp only [C]; ring
    _ = _ := by rw [←Real.exp_add]; congr 2; ring

private lemma tsum_add_mul_le_of_pointwise {ι : Type*}
    {w Q g gn : ι → ℝ} {c : ℝ}
    (hw : Summable w) (hQ : Summable Q) (hg : Summable g) (hgn : Summable gn)
    (hq : ∀ z, w z + c * Q z ≤ (g z + gn z) / 2)
    (hsum : (∑' z, gn z) = ∑' z, g z) :
    (∑' z, w z) + c * (∑' z, Q z) ≤ ∑' z, g z := by
  have h1 : Summable (fun z => w z + c * Q z) := hw.add (hQ.mul_left c)
  have h2 : Summable (fun z => (g z + gn z) / 2) := (hg.add hgn).div_const 2
  have hs : (∑' z, (w z + c * Q z)) ≤ ∑' z, (g z + gn z) / 2 :=
    h1.tsum_le_tsum hq h2
  rw [hw.tsum_add (hQ.mul_left c), tsum_mul_left, tsum_div_const, hg.tsum_add hgn, hsum] at hs
  linarith

/-- For `a > 0`, `m(v) ≥ 1 + 2a² X`, where `X = ∑_z e^{-a‖z‖²}⟨z, v⟩² / G(0)` is the
second moment in direction `v` under the normalized lattice Gaussian. -/
theorem basisMomentRatio_second_lower (ha : 0<a) (v:E) :
    1+2*a^2*(∑' z, Real.exp (-a*‖basisIntegerMap T z‖^2)*⟪basisIntegerMap T z,v⟫_ℝ^2) /
        basisGaussianMass T a 0 ≤ basisMomentRatio T a v := by
  let X := basisIntegerMap T
  let w z := Real.exp (-a*‖X z‖^2)
  let t z := -2*a*⟪X z,v⟫_ℝ
  let g z := w z*Real.exp (t z)
  let Q z := w z*⟪X z,v⟫_ℝ^2
  have hg z : g z = Real.exp (a*‖v‖^2)*Real.exp (-a*‖X z+v‖^2) := by
    dsimp only [g,w,t]; rw [←Real.exp_add,←Real.exp_add,norm_add_sq_real]; congr 1; ring
  have hgneg z : g (-z) = w z * Real.exp (-t z) := by
    simp only [g,w,t,map_neg,norm_neg,inner_neg_left]; congr 2; ring
  have hsW : Summable w := by simpa only [w,X,add_zero] using summable_basis_gaussian T a ha 0
  have hsQ : Summable Q := gaussian_weighted_square_summable T a ha v
  have hsG : Summable g :=
    ((summable_basis_gaussian T a ha v).mul_left _).congr (fun z => (hg z).symm)
  have hsGn : Summable (fun z => g (-z)) := (Equiv.neg _).summable_iff.mpr hsG
  have hsumG : (∑'z,g z) = Real.exp (a*‖v‖^2)*basisGaussianMass T a v := by
    rw [tsum_congr hg,tsum_mul_left]; rfl
  have hsumGn : (∑'z,g (-z))=∑'z,g z := (Equiv.neg _).tsum_eq g
  have hq z : w z+(2*a^2)*Q z ≤ (g z+g (-z))/2 := by
    rw [hgneg]
    have H := mul_le_mul_of_nonneg_left (two_exp_quadratic (t z))
      (Real.exp_pos (-a*‖X z‖^2)).le
    change w z+(2*a^2)*(w z*⟪X z,v⟫_ℝ^2) ≤ (w z*Real.exp (t z)+w z*Real.exp (-t z))/2
    calc
      _ = w z*(1+(t z)^2/2) := by dsimp only [t]; ring
      _ ≤ _ := H
      _ = _ := by ring
  have hs := tsum_add_mul_le_of_pointwise hsW hsQ hsG hsGn hq hsumGn
  have hmass : (∑'z,w z) = basisGaussianMass T a 0 := by simp only [w,X,basisGaussianMass,add_zero]
  rw [hmass, hsumG] at hs
  unfold basisMomentRatio
  apply (le_div_iff₀ (basisGaussianMass_pos T a ha 0)).mpr
  change (1+(2*a^2)*(∑'z,Q z)/basisGaussianMass T a 0)*_ ≤ _
  rw [add_mul,one_mul,div_mul_cancel₀ _ (basisGaussianMass_pos T a ha 0).ne']
  linarith

/-- For `a > 0`, `m(v)^4 ≤ m(2v)` follows from the translate comparison of Regev and
Stephens-Davidowitz at `x = y = v` after multiplication by `e^{4a‖v‖²}`. -/
theorem basisMomentRatio_quartic (ha : 0<a) (v:E) :
    basisMomentRatio T a v ^ 4 ≤ basisMomentRatio T a ((2:ℝ) • v) := by
  let H := basisGaussianMass T a 0
  have hp : 0 < H := basisGaussianMass_pos T a ha _
  have h := gaussian_translate_comparison_basis_sq T a ha v v
  rw [sub_self] at h
  simp only [←basisGaussianMass_eq_toReal T a ha] at h
  have h4 : (basisGaussianMass T a v/H)^4 ≤ basisGaussianMass T a (v+v)/H := by
    rw [div_pow]; apply (div_le_div_iff₀ (pow_pos hp _) hp).mpr
    change (basisGaussianMass T a v*basisGaussianMass T a v)^2 ≤
      H^2*(basisGaussianMass T a (v+v)*H) at h
    nlinarith [mul_le_mul_of_nonneg_right h hp.le]
  have he : Real.exp (a*‖v‖^2)^4 = Real.exp (a*‖(2:ℝ) • v‖^2) := by
    rw [←Real.exp_nat_mul, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)]; congr 1;
      push_cast; ring
  have hR := mul_le_mul_of_nonneg_left h4 (pow_nonneg (Real.exp_pos (a*‖v‖^2)).le 4)
  rw [←mul_pow,he,←two_smul ℝ v] at hR
  simpa only [basisMomentRatio,H,mul_div_assoc] using hR

end HadamardCount.LatticePoints
