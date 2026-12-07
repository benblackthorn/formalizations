/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.LatticePoints.Gaussian.GaussianTranslates
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Convergence of the Gaussian mass of a translate

`basisIntegerMap T` sends integer coordinates to the lattice of a basis `T`, and
`basisGaussianMass T a x` is the Gaussian mass `∑_z e^{-a‖Tz + x‖²}` of the translate
`x + L`. The inverse of `T` bounds `∑|z_i|` by a multiple of `‖Tz‖`, so each term is at most
a multiple of `e^{-∑|z_i|}`, and the sum converges for `a > 0`. The translate comparison of
`GaussianTranslates` then holds for these real Gaussian masses.
-/

public section

noncomputable section
open scoped BigOperators ENNReal InnerProductSpace

namespace HadamardCount.LatticePoints

/-- Sum of the absolute values of the integer coordinates. -/
@[expose]
def indexSize {n : ℕ} (z : Fin n → ℤ) : ℝ := ∑ i, |(z i : ℝ)|

private lemma summable_exp_neg_abs_int : Summable (fun z : ℤ => Real.exp (-|(z:ℝ)|)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;> simpa using Real.summable_exp_neg_nat

private lemma summable_index_weight (n : ℕ) :
    Summable (fun z : Fin n → ℤ => Real.exp (-indexSize z)) := by
  induction n with
  | zero => exact Summable.of_finite
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => ℤ)
    apply e.summable_iff.mp
    have h := summable_exp_neg_abs_int.mul_of_nonneg ih
      (fun x => (Real.exp_pos _).le) (fun x => (Real.exp_pos _).le)
    refine h.congr ?_
    intro p
    simp only [Function.comp_apply, indexSize, Fin.sum_univ_succ, e, Fin.consEquiv_apply,
      Fin.cons_zero, Fin.cons_succ, neg_add, Real.exp_add]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The lattice point `T z` with integer coordinates `z`. -/
@[expose]
def basisIntegerMap {n : ℕ} (T : (Fin n → ℝ) ≃L[ℝ] E) : (Fin n → ℤ) →+ E where
  toFun z := T (fun i => (z i : ℝ))
  map_zero' := by
    change T (fun i : Fin n => (((0 : Fin n → ℤ) i) : ℝ)) = 0
    have hz : (fun i : Fin n => (((0 : Fin n → ℤ) i) : ℝ)) = (0 : Fin n → ℝ) := by
      funext i
      simp
    rw [hz]
    exact T.map_zero
  map_add' z w := by
    rw [← map_add]
    congr 1
    ext i; simp

theorem basisIntegerMap_injective {n : ℕ} (T : (Fin n → ℝ) ≃L[ℝ] E) :
    Function.Injective (basisIntegerMap T) := by
  intro z w he
  change T (fun i => (z i:ℝ)) = T (fun i => (w i:ℝ)) at he
  ext i
  exact_mod_cast congrFun (T.injective he) i

/-- For `a > 0`, `e^{-a‖Tz + x‖²}` is summable over the integer coordinates `z`. -/
theorem summable_basis_gaussian {n : ℕ} (T : (Fin n → ℝ) ≃L[ℝ] E) (a : ℝ)
    (ha : 0 < a) (x : E) :
    Summable (fun z : Fin n → ℤ => Real.exp (-a*‖basisIntegerMap T z+x‖^2)) := by
  let C := (n:ℝ)*‖(T.symm : E →L[ℝ] (Fin n → ℝ))‖
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hsize (z) : indexSize z ≤ C*‖basisIntegerMap T z‖ := by
    let zr : Fin n → ℝ := fun i => (z i : ℝ)
    have hnorm : ‖zr‖ ≤
        ‖(T.symm : E →L[ℝ] (Fin n → ℝ))‖ * ‖basisIntegerMap T z‖ := by
      simpa only [basisIntegerMap, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        ContinuousLinearEquiv.coe_coe,
        T.symm_apply_apply, zr] using (T.symm : E →L[ℝ] (Fin n → ℝ)).le_opNorm (T zr)
    have hs := Pi.sum_norm_apply_le_norm zr
    have hs' : indexSize z ≤ n*‖zr‖ := by
      simpa only [indexSize, zr, Real.norm_eq_abs, Fintype.card_fin, nsmul_eq_mul] using hs
    exact hs'.trans (by dsimp [C]; rw [mul_assoc]; gcongr)
  let D := C*‖x‖ + C^2/(4*a)
  have hb (z) : -a*‖basisIntegerMap T z+x‖^2 ≤ D - indexSize z := by
    let s := ‖basisIntegerMap T z+x‖
    have hn : ‖basisIntegerMap T z‖ ≤ s + ‖x‖ := by
      simpa only [add_sub_cancel_right] using norm_sub_le (basisIntegerMap T z + x) x
    have hl := (hsize z).trans (mul_le_mul_of_nonneg_left hn hC)
    have hsquare : C*s - a*s^2 ≤ C^2/(4*a) := by
      apply (le_div_iff₀ (by positivity : 0 < 4*a)).mpr
      nlinarith [sq_nonneg (2*a*s-C)]
    dsimp only [D]
    change -a*s^2 ≤ _
    linarith
  refine Summable.of_nonneg_of_le (fun z => (Real.exp_pos _).le) ?_
    ((summable_index_weight n).mul_left (Real.exp D))
  intro z
  simpa only [sub_eq_add_neg, Real.exp_add] using Real.exp_le_exp.mpr (hb z)

private lemma half_translate_finite_of_basis {n : ℕ} (T : (Fin n → ℝ) ≃L[ℝ] E) (a : ℝ)
    (ha : 0 < a) (c : Fin n → Fin 2) (x : E) :
    latticeHalfGaussianMass (basisIntegerMap T) a c x ≠ ⊤ := by
  unfold latticeHalfGaussianMass gaussianWeight
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le)]
  · exact ENNReal.ofReal_ne_top
  · exact (summable_basis_gaussian T (a/2) (by positivity) x).subtype _

/-- The translate comparison `(G(x)G(y))² ≤ G(0)² G(x + y) G(x - y)` for the Gaussian mass
`G` of the lattice of a basis `T`, at precision `a > 0`. -/
theorem gaussian_translate_comparison_basis_sq {n : ℕ} (T : (Fin n → ℝ) ≃L[ℝ] E)
    (a : ℝ) (ha : 0 < a) (x y : E) :
    ((latticeGaussianMass (basisIntegerMap T) a x).toReal *
      (latticeGaussianMass (basisIntegerMap T) a y).toReal)^2 ≤
      (latticeGaussianMass (basisIntegerMap T) a 0).toReal^2 *
      ((latticeGaussianMass (basisIntegerMap T) a (x+y)).toReal *
        (latticeGaussianMass (basisIntegerMap T) a (x-y)).toReal) :=
  gaussian_translate_comparison_sq _ a (half_translate_finite_of_basis T a ha) x y

/-- The Gaussian mass `∑_z e^{-a‖Tz + x‖²}` of the translate `x + L`, where `L` is the
lattice of the basis `T`. -/
@[expose]
def basisGaussianMass {n : ℕ} (T : (Fin n → ℝ) ≃L[ℝ] E) (a : ℝ) (x : E) : ℝ :=
  ∑' z, Real.exp (-a*‖basisIntegerMap T z+x‖^2)

theorem basisGaussianMass_eq_toReal {n : ℕ} (T : (Fin n → ℝ) ≃L[ℝ] E) (a : ℝ)
    (ha : 0 < a) (x : E) :
    basisGaussianMass T a x = (latticeGaussianMass (basisIntegerMap T) a x).toReal := by
  unfold latticeGaussianMass gaussianWeight basisGaussianMass
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => (Real.exp_pos _).le)
    (summable_basis_gaussian T a ha x),
    ENNReal.toReal_ofReal (tsum_nonneg (fun _ => (Real.exp_pos _).le))]

theorem basisGaussianMass_pos {n : ℕ} (T : (Fin n → ℝ) ≃L[ℝ] E) (a : ℝ)
    (ha : 0 < a) (x : E) : 0 < basisGaussianMass T a x := by
  exact (summable_basis_gaussian T a ha x).tsum_pos
    (fun _ => (Real.exp_pos _).le) 0 (Real.exp_pos _)

end HadamardCount.LatticePoints
