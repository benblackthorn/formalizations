/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Data.Fin.VecNotation

/-!
# Four-square factorization of a positive definite form

A symmetric positive definite rational bilinear form `B` on `V` is `B(x, y) = L(x) · L(y)`
for an injective `ℚ`-linear map `L` to `ℚ^{dim V × 4}`, by a diagonalization and
Lagrange's four-square theorem (`rational_four_square_factor`). One nonzero integer
clears the denominators of a `ℤ`-linear map from a free `ℤ`-module of finite rank to
`ℚ^κ` for finite `κ` (`clear_integer_module`).
-/

public section

open scoped BigOperators nonZeroDivisors
noncomputable section
namespace HadamardCount.Counting.Cyclotomic

private theorem four_rat (x : ℚ) (hx : 0 ≤ x) : ∃ f : Fin 4 → ℚ, ∑ i, (f i)^2 = x := by
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares (x.num.natAbs*x.den)
  let f : Fin 4 → ℚ := ![(a:ℚ)/x.den,(b:ℚ)/x.den,(c:ℚ)/x.den,(d:ℚ)/x.den]
  refine ⟨f,?_⟩
  have hn : (x.num.natAbs : ℤ) = x.num := Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hx)
  have h' : (a:ℚ)^2+(b:ℚ)^2+(c:ℚ)^2+(d:ℚ)^2 = (x.num.natAbs:ℚ)*(x.den:ℚ) := by
    exact_mod_cast h
  have hN : (x.num.natAbs:ℚ) = (x.num:ℚ) := by
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℚ)) hn
  have hem : x*(x.den:ℚ) = (x.num:ℚ) := Rat.mul_den_eq_num x
  have hd : (x.den:ℚ) ≠ 0 := by exact_mod_cast x.den_nz
  simp [f,Fin.sum_univ_succ]
  field_simp
  rw [hN,← hem] at h'
  nlinarith

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

/-- A symmetric positive definite form `B` on `V` is `L(x) · L(y)` for an injective `ℚ`-linear
map `L : V → ℚ^{dim V × 4}`. -/
theorem rational_four_square_factor (B : LinearMap.BilinForm ℚ V) (hs : B.IsSymm)
    (hp : ∀ x : V, x ≠ 0 → 0 < B x x) :
    ∃ L : V →ₗ[ℚ] (Fin (Module.finrank ℚ V) × Fin 4 → ℚ),
      Function.Injective L ∧ ∀ x y, ∑ j, L x j * L y j = B x y := by
  classical
  let _ : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)
  obtain ⟨b,hb⟩ := LinearMap.BilinForm.exists_orthogonal_basis hs
  choose f hf using fun i => four_rat (B (b i) (b i)) (hp _ (b.ne_zero i)).le
  let L : V →ₗ[ℚ] (Fin (Module.finrank ℚ V) × Fin 4 → ℚ) :=
    LinearMap.pi fun j => (f j.1 j.2) • b.coord j.1
  have hL (x : V) (j) : L x j = f j.1 j.2 * b.repr x j.1 := rfl
  have hdiag (x y : V) : (∑ i, b.repr x i * b.repr y i * B (b i) (b i)) = B x y := by
    have e : B x y = ∑ i, ∑ j, b.repr x i * (b.repr y j * B (b i) (b j)) := by
      conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
      simp only [map_sum, map_smul, LinearMap.sum_apply,
        LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring
    rw [e]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_eq_single i]
    · ring
    · intro j _ hji; rw [show B (b i) (b j) = 0 from hb hji.symm]; ring
    · simp
  have hdot (x y : V) : ∑ j, L x j * L y j = B x y := by
    rw [Fintype.sum_prod_type,← hdiag x y]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hf i,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [hL]
    ring
  refine ⟨L, ?_, hdot⟩
  intro x y hxy
  by_contra hne
  have hzero : L (x-y) = 0 := by rw [map_sub,hxy,sub_self]
  have hz := hdot (x-y) (x-y)
  rw [hzero] at hz; simp only [Pi.zero_apply,zero_mul,Finset.sum_const_zero] at hz
  exact (ne_of_gt (hp _ (sub_ne_zero.mpr hne))) hz.symm

/-- Let `κ` be finite and let `u` be a `ℤ`-linear map from a free `ℤ`-module of finite
rank to `ℚ^κ`. Some nonzero integer `D` makes `D u` integral. -/
theorem clear_integer_module {O ι κ : Type*} [AddCommGroup O] [Module ℤ O]
    [Fintype ι] [Fintype κ] (b : Module.Basis ι ℤ O)
    (u : O →ₗ[ℤ] (κ → ℚ)) :
    ∃ D : ℤ, D ≠ 0 ∧ ∃ J : O →ₗ[ℤ] (κ → ℤ),
      ∀ x k, (J x k : ℚ) = (D:ℚ) * u x k := by
  classical
  obtain ⟨D,hD⟩ := IsLocalization.exist_integer_multiples_of_finite (ℤ⁰)
    (fun ij : ι × κ => u (b ij.1) ij.2)
  choose a ha using hD
  let J : O →ₗ[ℤ] (κ → ℤ) := b.constr ℤ (fun i k => a (i,k))
  let castZ : ℤ →ₗ[ℤ] ℚ := (Int.castAddHom ℚ).toIntLinearMap
  let cJ : O →ₗ[ℤ] (κ → ℚ) :=
    LinearMap.pi fun k => castZ.comp ((LinearMap.proj k).comp J)
  have e : cJ = (D.val : ℤ) • u := by
    apply b.ext
    intro i
    funext k
    change (J (b i) k : ℚ) = _
    have hi : J (b i) = (fun k => a (i,k)) := by simp [J]
    rw [hi]
    simpa [LinearMap.smul_apply,Pi.smul_apply,zsmul_eq_mul] using ha (i,k)
  refine ⟨D, mem_nonZeroDivisors_iff_ne_zero.mp D.property,J,?_⟩
  intro x k
  have h := congrFun (DFunLike.congr_fun e x) k
  change (J x k : ℚ) = (D.val : ℤ) • u x k at h
  simpa only [zsmul_eq_mul] using h

end HadamardCount.Counting.Cyclotomic
