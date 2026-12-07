/-
Copyright (c) 2026 Benedek Blackthorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Benedek Blackthorn
-/
module

public import HadamardCount.Statements.Counting
import HadamardCount.Counting.Cyclotomic.GramEmbedding
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.RingTheory.Trace.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Basic.Complex.BigOperators

/-!
# The trace form of the cyclotomic field and the embedding into an integer lattice

Facts about the field `ℚ(ζ_q)`, the ring `𝒪 = ℤ[ζ_q]`, the trace `Tr` to `ℚ` and the
conjugation `bar` on `ℚ(ζ_q)`. Every complex embedding carries `bar` to complex
conjugation. The form `Tr(x ȳ)` is symmetric and positive definite, for every `q ≥ 1`.
`cyclotomic_four_square_embedding` gives the embedding of the proof of Theorem 3.4: an
injective `ℤ`-linear map `j : 𝒪 → ℤ^{4φ(q)}` with `j(x) · j(y) = D₀² Tr(x ȳ)`.
-/

public section

open scoped BigOperators ComplexConjugate Cyclotomic
open IsCyclotomicExtension
noncomputable section
namespace HadamardCount.Counting.Cyclotomic
/-- `ℚ(ζ_q)` is a cyclotomic extension of `ℚ` for `q`. -/
scoped instance fieldCycl (q : ℕ) [NeZero q] : IsCyclotomicExtension {q} ℚ (field q) :=
  CyclotomicField.isCyclotomicExtension q ℚ

scoped instance orderCycl (q : ℕ) [NeZero q] : IsCyclotomicExtension {q} ℤ (O q) :=
  CyclotomicRing.isCyclotomicExtension q ℤ ℚ

variable (q : ℕ) [NeZero q]

/-- Conjugation on `ℚ(ζ_q)`: the automorphism with `ζ_q ↦ ζ_q⁻¹`, built by Mathlib's
`fromZetaAut` from three Mathlib facts: `ℚ(ζ_q)` is a cyclotomic extension, `ζ_q⁻¹` is a
primitive `q`-th root of unity, and the cyclotomic polynomial is irreducible over `ℚ`. -/
@[expose]
def bar : field q ≃ₐ[ℚ] field q :=
  haveI : IsCyclotomicExtension {q} ℚ (field q) := CyclotomicField.isCyclotomicExtension q ℚ
  fromZetaAut (zeta_spec q ℚ (field q)).inv (Polynomial.cyclotomic.irreducible_rat (NeZero.pos q))

theorem bar_zeta : bar q (zeta q ℚ (field q)) = (zeta q ℚ (field q))⁻¹ :=
  fromZetaAut_spec ..

theorem embed_bar (σ : field q →ₐ[ℚ] ℂ) (x : field q) :
    σ (bar q x) = conj (σ x) := by
  let η := zeta q ℚ (field q)
  have hζ : IsPrimitiveRoot η q := zeta_spec ..
  let fc : ℂ →ₐ[ℚ] ℂ := (Complex.conjAe.restrictScalars ℚ).toAlgHom
  have h : σ.comp (bar q).toAlgHom = fc.comp σ := by
    apply (hζ.powerBasis ℚ).algHom_ext
    rw [hζ.powerBasis_gen ℚ]
    change σ (bar q η) = conj (σ η)
    rw [bar_zeta,map_inv₀]
    have hnorm : ‖σ η‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow,hζ.pow_eq_one,map_one]) (NeZero.ne q)
    change (σ η)⁻¹ = conj (σ η)
    rw [Complex.inv_def,Complex.normSq_eq_norm_sq,hnorm,one_pow,inv_one,Complex.ofReal_one,mul_one]
  exact DFunLike.congr_fun h x

theorem bar_bar (x : field q) : bar q (bar q x) = x := by
  let σ := IsAlgClosed.lift (R := ℚ) (S := field q) (M := ℂ)
  apply σ.injective
  change σ (bar q (bar q x)) = σ x
  rw [embed_bar,embed_bar]; simp

/-- The trace form `Tr(x ȳ)` on `ℚ(ζ_q)`. -/
@[expose]
def form : LinearMap.BilinForm ℚ (field q) :=
  (Algebra.traceForm ℚ (field q)).compl₂ (bar q).toLinearMap

theorem form_symm : (form q).IsSymm := by
  constructor
  intro x y
  change trace q (x * bar q y) = trace q (y * bar q x)
  have h := Algebra.trace_eq_of_algEquiv (bar q) (y * bar q x)
  simpa only [map_mul,bar_bar,mul_comm (bar q y) x] using h

theorem form_pos (x : field q) (hx : x ≠ 0) : 0 < form q x x := by
  change 0 < trace q (x * bar q x)
  let _ : Nonempty (field q →ₐ[ℚ] ℂ) := ⟨IsAlgClosed.lift (R := ℚ) (S := field q) (M := ℂ)⟩
  have tr := trace_eq_sum_embeddings ℂ (K := ℚ) (x := x*bar q x)
  change ((trace q (x*bar q x):ℚ):ℂ) = _ at tr
  have e : (trace q (x*bar q x) : ℝ) = ∑ σ : field q →ₐ[ℚ] ℂ, Complex.normSq (σ x) := by
    simpa only [map_mul,embed_bar,Complex.mul_conj,Complex.re_sum,Complex.ofReal_re,
      Complex.ratCast_re] using congrArg Complex.re tr
  have hp : (0:ℝ) < ∑ σ : field q →ₐ[ℚ] ℂ, Complex.normSq (σ x) :=
    Finset.sum_pos (fun σ _ => Complex.normSq_pos.mpr ((map_ne_zero σ).mpr hx))
      Finset.univ_nonempty
  rw [← e] at hp
  exact_mod_cast hp

theorem degree : Module.finrank ℚ (field q) = q.totient :=
  IsCyclotomicExtension.finrank (field q) (Polynomial.cyclotomic.irreducible_rat (NeZero.pos q))

/-- An integer `D₀ > 0` and an injective `ℤ`-linear map `j : 𝒪 → ℤ^{4φ(q)}` with
`j(x) · j(y) = D₀² Tr(x ȳ)` for all `x, y ∈ 𝒪`. -/
theorem cyclotomic_four_square_embedding :
    ∃ D : ℕ, 0 < D ∧ ∃ J : O q →ₗ[ℤ] (Fin (4*q.totient) → ℤ),
      Function.Injective J ∧ ∀ x y,
      (∑ i, (J x i : ℚ)*(J y i : ℚ)) = (D:ℚ)^2*trace q (inc q x * bar q (inc q y)) := by
  classical
  let _ : Module.Finite ℤ (O q) := IsCyclotomicExtension.finite_of_singleton q ℤ (O q)
  let _ : Module.IsTorsionFree ℤ (O q) :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr
      (CyclotomicRing.algebraBase_injective q ℤ ℚ)
  let _ : Module.Free ℤ (O q) := Module.free_of_finite_type_torsion_free'
  obtain ⟨L,hLi,hL⟩ := rational_four_square_factor (form q)
    (LinearMap.BilinForm.isSymm_iff.mp (form_symm q)) (form_pos q)
  let e : Fin (Module.finrank ℚ (field q)) × Fin 4 ≃ Fin (4*q.totient) :=
    finProdFinEquiv.trans (finCongr (by rw [degree, Nat.mul_comm]))
  let u : O q →ₗ[ℤ] (Fin (Module.finrank ℚ (field q)) × Fin 4 → ℚ) :=
    (L.restrictScalars ℤ).comp ((IsScalarTower.toAlgHom ℤ (O q) (field q)).toLinearMap)
  obtain ⟨d,hd,J,hJ⟩ := clear_integer_module (Module.finBasis ℤ (O q)) u
  let J' : O q →ₗ[ℤ] (Fin (4*q.totient) → ℤ) :=
    LinearMap.pi (fun j => (LinearMap.proj (e.symm j)).comp J)
  have hj' (x : O q) (j) : J' x j = J x (e.symm j) := rfl
  have hj (x : O q) (j) : (J x j : ℚ) = (d:ℚ)*L (inc q x) j := hJ x j
  have hdq : (d:ℚ) ≠ 0 := by exact_mod_cast hd
  refine ⟨d.natAbs,Int.natAbs_pos.mpr hd,J',?_,?_⟩
  · intro x y hh
    apply (CyclotomicRing.adjoin_algebra_injective q ℤ ℚ)
    apply hLi
    funext j
    have a := congrFun hh (e j)
    simp only [hj',e.symm_apply_apply] at a
    have b := congrArg (fun z : ℤ => (z:ℚ)) a
    simp only [hj] at b
    exact mul_left_cancel₀ hdq b
  · intro x y
    calc
      (∑ i, (J' x i:ℚ)*(J' y i:ℚ)) =
          ∑ j, (J x j:ℚ)*(J y j:ℚ) := by
            simpa only [hj',e.symm_apply_apply] using
              (e.sum_comp (fun i => (J' x i:ℚ)*(J' y i:ℚ))).symm
      _ = (d:ℚ)^2*(∑ j, L (inc q x) j*L (inc q y) j) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl; intro i _; rw [hj,hj]; ring
      _ = _ := by
          rw [hL]
          congr 1
          have a : (d.natAbs:ℚ) = |(d:ℚ)| := by
            simpa only [Int.cast_natCast, Int.cast_abs] using congrArg (fun z : ℤ => (z:ℚ))
              (Int.natCast_natAbs d)
          rw [a,sq_abs]

end HadamardCount.Counting.Cyclotomic
