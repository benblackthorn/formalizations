module

public import BHT11DirectShadow

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section

noncomputable section
namespace BHT11Direct.Small
open scoped Classical
open BHT11Direct.Ground
open Module

private theorem detect (x : ℝ) (h : ∀ φ : ℝ →ₗ[ℚ] ℚ, φ x = 0) : x = 0 := by
  let b := Module.Basis.ofVectorSpace ℚ ℝ
  apply b.repr.injective
  rw [map_zero]
  ext i : 1
  let φ : ℝ →ₗ[ℚ] ℚ :=
    { toFun := fun z => b.repr z i
      map_add' := by
        intro u v
        change b.repr (u+v) i = b.repr u i + b.repr v i
        simp
      map_smul' := by
        intro c u
        change b.repr (c • u) i = c • b.repr u i
        simp }
  exact h φ

variable {I : Type} [Fintype I]

/-- Extend a rational matrix to real entries without changing the indices. -/
private def embed (X : Matrix I I ℚ) : Matrix I I ℝ := Matrix.of fun i j => Rat.castHom ℝ (X i j)

theorem scalar_lower (A : Matrix I I ℂ) :
    BHT11Amplify.rational A ≤ BHT11Amplify.full Complex.ofRealHom A := by
  unfold BHT11Amplify.rational
  rw [literal,literal]
  let V := kernel (Rat.castHom ℂ) A
  let W := kernel Complex.ofRealHom A
  let f (X : ↥V) : ↥W := ⟨embed X.val,by
    intro i t h
    simpa only [test,embed,Matrix.of_apply,compatible] using X.property i t h⟩
  let b := finBasis ℚ ↥V
  have hv : LinearIndependent ℝ (fun j => f (b j)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro C eq j
    apply detect (C j)
    intro φ
    let c := fun l => φ (C l)
    refine Fintype.linearIndependent_iff.mp b.linearIndependent c ?_ j
    apply Subtype.ext
    apply Matrix.ext
    intro i t
    have e := congrArg (pick W i t) eq
    simp only [map_sum,map_zero,map_smul,smul_eq_mul] at e
    have d := congrArg φ e
    rw [map_sum,map_zero] at d
    change pick V i t (∑ l, c l • b l) = pick V i t 0
    simp only [map_sum,map_zero,map_smul,smul_eq_mul]
    refine Eq.trans ?_ d
    refine Finset.sum_congr rfl fun l _ => ?_
    change φ (C l) * (b l).val i t = φ (C l * Rat.castHom ℝ ((b l).val i t))
    rw [mul_comm (C l),over_rat,mul_comm]
  have d := hv.fintype_card_le_finrank
  rw [Fintype.card_fin] at d
  exact d

/-- Linear functional given by the sum of entrywise products with a fixed matrix. -/
private def pairing {K : Type} [Field K] (V : Submodule K (Matrix I I K))
    (a : Matrix I I K) : ↥V →ₗ[K] K where
  toFun X := ∑ i, ∑ k, a i k * X.val i k
  map_add' X Y := by
    change (∑ i, ∑ k, a i k * (X.val i k + Y.val i k)) =
      (∑ i, ∑ k, a i k * X.val i k) + ∑ i, ∑ k, a i k * Y.val i k
    simp only [mul_add,Finset.sum_add_distrib]
  map_smul' c X := by
    change (∑ i, ∑ k, a i k * (c * X.val i k)) = c * ∑ i, ∑ k, a i k * X.val i k
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    ring

private theorem definite (V : Submodule ℚ (Matrix I I ℚ)) (Z : ↥V)
    (h : pairing V Z.val Z = 0) (i j : I) : Z.val i j = 0 := by
  change (∑ s, ∑ k, Z.val s k * Z.val s k) = 0 at h
  have up : Z.val i j * Z.val i j ≤ 0 := by
    calc
      _ ≤ ∑ k, Z.val i k * Z.val i k :=
        Finset.single_le_sum (fun k _ => mul_self_nonneg (Z.val i k)) (Finset.mem_univ j)
      _ ≤ ∑ s, ∑ k, Z.val s k * Z.val s k :=
        Finset.single_le_sum (fun s _ => Finset.sum_nonneg
          (fun k _ => mul_self_nonneg (Z.val s k))) (Finset.mem_univ i)
      _ = 0 := h
  have prod := le_antisymm up (mul_self_nonneg (Z.val i j))
  exact (mul_eq_zero.mp prod).elim id id

theorem scalar_upper (V : Submodule ℚ (Matrix I I ℚ)) (W : Submodule ℝ (Matrix I I ℝ))
    (good : ∀ (X : ↥W) (φ : ℝ →ₗ[ℚ] ℚ), (Matrix.of fun i j => φ (X.val i j)) ∈ V) :
    finrank ℝ ↥W ≤ finrank ℚ ↥V := by
  let b := finBasis ℚ ↥V
  let read : ↥W →ₗ[ℝ] (Fin (finrank ℚ ↥V) → ℝ) :=
    { toFun := fun X l => pairing W (embed (b l).val) X
      map_add' := by
        intro X Y
        funext l
        exact map_add (pairing W (embed (b l).val)) X Y
      map_smul' := by
        intro c X
        funext l
        exact map_smul (pairing W (embed (b l).val)) c X }
  have zero (X : ↥W) (h : read X = 0) : X = 0 := by
    apply Subtype.ext
    apply Matrix.ext
    intro i j
    apply detect (X.val i j)
    intro φ
    let Z : ↥V := ⟨_,good X φ⟩
    have all : pairing V Z.val = 0 := by
      apply b.ext
      intro l
      have d : (∑ s, ∑ k, Rat.castHom ℝ ((b l).val s k) * X.val s k) = 0 :=
        congrFun h l
      have proj := congrArg φ d
      simp only [map_sum,over_rat,map_zero] at proj
      change (∑ s, ∑ k, φ (X.val s k) * (b l).val s k) = 0
      refine Eq.trans ?_ proj
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k _ => mul_comm _ _
    exact definite V Z (congrArg (fun f : ↥V →ₗ[ℚ] ℚ => f Z) all) i j
  let d := finBasis ℝ ↥W
  have hi : LinearIndependent ℝ (fun l => read (d l)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c eq
    apply Fintype.linearIndependent_iff.mp d.linearIndependent c
    apply zero
    simpa only [map_sum,map_smul] using eq
  have k := hi.fintype_card_le_finrank
  simp only [finrank_pi,Fintype.card_fin] at k
  exact k

end BHT11Direct.Small
