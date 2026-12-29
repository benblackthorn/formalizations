module

public import BHT11DirectGround

import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

public section

noncomputable section
namespace BHT11Direct.Ground
open scoped Classical
open Module

/-- A complex scalar is determined by its rational coordinates.
    This basis is over ℚ, not a finite-dimensionality assertion. -/
private theorem separate (z : ℂ) (h : ∀ φ : ℂ →ₗ[ℚ] ℚ, φ z = 0) : z = 0 := by
  let b := Module.Basis.ofVectorSpace ℚ ℂ
  apply b.repr.injective
  rw [map_zero]
  ext i : 1
  let φ : ℂ →ₗ[ℚ] ℚ :=
    { toFun := fun v => b.repr v i
      map_add' := by
        intro x y
        change b.repr (x+y) i = b.repr x i + b.repr y i
        simp
      map_smul' := by
        intro c x
        change b.repr (c • x) i = c • b.repr x i
        simp }
  exact h φ

private theorem through_scalar (φ : ℂ →ₗ[ℚ] ℚ) (z : ℂ) (x : ℚ) :
    φ (z * Rat.castHom ℂ x) = φ z * x := by
  have c : Rat.castHom ℂ x = algebraMap ℚ ℂ x :=
    RingHom.map_rat_algebraMap (Rat.castHom ℂ) x
  calc
    _ = φ (x • z) := by rw [c,Algebra.smul_def,mul_comm]
    _ = _ := by rw [map_smul,smul_eq_mul,mul_comm]

/-- The map is required on exactly the same labelled entries. -/
theorem extend_rank {I : Type} [Fintype I] (V : Submodule ℚ (Matrix I I ℚ))
    (W : Submodule ℂ (Matrix I I ℂ)) (f : ↥V → ↥W)
    (entries : ∀ X i t, (f X).val i t = Rat.castHom ℂ (X.val i t)) :
    finrank ℚ ↥V ≤ finrank ℂ ↥W := by
  let b := finBasis ℚ ↥V
  have hv : LinearIndependent ℂ (fun j => f (b j)) := by
    apply Fintype.linearIndependent_iff.mpr
    intro C eq j
    apply separate (C j)
    intro φ
    let c := fun l => φ (C l)
    refine Fintype.linearIndependent_iff.mp b.linearIndependent c ?_ j
    apply Subtype.ext
    apply Matrix.ext
    intro i t
    have e := congrArg (pick W i t) eq
    rw [map_sum,map_zero] at e
    simp only [map_smul,smul_eq_mul] at e
    have d := congrArg φ e
    rw [map_sum,map_zero] at d
    change pick V i t (∑ l, c l • b l) = pick V i t 0
    rw [map_sum,map_zero]
    simp only [map_smul,smul_eq_mul]
    refine Eq.trans ?_ d
    refine Finset.sum_congr rfl fun l _ => ?_
    change φ (C l) * (b l).val i t = φ (C l * (f (b l)).val i t)
    rw [entries,through_scalar]
  have h := hv.fintype_card_le_finrank
  rw [Fintype.card_fin] at h
  exact h

end BHT11Direct.Ground
