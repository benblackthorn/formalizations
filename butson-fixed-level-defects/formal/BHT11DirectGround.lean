module

public import BHT11DirectPhysicalRank

import Mathlib.Algebra.BigOperators.Ring.Finset

public section

noncomputable section
namespace BHT11Direct.Ground
open scoped Classical
open scoped ComplexConjugate

variable {I F : Type} [Fintype I] [Field F]

/-- Linearized inner product of a pair of rows after embedding the velocities. -/
@[expose] def test (σ : F →+* ℂ) (A : Matrix I I ℂ) (X : Matrix I I F) (i t : I) : ℂ :=
  ∑ j, A i j * conj (A t j) * (σ (X i j) - σ (X t j))

theorem test_add (σ : F →+* ℂ) (A : Matrix I I ℂ) (X Y : Matrix I I F)
    (i t : I) : test σ A (X+Y) i t = test σ A X i t + test σ A Y i t := by
  unfold test
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  let C := A i j * conj (A t j)
  change C * (σ (X i j + Y i j) - σ (X t j + Y t j)) =
    C * (σ (X i j) - σ (X t j)) + C * (σ (Y i j) - σ (Y t j))
  rw [map_add,map_add]
  ring

theorem test_scale (σ : F →+* ℂ) (A : Matrix I I ℂ) (c : F) (X : Matrix I I F)
    (i t : I) : test σ A (c • X) i t = σ c * test σ A X i t := by
  unfold test
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  let C := A i j * conj (A t j)
  change C * (σ (c * X i j) - σ (c * X t j)) = σ c * (C * (σ (X i j) - σ (X t j)))
  rw [map_mul,map_mul]
  ring

/-- Vector space cut out by all ordered equations for distinct rows. -/
@[expose] def kernel (σ : F →+* ℂ) (A : Matrix I I ℂ) : Submodule F (Matrix I I F) where
  carrier := {X | ∀ i t, i ≠ t → test σ A X i t = 0}
  zero_mem' := by intro i t _; simp [test]
  add_mem' := by
    intro X Y hX hY i t h
    rw [test_add,hX i t h,hY i t h,add_zero]
  smul_mem' := by
    intro c X hX i t h
    rw [test_scale,hX i t h,mul_zero]

theorem literal (σ : F →+* ℂ) (A : Matrix I I ℂ) :
    BHT11Amplify.full σ A = Module.finrank F ↥(kernel σ A) := by
  change Module.finrank F ↥(Submodule.span F (kernel σ A : Set (Matrix I I F))) = _
  rw [Submodule.span_eq]

/-- Linear evaluation at a single entry of a solution array. -/
@[expose] def pick (V : Submodule F (Matrix I I F)) (i t : I) : ↥V →ₗ[F] F where
  toFun X := X.val i t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end BHT11Direct.Ground
