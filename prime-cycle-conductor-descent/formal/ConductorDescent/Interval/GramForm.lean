module

public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Integral Gram data on one connected component

Use the free integer module on the original vertices and keep its
radical explicit. All calculations below are over the integers, so
there is no need to choose a real realization of the Gram matrix.
-/

public section

namespace ConductorDescent.Interval.Gram

universe u

open Finset
open scoped Classical

variable {I : Type u}

/-- Integral coefficient vectors before passage to the radical quotient. -/
abbrev V (I : Type u) := I → ℤ

/-- The original generator indexed by i. -/
@[expose]
noncomputable def atom (i : I) : V I := fun j => if j = i then 1 else 0

variable [Fintype I]

theorem decompose (x : V I) : ∑ i, x i • atom i = x := by
  ext j
  simp [Finset.sum_apply, atom, mul_ite]

/-- An integral linear functional specified on the generators. -/
@[expose]
def read (v : I → ℕ) : V I →ₗ[ℤ] ℤ where
  toFun x := ∑ i, x i * v i
  map_add' x y := by simp [add_mul, sum_add_distrib]
  map_smul' c x := by simp [mul_assoc, mul_sum]

theorem read_atom (v : I → ℕ) (i : I) : read v (atom i) = v i := by
  simp [read, atom, ite_mul]

/-- A connected Gram matrix, its row sum, and an integral functional
on its image whose mass is coprime to the number of generators. -/
structure Data (I : Type u) [Fintype I] where
  /-- The bilinear form associated to the integral matrix. -/
  B : V I →ₗ[ℤ] V I →ₗ[ℤ] ℤ
  /-- The common row sum. -/
  R : ℕ
  /-- Nonnegative integral weights defining a functional that vanishes on the radical. -/
  v : I → ℕ
  high : 4 < R
  symm : ∀ x y, B x y = B y x
  pos : ∀ x, 0 ≤ B x x
  diag : ∀ i, B (atom i) (atom i) = 2
  off : ∀ i j, i ≠ j → B (atom i) (atom j) = 0 ∨ B (atom i) (atom j) = 1
  row : ∀ i, ∑ j, B (atom i) (atom j) = R
  conn : ∀ P : I → Prop, (∃ i, P i) →
    (∀ i j, P i → B (atom i) (atom j) ≠ 0 → P j) → ∀ i, P i
  kills : ∀ x, B x x = 0 → read v x = 0
  cop : (Fintype.card I).Coprime (∑ i, v i)

namespace Data

variable (A : Data I)

theorem norm_add (x y : V I) :
    A.B (x + y) (x + y) = A.B x x + A.B y y + 2 * A.B x y := by
  simp only [map_add, LinearMap.add_apply, A.symm y x]
  omega

theorem norm_sub (x y : V I) :
    A.B (x - y) (x - y) = A.B x x + A.B y y - 2 * A.B x y := by
  simp only [map_sub, LinearMap.sub_apply, A.symm y x]
  omega

/-- A zero-norm vector belongs to the radical. -/
theorem radical {x : V I} (h : A.B x x = 0) : A.B x = 0 := by
  have each (i : I) : A.B x (atom i) = 0 := by
    have a := A.pos (x + x + atom i)
    have b := A.pos (x + x - atom i)
    rw [A.norm_add, A.norm_add, A.diag, map_add, LinearMap.add_apply, h] at a
    rw [A.norm_sub, A.norm_add, A.diag, map_add, LinearMap.add_apply, h] at b
    omega
  ext y
  rw [← decompose y]
  simp only [map_sum, map_smul, each, smul_zero, sum_const_zero, LinearMap.zero_apply]

theorem bounds {x y : V I} (hx : A.B x x = 2) (hy : A.B y y = 2) :
    -2 ≤ A.B x y ∧ A.B x y ≤ 2 := by
  have a := A.pos (x + y)
  have b := A.pos (x - y)
  rw [A.norm_add] at a
  rw [A.norm_sub] at b
  omega

end Data

end ConductorDescent.Interval.Gram
