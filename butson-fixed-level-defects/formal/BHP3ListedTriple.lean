module

public import BHT4ComplexRelations
public import Mathlib.Data.Fin.VecNotation

public section

/- Coefficient order matters: first x² and x with negative signs, then
the positive constant of the monic polynomial. No simple-root premise. -/
namespace BHP3Rect.Spectrum.Listed
open BHP3CRT.Cubic BHP3CRT.Rotations

/-- List the three labeled roots in the order used for their elementary symmetric functions. -/
@[expose] def rowOf (r : Label → ℂ) : Fin 3 → ℂ := ![r .o, r .a, r .b]

/-- Prescribed elementary symmetric functions for a cubic with leading coefficient two. -/
structure Shape (A B G : ℂ) (v : Fin 3 → ℂ) : Prop where
  /-- Twice the sum of roots determines the quadratic coefficient. -/
  first : 2 * (v 0 + v 1 + v 2) = A
  /-- Twice the sum of pairwise products is the negative of `B`. -/
  second : 2 * (v 0*v 1 + v 0*v 2 + v 1*v 2) = -B
  /-- Product of the three roots fixes the constant term after normalization. -/
  third : v 0*v 1*v 2 = -G

/-- Symmetric-function conditions for the generic cubic with parameter `t`. -/
abbrev Generic (t : ℂ) (v : Fin 3 → ℂ) := Shape (t+t^2) (t+t^2) (t^3) v

variable {t : ℂ} {v : Fin 3 → ℂ}

theorem two_ne : (2 : ℂ) ≠ 0 := by
  have h : ((2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  simpa only [Nat.cast_ofNat] using h

theorem of_triple {r : Label → ℂ} (H : tripleAt t r) : Generic t (rowOf r) := by
  have h := H.sumEq
  have k := H.pairEq
  have l := H.prodEq
  rw [Algebra.algebraMap_self_apply] at h k l
  have h' : -(t+t^2)/2 * 2 = -(r .o + r .a + r .b)*2 :=
    congrArg (fun x : ℂ => x*2) h
  have k' : -(t+t^2)/2 * 2 = (r .o*r .a + r .o*r .b + r .a*r .b)*2 :=
    congrArg (fun x : ℂ => x*2) k
  rw [div_mul_cancel₀ _ two_ne] at h' k'
  constructor
  · change 2 * (r .o + r .a + r .b) = _
    linear_combination h'
  · change 2 * (r .o*r .a + r .o*r .b + r .a*r .b) = _
    linear_combination -k'
  · change r .o * r .a * r .b = _
    linear_combination l

theorem not_zero (ht : t^5 = 1) : t ≠ 0 := by
  intro he
  rw [he, zero_pow (by decide : 5 ≠ 0)] at ht
  exact zero_ne_one ht

theorem entries (ht : t^5 = 1) (H : Generic t v) (i : Fin 3) : v i ≠ 0 := by
  have h : v 0*v 1*v 2 ≠ 0 := by
    rw [H.third]
    exact neg_ne_zero.mpr (pow_ne_zero _ (not_zero ht))
  intro he
  apply h
  have cases3 : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
  rcases cases3 i with rfl | rfl | rfl <;> simp [he]

theorem fifth_power (ht : t^5 = 1) (n : ℕ) : (t^n)^5 = 1 := by
  rw [← pow_mul, Nat.mul_comm, pow_mul, ht, one_pow]

end BHP3Rect.Spectrum.Listed
