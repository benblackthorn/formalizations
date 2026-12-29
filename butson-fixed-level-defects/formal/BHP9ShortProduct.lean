module

public import BHP9CubicSplit
public import Mathlib.Data.Matrix.Mul

import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Algebra.Module.Defs
import Mathlib.Algebra.GroupWithZero.Action.Defs
import Mathlib.Tactic.Abel

public section

/- A whole-matrix degree-six certificate; no hypothesis on a projected block. -/
namespace BHP9.Packing.ShortTest

variable {J : Type} [Fintype J] [DecidableEq J]

/-- Degree-six annihilating relation with the fourth-power and quadratic factors separated. -/
@[expose] def Check (D : Matrix J J ℂ) (s h : ℂ) : Prop :=
  (D^4 - (1296 : ℂ) • (1 : Matrix J J ℂ)) *
    (D^2 + (6*s*h) • D + (36*h^2) • (1 : Matrix J J ℂ)) = 0

private theorem pair (U : Matrix J J ℂ) (a c : ℂ) :
    (U^2 + a • U + c • (1 : Matrix J J ℂ)) *
      (U^2 - a • U + c • (1 : Matrix J J ℂ)) =
    U^4 + (2*c-a^2) • U^2 + c^2 • (1 : Matrix J J ℂ) := by
  have p : U^4 = U^2 * U^2 := pow_add U 2 2
  simp only [p, pow_two, add_mul, mul_add, mul_sub,
    Matrix.smul_mul, Matrix.mul_smul, one_mul, mul_one, smul_smul,
    mul_assoc, two_mul, add_smul, sub_smul, mul_comm c a]
  abel

private theorem normalized (U : Matrix J J ℂ) (s h : ℂ) (hh : h^4 = 1)
    (small : (U^4 - 1) * (U^2 + (s*h) • U + h^2 • (1 : Matrix J J ℂ)) = 0) :
    cubic (U^4) ((2-s^2)^2-2) := by
  have h22 : (h^2)^2 = 1 := (pow_mul h 2 2).symm.trans hh
  let a := (2-s^2)*h^2
  have q := pair U (s*h) (h^2)
  have qa : 2*h^2-(s*h)^2 = a := by dsimp [a]; ring
  rw [qa, h22, one_smul] at q
  have r := pair (U^2) a 1
  have ra : 2*1-a^2 = -((2-s^2)^2-2) := by
    dsimp [a]
    rw [mul_pow, h22]
    ring
  have p : (U^2)^2 = U^4 := (pow_mul U 2 2).symm
  have t : (U^2)^4 = (U^4)^2 := (pow_mul U 2 4).symm.trans (pow_mul U 4 2)
  rw [ra, one_pow, one_smul, p, t, neg_smul, ← sub_eq_add_neg] at r
  unfold cubic lower
  rw [← r, ← mul_assoc, ← q, ← mul_assoc, small, zero_mul, zero_mul]

theorem cubic_of_check (U : Matrix J J ℂ) (s h : ℂ) (hh : h^4 = 1)
    (cert : Check ((6 : ℂ) • U) s h) :
    cubic (U^4) ((2-s^2)^2-2) := by
  apply normalized U s h hh
  have d4 : ((6 : ℂ) • U)^4 - (1296 : ℂ) • (1 : Matrix J J ℂ) =
      (1296 : ℂ) • (U^4 - 1) := by
    rw [smul_pow, show (6 : ℂ)^4 = 1296 by norm_num, smul_sub]
  have d2 : ((6 : ℂ) • U)^2 + (6*s*h) • ((6 : ℂ) • U) +
      (36*h^2) • (1 : Matrix J J ℂ) =
      (36 : ℂ) • (U^2 + (s*h) • U + h^2 • (1 : Matrix J J ℂ)) := by
    simp only [smul_pow, smul_add, smul_smul, show (6 : ℂ)^2 = 36 by norm_num,
      show 6*s*h*6 = 36*(s*h) by ring]
  unfold Check at cert
  rw [d4, d2, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at cert
  have undo := congrArg (fun M : Matrix J J ℂ => (46656 : ℂ)⁻¹ • M) cert
  simpa only [smul_smul, show (46656 : ℂ)⁻¹ * (1296 * 36) = 1 by norm_num,
    one_smul, smul_zero] using undo

end BHP9.Packing.ShortTest
