module

public import ConductorDescent.Interval.LastPart
import ConductorDescent.Interval.PowerImages

/-!
# The three possible directions in one row

When the least prime divisor of k is seven, the ratios
around a triangle cannot all give the same nonidentity
label up to inversion. Its order would divide three.
-/

public section

namespace ConductorDescent.Interval.Last

universe u v

open Boundary Finset Time Strict
open scoped Classical

variable {k : ℕ} {a b c : ℂ}

theorem Part.nonfixed (P : Part k) (ko : Odd k) (ne : P.label ≠ 1) :
    P.label ≠ P.label⁻¹ := by
  have letter : IsLetter k P.label := letter_pow P.member
  intro same
  apply ne
  apply equal_powers (Nat.coprime_two_left.mpr ko) (by decide)
  · rw [one_pow, sq]
    exact (congrArg (P.label * ·) same).trans
      (mul_inv_cancel₀ (letter_ne_zero ko.pos.ne' letter))
  exact Eq.trans letter (one_pow k).symm

theorem Part.triangle (P : Part k) (hk : k ≠ 0) (least : 7 = k.minFac)
    (ne : P.label ≠ 1) (middle : b ≠ 0)
    (l : a / b = P.label ∨ a / b = P.label⁻¹)
    (r : b / c = P.label ∨ b / c = P.label⁻¹)
    (t : a / c = P.label ∨ a / c = P.label⁻¹) : False := by
  let d := P.label
  have letter : IsLetter k d := letter_pow P.member
  have nz := letter_ne_zero hk letter
  have first : d * d ≠ d := by
    intro h
    exact ne (mul_left_cancel₀ nz (h.trans (mul_one d).symm))
  have last : d * d ≠ d⁻¹ := by
    intro h
    have cop : Nat.Coprime 3 k := (by decide : Nat.Prime 3).coprime_iff_not_dvd.mpr
      (fun dv => by have := Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) dv; omega)
    have cube : d ^ 3 = 1 := by rw [pow_succ, sq, h, inv_mul_cancel₀ nz]
    exact ne (equal_powers cop (by decide) (cube.trans (one_pow _).symm)
      (Eq.trans letter (one_pow _).symm))
  have rev : d⁻¹ ≠ 1 := fun h => ne (inv_eq_iff_eq_inv.mp h |>.trans inv_one)
  have u : d⁻¹ * d⁻¹ ≠ d := by
    rw [← mul_inv_rev]
    exact fun h => last (inv_eq_iff_eq_inv.mp h)
  have v : d⁻¹ * d⁻¹ ≠ d⁻¹ := by
    rw [← mul_inv_rev]
    exact fun h => first (inv_inj.mp h)
  rw [← div_mul_div_cancel₀ middle] at t
  rcases l with l | l <;> rcases r with r | r <;> rw [l, r] at t
  · exact t.elim first last
  · rw [mul_inv_cancel₀ nz] at t
    exact t.elim (Ne.symm ne) (Ne.symm rev)
  · rw [inv_mul_cancel₀ nz] at t
    exact t.elim (Ne.symm ne) (Ne.symm rev)
  exact t.elim u v

end ConductorDescent.Interval.Last
