module

public import ConductorDescent.Further.Matrix.Divisors
import Mathlib.Algebra.BigOperators.Fin

/-!
# The exception at four slots

A product of two entries of absolute value at most four cannot have
absolute value fourteen. With more mixed rows, parity and the small
binomial coefficients already suffice.
-/

public section

namespace ConductorDescent.Further.Minors

open Matrix

variable {d : ℤ} {c : ℕ}


private theorem product_range {x y : ℤ} (hx : |x| ≤ 4) (hy : |y| ≤ 4) :
    x*y = -16 ∨ x*y = -12 ∨ x*y = -9 ∨ x*y = -8 ∨ -6 ≤ x*y ∧ x*y ≤ 6 ∨
    x*y = 8 ∨ x*y = 9 ∨ x*y = 12 ∨ x*y = 16 := by
  rw [abs_le] at hx hy
  rcases (show x = -4 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨
    x = 2 ∨ x = 3 ∨ x = 4 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

private theorem two_products (f : Factors d 2 2 2) : d.natAbs ≠ 23 := by
  obtain ⟨x, y, X, Y, eq⟩ := f
  rw [Fin.sum_univ_two] at eq
  have first := product_range (X 0) (Y 0)
  have second := product_range (X 1) (Y 1)
  omega

private theorem table : ∀ u v : Fin 4, 3 ≤ u.val + v.val →
    let a := 3 - u.val
    let b := 3 - v.val
    let n := (u.val + v.val).choose u.val
    n * 2 ^ (a+b) < 23 ∨
      1 ≤ a ∧ 1 ≤ b ∧ (n-1) * 2 ^ (a+b) + (2 ^ a - 1) * (2 ^ b - 1) < 23 := by
  decide

theorem Split.no_twenty_three (h : Split d 3 c) (cross : 1 ≤ c) :
    d.natAbs ≠ 23 := by
  intro eq
  have odd : ¬Even d := fun e => (by decide : ¬Even 23) (eq ▸ e.natAbs)
  by_cases one : c = 1
  · subst c
    have t := h.single odd (by decide)
    omega
  by_cases two : c = 2
  · subst c
    rcases h.two with small | f
    · omega
    exact two_products f eq
  obtain ⟨a, b, u, v, hu, hv, rfl, f⟩ := h
  have t := table ⟨u, by omega⟩ ⟨v, by omega⟩ (show 3 ≤ u + v by omega)
  dsimp only at t
  rw [show 3-u = a by omega, show 3-v = b by omega] at t
  rcases t with s | ⟨ha, hb, s⟩
  · exact (Nat.ne_of_lt (f.size.trans_lt s)) eq
  exact (Nat.ne_of_lt ((f.one_odd odd ha hb).trans_lt s)) eq

end ConductorDescent.Further.Minors
