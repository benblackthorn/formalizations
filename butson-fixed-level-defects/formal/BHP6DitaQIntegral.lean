module

public import Mathlib.Basic.Complex.Basic

import BHP6DitaQTrace

public section

noncomputable section

namespace BHP6.Dita.Torsion
open Complex
open scoped ComplexConjugate

theorem abs_power (a : ℤ) (n : ℕ) : (a^n).natAbs = a.natAbs^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Int.natAbs_mul, ih, pow_succ]

theorem reduced_den (q : ℚ) (n : ℕ) (h : (q.den : ℤ) ∣ q.num^n) : q.den = 1 := by
  obtain ⟨y,hy⟩ := h
  have d : q.den ∣ q.num.natAbs^n := by
    refine ⟨y.natAbs, ?_⟩
    have e := congrArg Int.natAbs hy
    rw [abs_power, Int.natAbs_mul] at e
    exact e
  have g : Nat.gcd (q.num.natAbs^n) q.den = 1 := q.reduced.pow_left n
  have w : q.den ∣ Nat.gcd (q.num.natAbs^n) q.den := Nat.dvd_gcd d dvd_rfl
  rw [g] at w
  exact Nat.eq_one_of_dvd_one w

theorem integer_trace {z : ℂ} (hu : z * conj z = 1) (q : ℚ)
    (e : z + conj z = (q : ℂ)) (m : ℕ) (hm : 0 < m) (hz : z^m = 1) :
    ∃ a : ℤ, (a : ℂ) = z + conj z := by
  have nz : (q.den : ℂ) ≠ 0 := by exact_mod_cast q.den_nz
  have line : (q.den : ℂ) * (z + conj z) = (q.num : ℂ) := by
    rw [mul_comm, e, Rat.cast_def]
    exact div_mul_cancel₀ _ nz
  cases m with
  | zero => exact False.elim ((Nat.lt_irrefl 0) hm)
  | succ n =>
    have one := reduced_den q (n+1) (divides hu q.num q.den line n hz)
    refine ⟨q.num, ?_⟩
    rw [e, Rat.cast_def, one]
    simp

end BHP6.Dita.Torsion
