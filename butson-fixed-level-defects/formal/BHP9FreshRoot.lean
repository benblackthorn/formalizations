module

public import BHP9FreshData
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

public section

namespace BHP9.Fresh
open scoped ComplexConjugate

private theorem sq_three : (((Real.sqrt 3 : ℝ) : ℂ))^2 = 3 := by
  simpa only [pow_two, Complex.ofReal_mul, Complex.ofReal_ofNat] using
    congrArg (fun r : ℝ => (r : ℂ)) (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3))

theorem z_two : z^2 = (1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2 := by
  let r := ((Real.sqrt 3 : ℝ) : ℂ)
  have h : r^2 = 3 := sq_three
  change ((r+Complex.I)/2)^2 = (1+r*Complex.I)/2
  calc
    _ = (r^2+2*r*Complex.I+Complex.I^2)/4 := by ring
    _ = _ := by rw [h, Complex.I_sq]; ring

theorem z_three : z^3 = Complex.I := by
  let r := ((Real.sqrt 3 : ℝ) : ℂ)
  have h : r^2 = 3 := sq_three
  change ((r+Complex.I)/2)^3 = Complex.I
  calc
    _ = (r*r^2+3*r^2*Complex.I+3*r*Complex.I^2+Complex.I^2*Complex.I)/8 := by ring
    _ = _ := by rw [h, Complex.I_sq]; ring

theorem z_four : z^4 = z^2 - 1 := by
  calc
    _ = z^3*z := by ring
    _ = ((Real.sqrt 3 : ℂ)*Complex.I+Complex.I^2)/2 := by
      rw [z_three]
      unfold z BHP9.Printed.root
      ring
    _ = _ := by rw [Complex.I_sq, z_two]; ring

theorem z_six : z^6 = -1 := by
  calc
    _ = (z^3)^2 := by ring
    _ = _ := by rw [z_three, Complex.I_sq]

theorem z_twelve : z^12 = 1 := by
  calc
    _ = (z^6)^2 := by ring
    _ = _ := by rw [z_six]; norm_num

theorem z_reduce (n : ℕ) : z^n = z^(n%12) := by
  calc
    _ = z^(n%12+12*(n/12)) := congrArg (fun j : ℕ => z^j) (Nat.mod_add_div n 12).symm
    _ = _ := by rw [pow_add, pow_mul, z_twelve, one_pow, mul_one]

theorem primitive : IsPrimitiveRoot z 12 := by
  have n6 : z^6 ≠ 1 := by rw [z_six]; norm_num
  have n4 : z^4 ≠ 1 := by
    intro h
    have e : z^2 = -1 := by
      calc
        _ = z^4 * z^2 := by rw [h, one_mul]
        _ = z^6 := by ring
        _ = -1 := z_six
    rw [z_four, e] at h
    norm_num at h
  have test : ∀ a : Fin 12, a.val = 0 ∨
      ∃ j : Fin 7, a.val * j.val % 12 = 4 ∨ a.val * j.val % 12 = 6 := by decide
  refine ⟨z_twelve, ?_⟩
  intro n hn
  rw [z_reduce n] at hn
  rcases test ⟨n%12, Nat.mod_lt n (by decide)⟩ with h | ⟨j,h⟩
  · exact Nat.dvd_of_mod_eq_zero h
  · change (n%12)*j.val%12 = 4 ∨ (n%12)*j.val%12 = 6 at h
    have e : z^((n%12)*j.val%12) = 1 := by
      rw [← z_reduce ((n%12)*j.val), pow_mul, hn, one_pow]
    rcases h with h | h
    · rw [h] at e
      exact (n4 e).elim
    · rw [h] at e
      exact (n6 e).elim

theorem z_conj : conj z = z-z^3 := by
  rw [z_three]
  unfold z BHP9.Printed.root
  rw [map_div₀, map_add, Complex.conj_ofReal, Complex.conj_I, Complex.conj_ofNat]
  ring

theorem z_flat : z * conj z = 1 := by
  rw [z_conj]
  calc
    _ = z^2-z^4 := by ring
    _ = _ := by rw [z_four]; ring

theorem powers (i j : Site) : H i j ^ 12 = 1 := by
  change (z ^ digit i j) ^ 12 = 1
  rw [← pow_mul, Nat.mul_comm (digit i j) 12, pow_mul, z_twelve, one_pow]

theorem flat (i j : Site) : H i j * conj (H i j) = 1 := by
  change z ^ digit i j * conj (z ^ digit i j) = 1
  rw [map_pow, ← mul_pow, z_flat, one_pow]

end BHP9.Fresh
