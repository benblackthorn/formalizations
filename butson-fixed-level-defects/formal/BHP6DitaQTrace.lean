module

public import Mathlib.Basic.Complex.Basic

import Mathlib.Tactic.LinearCombination

public section

noncomputable section

namespace BHP6.Dita.Torsion
open Complex
open scoped ComplexConjugate

/-- Sum of the `n`th power and its conjugate for the torsion recurrence. -/
def tr (z : ℂ) (n : ℕ) : ℂ := z^n + (conj z)^n

theorem recurrence {z : ℂ} (hu : z * conj z = 1) (n : ℕ) :
    tr z (n+2) = (z + conj z) * tr z (n+1) - tr z n := by
  calc
    _ = (z + conj z) * tr z (n+1) - (z * conj z) * tr z n := by
      unfold tr
      rw [pow_succ z (n+1), pow_succ (conj z) (n+1), pow_succ z n, pow_succ (conj z) n]
      ring
    _ = _ := by rw [hu, one_mul]

theorem monic_residue {z : ℂ} (hu : z * conj z = 1) (a : ℤ) (b : ℕ)
    (he : (b : ℂ) * (z + conj z) = (a : ℂ)) (n : ℕ) :
    ∃ x y : ℤ, (b : ℂ)^n * tr z n = (x : ℂ) ∧
      (b : ℂ)^(n+1) * tr z (n+1) = (a : ℂ)^(n+1) + (b : ℂ) * (y : ℂ) := by
  induction n with
  | zero =>
    refine ⟨2,0,?_,?_⟩
    · norm_num [tr]
    · simpa [tr] using he
  | succ n ih =>
    obtain ⟨x,y,hx,hy⟩ := ih
    refine ⟨a^(n+1)+(b : ℤ)*y, a*y-(b : ℤ)*x, ?_, ?_⟩
    · push_cast
      exact hy
    · calc
        _ = ((b : ℂ)*(z + conj z)) * ((b : ℂ)^(n+1) * tr z (n+1)) -
            (b : ℂ)^2 * ((b : ℂ)^n * tr z n) := by
              rw [recurrence hu n, pow_succ (b : ℂ) (n+1), pow_succ (b : ℂ) n]
              ring
        _ = _ := by
          rw [he, hy, hx]
          push_cast
          rw [pow_succ (a : ℂ) (n+1)]
          ring

theorem divides {z : ℂ} (hu : z * conj z = 1) (a : ℤ) (b : ℕ)
    (he : (b : ℂ) * (z + conj z) = (a : ℂ)) (n : ℕ) (hz : z^(n+1) = 1) :
    (b : ℤ) ∣ a^(n+1) := by
  obtain ⟨_,y,_,hy⟩ := monic_residue hu a b he n
  have hh : (conj z)^(n+1) = 1 := by rw [← map_pow, hz, map_one]
  unfold tr at hy
  rw [hz, hh, pow_succ (b : ℂ) n] at hy
  have e : (a : ℂ)^(n+1) = (b : ℂ) * ((b : ℂ)^n * 2 - (y : ℂ)) := by
    linear_combination (-1 : ℂ) * hy
  refine ⟨(b : ℤ)^n * 2 - y, ?_⟩
  exact_mod_cast e

end BHP6.Dita.Torsion
