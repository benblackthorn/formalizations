module

public import RFT31PeelUnits
import Mathlib.Data.Nat.GCD.Basic

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower

variable {ρ δ ε x y u v : ℂ} {s : ℕ}

theorem roots_mem {N : ℕ} [NeZero N] (hρ : IsPrimitiveRoot ρ N) (hx : x ^ N = 1) :
    x ∈ palette ρ := by
  obtain ⟨i, _, rfl⟩ := hρ.eq_pow_of_pow_eq_one hx
  exact (palette ρ).pow_mem (color ρ) _

theorem same_palette {N : ℕ} [NeZero N] (hρ : IsPrimitiveRoot ρ N)
    (hx : IsPrimitiveRoot x N) : palette x = palette ρ :=
  le_antisymm
    (Subring.closure_le.mpr (Set.singleton_subset_iff.mpr (roots_mem hρ hx.pow_eq_one)))
    (Subring.closure_le.mpr (Set.singleton_subset_iff.mpr (roots_mem hx hρ.pow_eq_one)))

/-- Below the top level, each of the three factors lifts to a generator
of the *same* full order. -/
theorem twist {r : ℕ} (hr : r < s) (hx : IsPrimitiveRoot x (3 ^ (s+1))) (j : ℕ) :
    ∃ z : ℂ, IsPrimitiveRoot z (3 ^ (s+1)) ∧
      z ^ (3 ^ r) = x ^ (3 ^ r) * third x s ^ j := by
  have hd : 3 ∣ 3 ^ (s-r) * j :=
    dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega : s-r ≠ 0)) _
  have hc : Nat.Coprime (1 + 3 ^ (s-r) * j) 3 := by
    obtain ⟨k, hk⟩ := hd
    rw [hk]
    exact (Nat.coprime_add_mul_left_left 1 3 k).mpr (Nat.coprime_one_left _)
  refine ⟨x ^ (1 + 3 ^ (s-r) * j), hx.pow_of_coprime _ (hc.pow_right _), ?_⟩
  rw [pow_add, pow_one, mul_pow, ← pow_mul x (3 ^ (s-r) * j),
    Nat.mul_right_comm, ← pow_add (3 : ℕ), Nat.sub_add_cancel hr.le, pow_mul x]

theorem factor (hu : IsPrimitiveRoot u 3) (y : ℂ) :
    (y - 1) * (y*u - 1) * (y*u^2 - 1) = y^3 - 1 := by
  linear_combination (y^3-y^2) * hu.pow_eq_one + (y-y^2) * triangle hu

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower
