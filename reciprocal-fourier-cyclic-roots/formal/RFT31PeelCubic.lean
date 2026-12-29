module

public import RFT31PeelResidue

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower

variable {ρ δ ε x y u v : ℂ} {s : ℕ}

theorem third_root (hρ : IsPrimitiveRoot ρ (3 ^ (s+1))) :
    IsPrimitiveRoot (third ρ s) 3 :=
  IsPrimitiveRoot.pow (pow_pos (by decide) _) hρ (pow_succ 3 s)

theorem triangle (hu : IsPrimitiveRoot u 3) : 1 + u + u ^ 2 = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr (hu.ne_one (by decide)))
  rw [mul_zero]
  linear_combination hu.pow_eq_one

theorem third_mem (ρ : ℂ) (s : ℕ) : third ρ s ∈ palette ρ :=
  (palette ρ).pow_mem (color ρ) _

theorem lambda_square (hρ : IsPrimitiveRoot ρ (3 ^ (s+1))) :
    lambda ρ s ^ 2 = -3 := by
  let u := third ρ s
  have ht := triangle (third_root hρ)
  change 1 + u + u ^ 2 = 0 at ht
  change (u - u ^ 2) ^ 2 = -3
  linear_combination (u ^ 2 - 3*u + 3) * ht

theorem reduce_three (hρ : IsPrimitiveRoot ρ (3 ^ (s+1))) :
    cut ρ (ρ - 1) 3 := by
  let u := third ρ s
  have ht : 1 + u + u ^ 2 = 0 := triangle (third_root hρ)
  have hu : cut ρ (ρ - 1) (u - 1) := cut.pow (color ρ) (cut.self _ _) _
  have h2 : (2 : ℂ) ∈ palette ρ := by simp
  have he : (3 : ℂ) = (u - 1) * -(u + 2) := by linear_combination ht
  rw [he]
  exact hu.mul ((palette ρ).neg_mem ((palette ρ).add_mem (third_mem ρ s) h2))

theorem lift_zero (hρ : IsPrimitiveRoot ρ (3 ^ (s+1))) {m : ℤ}
    (hm : (m : ZMod 3) = 0) : cut ρ (ρ - 1) (m : ℂ) := by
  obtain ⟨k, hk⟩ := (CharP.intCast_eq_zero_iff (ZMod 3) 3 m).mp hm
  rw [hk, Int.cast_mul, Int.cast_natCast, Nat.cast_ofNat]
  exact (reduce_three hρ).mul (intCast_mem (palette ρ) k)

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower
