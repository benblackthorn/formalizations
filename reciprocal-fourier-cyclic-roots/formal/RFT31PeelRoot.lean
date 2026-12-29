module

public import RFT31PeelLadder

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower

variable {ρ δ ε x y u v : ℂ} {s : ℕ}

theorem third_star (hu : IsPrimitiveRoot u 3) : (starRingEnd ℂ) u = u ^ 2 := by
  apply mul_left_cancel₀ (hu.ne_zero (by decide))
  change mass u = _
  rw [unit_mass hu (by decide), ← pow_succ']
  exact hu.pow_eq_one.symm

theorem lambda_star (hρ : IsPrimitiveRoot ρ (3 ^ (s+1))) :
    (starRingEnd ℂ) (lambda ρ s) = -lambda ρ s := by
  let u := third ρ s
  have hu : IsPrimitiveRoot u 3 := third_root hρ
  have hv : (u ^ 2)^2 = u := by
    calc
      _ = u^3 * u := by ring
      _ = u := by rw [hu.pow_eq_one, one_mul]
  change (starRingEnd ℂ) (u - u ^ 2) = -(u - u ^ 2)
  rw [map_sub, map_pow (starRingEnd ℂ) u 2, third_star hu, hv, neg_sub]

theorem lambda_mass (hρ : IsPrimitiveRoot ρ (3 ^ (s+1))) :
    mass (lambda ρ s) = 3 := by
  rw [mass, lambda_star hρ, mul_neg, ← sq, lambda_square hρ, neg_neg]

theorem mass_pow (x : ℂ) (m : ℕ) : mass (x ^ m) = mass x ^ m := by
  rw [mass, map_pow, mass, mul_pow]

theorem divide : exactDivision := by
  intro s a ρ x y hρ hx hy h
  have hr := remove_pow hρ (pow_ne_zero _ (by decide)) (remove_lambda hρ) a
  have ht : (2 : ℂ) ∈ palette ρ := by simp
  apply hr.2.2 x y 2 hx hy ht
  rw [h, mass_pow, lambda_mass hρ, mul_comm]

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower
