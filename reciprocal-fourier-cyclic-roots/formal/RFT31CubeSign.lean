module

public import RFT31CubeSmall
public import RFT31PeelParity

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Diagonal

open CongruenceTorus.ShortRelation
open scoped Classical

variable {s : ℕ} {ρ x y : ℂ}

theorem parallelogram (t x : ℂ) :
    mass (2*t+x) + mass x = 2*(mass t + mass (t+x)) := by
  simp only [mass, map_add, map_mul, map_ofNat]
  ring

/-- The witnesses are T=(z−x)/2 and W=(z+x)/2 = T+x in the whole order. -/
theorem same_sign (hρ : IsPrimitiveRoot ρ (3 ^ (s+1))) (hx : x ∈ palette ρ)
    (mx : mass x = 1) (my : mass y = 1) (h : cut ρ 2 (y - x)) :
    y = x ∨ y = -x := by
  obtain ⟨t, ht, he⟩ := h
  have hy : y = 2*t+x := (sub_eq_iff_eq_add).mp he
  have mp := parallelogram t x
  rw [← hy, my, mx] at mp
  have hh : mass t + mass (t+x) = 1 := by linear_combination (-1/2) * mp
  rcases one s ρ t (t+x) hρ ht ((palette ρ).add_mem ht hx) hh with hz | hz
  · left
    rw [hy, hz, mul_zero, zero_add]
  · right
    rw [hy]
    linear_combination 2 * hz

theorem collapse (hρ : IsPrimitiveRoot ρ (3 ^ (s+1))) (a : ℕ)
    (hx : x ∈ palette ρ) (hy : y ∈ palette ρ) (mx : mass x = 1) (my : mass y = 1)
    (h : cut ρ 2 (lambda ρ s ^ a * y - x)) :
    mass (lambda ρ s ^ a * y) = 3 ^ a ∧
      (lambda ρ s ^ a * y = lambda ρ s ^ a * x ∨
       lambda ρ s ^ a * y = -(lambda ρ s ^ a * x)) := by
  refine ⟨by rw [mass_mul, mass_pow, lambda_mass hρ, my, mul_one], ?_⟩
  rcases same_sign hρ hx mx my (half_difference hρ a hy h) with he | he
  · exact Or.inl (by rw [he])
  · exact Or.inr (by rw [he, mul_neg])

theorem descent : signedDescent := by
  intro s a ρ x y p q hρ hx hy hp hq he hf hl hr
  obtain ⟨mx, my, sx, sy⟩ := two s ρ x y hρ hx hy he
  obtain ⟨z, w, hz, hw, rfl, rfl, hh⟩ := divide s a ρ p q hρ hp hq hf
  obtain ⟨mz, mw, _, _⟩ := two s ρ z w hρ hz hw hh
  obtain ⟨mp, ep⟩ := collapse hρ a hx hz mx mz hl
  obtain ⟨mq, eq⟩ := collapse hρ a hy hw my mw hr
  exact ⟨sx, sy, mx, my, mp, mq, ep, eq⟩

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Diagonal
