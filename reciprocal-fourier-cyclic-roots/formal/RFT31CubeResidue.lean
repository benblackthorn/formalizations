module

public import RFT31CubeStatement
public import RFT31PeelResiduePair

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Diagonal

open CongruenceTorus.ShortRelation
open scoped Classical

variable {s : ℕ} {ρ x y : ℂ}

/-- Over the residue field, 2 would have to be a square. Adding the
norm of 1 gives the impossible isotropic pair with second coordinate 1. -/
theorem not_two (hρ : IsPrimitiveRoot ρ (3 ^ (s+1)))
    (hx : x ∈ palette ρ) : mass x ≠ 2 := by
  intro he
  have hm : mass x + mass 1 = 3 := by rw [he]; norm_num [mass]
  have hi : cut ρ (ρ - 1) (mass x + mass 1) := by rw [hm]; exact reduce_three hρ
  have hp : cut ρ (ρ - 1) ((1 : ℤ) : ℂ) := by
    rw [Int.cast_one]
    exact (split_pair hρ hx (palette ρ).one_mem hi).2
  have hr := reduce_int hρ hp
  rw [Int.cast_one] at hr
  exact one_ne_zero hr

theorem nonzero_left (hρ : IsPrimitiveRoot ρ (3 ^ (s+1))) (hy : y ∈ palette ρ)
    (h : mass x + mass y = 2) : x ≠ 0 := by
  intro hx
  apply not_two hρ hy
  rw [hx, show mass 0 = 0 by simp [mass], zero_add] at h
  exact h

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Diagonal
