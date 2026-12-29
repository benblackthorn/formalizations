module

public import RFT31CubeOperations
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Diagonal

open CongruenceTorus.ShortRelation
open scoped Classical

variable {s : ℕ} {ρ x y : ℂ}

theorem value_singleton (a : ℤ) {z : ℂ} (hz : z ^ (3 ^ (s+1)) = 1) :
    value (singleton s a z hz) = (a : ℂ) * z := by
  simp [value, weighted, singleton]

theorem value_scalar (s : ℕ) (a : ℤ) : value (scalar s a) = (a : ℂ) := by
  rw [scalar, value_singleton, mul_one]

theorem value_add (e f : Packet s) : value (add e f) = value e + value f := by
  simp [value, weighted, add, Finset.sum_disjSum]

theorem value_product (e f : Packet s) : value (product e f) = value e * value f := by
  change (∑ p ∈ e.support ×ˢ f.support, ((e.coeff p.1 * f.coeff p.2 : ℤ) : ℂ) *
    (e.phase p.1 * f.phase p.2)) = _
  rw [Finset.sum_product]
  unfold value weighted
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [Int.cast_mul]
  ring

theorem value_conjugate (e : Packet s) :
    value (conjugate e) = (starRingEnd ℂ) (value e) := by
  simp only [value, weighted, conjugate, map_sum, map_mul, map_intCast]

theorem value_square (e : Packet s) : value (square e) = mass (value e) := by
  rw [square, value_product, value_conjugate]

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Diagonal
