module

public import RFT31CyclicHistogram
import RFT31RigidFourier

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.CyclicFibre

open P17

variable {ξ u v : ℂ} {h : Time}

/-- Cube-root factor times two or the sum of the two parameters, according to the bit. -/
noncomputable abbrev cell (ξ u v : ℂ) (r : Bool × Fin 3) :=
  ξ ^ r.2.val * (if r.1 then 2 else u + v)

theorem bit_sum (hu : u * v = 1) (i j : Time) :
    bit u i * bit v j + bit v i * bit u j =
      (if (raised i == raised j) then 2 else u + v) := by
  have hv : v * u = 1 := (mul_comm v u).trans hu
  cases hi : raised i <;> cases hj : raised j <;>
    simp [bit, hi, hj, hu, hv] <;> ring

theorem pooled_term (hξ : ξ ^ 3 = 1) (hu : u * v = 1) (h j : Time) :
    sample ξ u (j + h) * sample (ξ ^ 2) v j +
      sample ξ v (j + h) * sample (ξ ^ 2) u j = cell ξ u v (slot h j) := by
  have hd : ξ ^ (slot h j).2.val = ξ ^ digit (j+h) * (ξ ^ 2) ^ digit j := by
    change ξ ^ ((digit (j + h) + 2 * digit j) % 3) = _
    rw [RigidTrace.periodic_power hξ, pow_add, pow_mul]
  unfold cell
  rw [hd]
  change _ = _ * (if (raised (j + h) == raised j) then 2 else u + v)
  rw [← bit_sum hu]
  unfold sample
  ring

theorem pooled_by_cell (hξ : ξ ^ 3 = 1) (hu : u * v = 1) (h : Time) :
    lag ξ u v h + lag ξ v u h = ∑ r, (count h r : ℂ) * cell ξ u v r := by
  rw [lag, lag, ← Finset.sum_add_distrib, ← regroup]
  exact Finset.sum_congr rfl fun j _ => pooled_term hξ hu h j

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.CyclicFibre
