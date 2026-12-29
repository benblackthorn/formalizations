module

public import RFT31CyclicTerm
import RFT31P17Scalars

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.CyclicFibre

open P17

variable {ξ u v : ℂ} {h : Time}

/-- On the two signed rows all changed heights cancel because their
three color-difference counts are equal. -/
theorem ordinary_sum (hξ : IsPrimitiveRoot ξ 3) (hu : u * v = 1)
    (hc : ordinary h) : lag ξ u v h + lag ξ v u h = -2 := by
  obtain ⟨a0, a1, a2, b0, b1, b2⟩ := hc
  rw [pooled_by_cell hξ.pow_eq_one hu, Fintype.sum_prod_type, Fintype.sum_bool,
    Fin.sum_univ_three, Fin.sum_univ_three, a0, a1, a2, b0, b1, b2]
  calc
    _ = 2 * (4 + 5 * (ξ + ξ ^ 2)) + 4 * (u + v) * (1 + (ξ + ξ ^ 2)) := by
      norm_num [cell]; ring
    _ = -2 := by rw [third_scalar hξ]; ring

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.CyclicFibre
