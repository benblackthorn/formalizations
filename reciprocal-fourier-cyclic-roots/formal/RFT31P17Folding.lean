module

public import RFT31P17Mirror
public import RFT31P17Scalars
import RFT31P17DiffDiagonal
import RFT31P17DiffEF
import RFT31P17DiffFE

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17

variable {R : Type} [CommRing R]

theorem sign_two (h₂ : (2 : R) = 0) (x : R) : -x = x := by
  calc
    _ = -x + 2 * x := by rw [h₂, zero_mul, add_zero]
    _ = _ := by ring

theorem odd_cast (h₂ : (2 : R) = 0) : (13 : R) = 1 := by
  calc
    (13 : R) = 1 + 2 * 6 := by ring
    _ = _ := by rw [h₂, zero_mul, add_zero]

theorem cross_value [IsDomain R] (h₂ : (2 : R) = 0) {y : R} (hy : y ^ 13 = 1) :
    cross y = 0 ∨ cross y = 1 := by
  by_cases he : y = 1
  · left
    subst y
    calc
      _ = (2 : R) * 6 := by unfold cross; ring
      _ = _ := by rw [h₂, zero_mul]
  right
  have h : (y - 1) * (1 + cross y) = 0 := by
    calc
      _ = y ^ 13 - 1 := by unfold cross; ring
      _ = 0 := sub_eq_zero.mpr hy
  have hv := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr he)
  calc
    _ = (1 + cross y) - 1 := by ring
    _ = 1 := by rw [hv, zero_sub, sign_two h₂]

theorem reduced_amplitude (h₂ : (2 : R) = 0) {ξ : R} (hh : ξ + ξ ^ 2 = -1)
    (u : R) {y : R} (hy : y ^ 13 = 1) :
    amplitude ξ u y = ePoly y + u * fPoly y := by
  rw [plus hh u hy, h₂, zero_mul, zero_sub, sign_two h₂]

theorem folded_product (h₂ : (2 : R) = 0) {ξ u v y z : R}
    (hh : ξ + ξ ^ 2 = -1) (hx : ξ ^ 3 = 1) (hu : u * v = 1)
    (hy : y ^ 13 = 1) (hz : z ^ 13 = 1) (hi : y * z = 1) :
    amplitude ξ u y * amplitude (ξ ^ 2) v z = 1 + (u + v) * cross y := by
  rw [reduced_amplitude h₂ hh u hy, reduced_amplitude h₂ (inverse_sum hh hx) v hz,
    mirror_e hy hi, mirror_f hy hi]
  calc
    _ = ePoly y * eMirror y + u * v * (fPoly y * fMirror y) +
        u * (fPoly y * eMirror y) + v * (ePoly y * fMirror y) := by ring
    _ = _ := by rw [hu, one_mul, diagonal h₂ hy, fe h₂ hy, ef h₂ hy]; ring

theorem two_residues [IsDomain R] (h₂ : (2 : R) = 0) {ξ ω u v : R}
    (hh : ξ + ξ ^ 2 = -1) (hx : ξ ^ 3 = 1) (hu : u * v = 1)
    (hw : ω ^ 13 = 1) (k : Time) :
    weight ξ ω u v k = 1 ∨ weight ξ ω u v k = 1 + u + v := by
  have hp (n : ℕ) : (ω ^ n) ^ 13 = 1 := by rw [pow_right_comm, hw, one_pow]
  have hi : ω ^ k.val * ω ^ (26 - k.val) = 1 := by
    rw [← pow_add, Nat.add_sub_of_le k.val_lt.le, show (26 : ℕ) = 13 * 2 from rfl,
      pow_mul, hw, one_pow]
  have h := folded_product h₂ hh hx hu (hp _) (hp _) hi
  change weight ξ ω u v k = _ at h
  rcases cross_value h₂ (hp k.val) with hc | hc
  · exact Or.inl (by rw [h, hc, mul_zero, add_zero])
  · exact Or.inr (by rw [h, hc, mul_one, add_assoc])

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17
