module

public import RFT41C14SixSignalMoment
public import Mathlib.FieldTheory.Finite.Basic

public section

/- The three distinct nonzero squares are roots of the same monic cubic. No list of the
individual roots is needed. -/
noncomputable section
namespace RF.T41.Fourteen.Rows.Six
open RF.T41.Fourteen.Newton

variable {ψ : ℂ} {r z w : I}

theorem distinct_sq (ne : z ≠ w) (no : z + w ≠ 0) : z^2 ≠ w^2 := by
  intro eq
  apply mul_ne_zero (sub_ne_zero.mpr ne) no
  linear_combination eq

theorem square_monic (nz : z ≠ 0) (nr : r ≠ 0) (diff : z^2 ≠ r^2) :
    z^4 + z^2*r^2 + r^4 = 0 := by
  have ez : z^6=1 := ZMod.pow_card_sub_one_eq_one nz
  have er : r^6=1 := ZMod.pow_card_sub_one_eq_one nr
  apply mul_left_cancel₀ (sub_ne_zero.mpr diff)
  rw [mul_zero]
  linear_combination ez - er

theorem signal_iff (hp : IsPrimitiveRoot ψ 7)
    (nr : r ≠ 0) (nz : z ≠ 0) (nw : w ≠ 0) (zw : z ≠ w)
    (zr : z^2 ≠ r^2) (wr : w^2 ≠ r^2) :
    signal ψ r z + signal ψ r w = 0 ↔ z+w=0 := by
  constructor
  · intro eq
    by_contra no
    have moment := (mul_eq_zero.mp (signal_moment hp eq)).resolve_left no
    have dz := square_monic nz nr zr
    have dw := square_monic nw nr wr
    have total : z^2+w^2+r^2=0 := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr (distinct_sq zw no))
      rw [mul_zero]
      linear_combination dz - dw
    have prod : (z*w)^2 = r^4 := by linear_combination z^2 * total - dz
    have forced : z*w = -2*r^2 := by linear_combination total - moment
    rw [forced] at prod
    apply mul_ne_zero (show (3:I) ≠ 0 by decide) (pow_ne_zero 4 nr)
    linear_combination prod
  · intro e
    have ew : w = -z := by linear_combination e
    subst w
    unfold signal
    rw [show 2*(-z) = -(2*z) by ring, show -z+r = -(z-r) by ring,
      show -z-r = -(z+r) by ring]
    simp only [oddWave,neg_neg]
    ring

end RF.T41.Fourteen.Rows.Six
