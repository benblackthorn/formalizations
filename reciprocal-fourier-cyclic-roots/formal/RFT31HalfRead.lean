module

public import RFT31HalfCubes
public import RFT31PacketLag

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard

open CongruenceTorus AnchorSlot

variable {u t ω : ℂ} {i : Fin 29} {b : Bool} {p m r : ℕ}

theorem combine (hu : IsPrimitiveRoot u 3) (p : ℕ) (t : ℂ) (j : ℕ) :
    (digits p (3*j) : ℂ) * term u t (3*j) +
    (digits p (3*j+1) : ℂ) * term u t (3*j+1) +
    (digits p (3*j+2) : ℂ) * term u t (3*j+2) =
      t^j * number u (coeff p j) := by
  have h0 : term u t (3*j) = t^j * u^0 := place_value u t j 0 (by decide)
  rw [h0, place_value _ _ j 1 (by decide), place_value _ _ j 2 (by decide)]
  simp only [number, Int.cast_sub, Int.cast_natCast]
  linear_combination ((digits p (3*j+2) : ℂ) * t^j) * triangle hu

theorem group_sum (hu : IsPrimitiveRoot u 3) (p : ℕ) (t : ℂ) :
    (∑ j ∈ Finset.range 5, t^j * number u (coeff p j)) = readAt u t (digits p) := by
  let F := fun i => (digits p i : ℂ) * term u t i
  have hr (m : ℕ) : (∑ j ∈ Finset.range m, t^j * number u (coeff p j)) =
      ∑ j ∈ Finset.range (3*m), F j := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [show 3*(m+1) = 3*m+1+1+1 by omega, Finset.sum_range_succ, ih,
        Finset.sum_range_succ (n := 3*m+1+1), Finset.sum_range_succ (n := 3*m+1),
        Finset.sum_range_succ (n := 3*m), ← combine hu p t m]
      simp only [F, add_assoc]
  exact hr 5

end Legendre.Kary.Signed.Laurent.FourierNewton.ThreePower.Circle.Finite29.HalfGuard
