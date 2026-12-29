module

public import RFT31P17Template
import RFT31RigidHistogram

public section

namespace Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17

variable {R : Type} [CommRing R]

/-- Polynomial in the time variable for one band of family 17. -/
abbrev band (a b u y : R) : R :=
  1 + a * y ^ 2 + b * y ^ 5 + a * y ^ 6 +
    u * (y + y ^ 3 + a * y ^ 4 + a * y ^ 7 + b * y ^ 8 + y ^ 9 +
      a * y ^ 10 + a * y ^ 11 + a * y ^ 12)

/-- Sum of the powers at positions two, five and six. -/
abbrev ePoly (y : R) := y ^ 2 + y ^ 5 + y ^ 6
/-- Sum of six powers at the second set of positions. -/
abbrev fPoly (y : R) := y ^ 4 + y ^ 7 + y ^ 8 + y ^ 10 + y ^ 11 + y ^ 12

/-- The literal two halves, still in the original time order. -/
theorem expand (ξ u y : R) :
    amplitude ξ u y = band ξ (ξ ^ 2) u y + y ^ 13 * band (ξ ^ 2) ξ u y := by
  let f (j : Time) := sample ξ u j * y ^ j.val
  have h : RigidTrace.accumulate (fun j => f j) 26 = ∑ j : Time, f j := by
    rw [RigidTrace.accumulate_eq, Finset.sum_range]
    refine Fintype.sum_equiv (ZMod.finEquiv 26).toEquiv _ _ ?_
    intro i
    exact congrArg f (ZMod.natCast_zmod_val ((ZMod.finEquiv 26) i))
  change (∑ j : Time, f j) = _
  rw [← h]
  change 0 +
    ξ ^ 0 * 1 * y ^ 0 + ξ ^ 0 * u * y ^ 1 + ξ ^ 1 * 1 * y ^ 2 +
    ξ ^ 0 * u * y ^ 3 + ξ ^ 1 * u * y ^ 4 + ξ ^ 2 * 1 * y ^ 5 +
    ξ ^ 1 * 1 * y ^ 6 + ξ ^ 1 * u * y ^ 7 + ξ ^ 2 * u * y ^ 8 +
    ξ ^ 0 * u * y ^ 9 + ξ ^ 1 * u * y ^ 10 + ξ ^ 1 * u * y ^ 11 +
    ξ ^ 1 * u * y ^ 12 + ξ ^ 0 * 1 * y ^ 13 + ξ ^ 0 * u * y ^ 14 +
    ξ ^ 2 * 1 * y ^ 15 + ξ ^ 0 * u * y ^ 16 + ξ ^ 2 * u * y ^ 17 +
    ξ ^ 1 * 1 * y ^ 18 + ξ ^ 2 * 1 * y ^ 19 + ξ ^ 2 * u * y ^ 20 +
    ξ ^ 1 * u * y ^ 21 + ξ ^ 0 * u * y ^ 22 + ξ ^ 2 * u * y ^ 23 +
    ξ ^ 2 * u * y ^ 24 + ξ ^ 2 * u * y ^ 25 = _
  unfold band
  ring

theorem plus {ξ : R} (hξ : ξ + ξ ^ 2 = -1) (u : R) {y : R} (hy : y ^ 13 = 1) :
    amplitude ξ u y =
      2 * (1 + u * (y + y ^ 3 + y ^ 9)) - (ePoly y + u * fPoly y) := by
  rw [expand, hy]
  calc
    _ = 2 * (1 + u * (y + y ^ 3 + y ^ 9)) +
        (ξ + ξ ^ 2) * (ePoly y + u * fPoly y) := by
      unfold band ePoly fPoly
      ring
    _ = _ := by rw [hξ]; ring

theorem minus (ξ u : R) : amplitude ξ u (-1) = 3 * (ξ - ξ ^ 2) := by
  rw [expand]
  unfold band
  ring

theorem constant_term {ξ : R} (hξ : ξ + ξ ^ 2 = -1) (u : R) :
    amplitude ξ u 1 = -1 := by
  rw [plus hξ u (one_pow 13)]
  unfold ePoly fPoly
  ring

end Legendre.Kary.Signed.Laurent.FourierNewton.NinthRoster.P17
