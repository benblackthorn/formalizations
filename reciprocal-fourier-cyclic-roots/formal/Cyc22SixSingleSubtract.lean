module

public import Cyc22SixSingleCorrection
public import Cyc22SixSinglePeriod

/-! Subtract the actual unshared-frequency equation, not an extrapolated period. -/

public section

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

variable (q : C22ProjectiveRoot) {M D : Finset F} {y k l t : F} {C : F → ℂ} {b : ℂ}

/-- Residual error corrected by one and twice the weighted gap wave. -/
@[expose] noncomputable def slope (q : C22ProjectiveRoot) (M D : Finset F)
    (y k l : F) (C : F → ℂ) (b : ℂ) : ℂ :=
  residueError q M D y k C b l + 1 + 2*b*capWave q (l*k)

private theorem at_gap (hl : l ≠ 0) (ho : OldEquations q M D y k l C b)
    (ht : Missing M y k t) :
    residueError q M D y k C b 0 + slope q M D y k l C b * capWave q (l*t) =
      price q D l t + 2*b * price q D l (k+t) := by
  calc
    _ = (residueError q M D y k C b 0 +
          residueError q M D y k C b l * capWave q (l*t)) +
          capWave q (l*t) + 2*b*(capWave q (l*k) * capWave q (l*t)) := by
      unfold slope
      ring
    _ = _ := by
      rw [projected_line q hl ho ht, ← capWave_add, ← mul_add]
      unfold price
      ring

private theorem at_extra (hl : l ≠ 0) (hoff : y+k ∉ M) (hc : D.card = 4)
    (ho : OldEquations q M D y k l C b) :
    residueError q M D y k C b 0 + slope q M D y k l C b * capWave q (l*(-k)) =
      price q D l (-k) - b := by
  have hs : residueError q M D y k C b 0 +
      residueError q M D y k C b l * capWave q (l*(-k)) = moment q D (-k) - 3*b := by
    rw [minority_correction hl hoff hc ho]
    ring
  have hw : capWave q (l*k) * capWave q (l*(-k)) = 1 := by
    rw [← capWave_add, ← mul_add, add_neg_cancel, mul_zero, capWave_zero]
  calc
    _ = (residueError q M D y k C b 0 +
          residueError q M D y k C b l * capWave q (l*(-k))) +
          capWave q (l*(-k)) + 2*b*(capWave q (l*k) * capWave q (l*(-k))) := by
      unfold slope
      ring
    _ = _ := by rw [hs, hw, price]; ring

theorem subtract_at_gap (hl : l ≠ 0) (hoff : y+k ∉ M) (hc : D.card = 4)
    (ho : OldEquations q M D y k l C b) (ht : Missing M y k t) :
    slope q M D y k l C b * (capWave q (l*t) - capWave q (l*(-k))) =
      (price q D l t - price q D l (-k)) + b * (2*price q D l (k+t)+1) := by
  let a := residueError q M D y k C b 0
  calc
    _ = (a + slope q M D y k l C b * capWave q (l*t)) -
        (a + slope q M D y k l C b * capWave q (l*(-k))) := by ring
    _ = _ := by
      unfold a
      rw [at_gap q hl ho ht, at_extra q hl hoff hc ho]
      ring

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle

end
