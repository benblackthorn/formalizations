module

public import Cyc22EraseSplitTop

import Mathlib.Algebra.Field.ZMod

public section

attribute [local instance] Legendre.Kary.Signed.C22PrimeNewton.primeFact

/- The ten-through-five coefficients of a centered cubic times a
   monic quartic square minus a scalar multiple of that cubic. -/
noncomputable section
namespace Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic
open scoped BigOperators Classical
open Dyad

theorem gap (A B u v w z r : F)
    (zero : ∀ x : F, (x^3 + A*x + B) * ((x^4 + u*x^3 + v*x^2 + w*x + z)^2 - r) = 0) :
    A = 0 ∧ B = 0 := by
  let c0 := z^2-r
  let c1 := 2*z*w
  let c2 := w^2+2*z*v
  let c3 := 2*z*u+2*w*v
  let c4 := v^2+2*z+2*w*u
  let c5 := 2*u*v+2*w
  let c6 := u^2+2*v
  let c7 := 2*u
  have rows := top_six (B*c0) (B*c1+A*c0) (B*c2+A*c1)
    (B*c3+A*c2+c0) (B*c4+A*c3+c1) (B*c5+A*c4+c2)
    (B*c6+A*c5+c3) (B*c7+A*c6+c4) (B+A*c7+c5) (A+c6) c7 1 (by
      intro x
      rw [← zero x]
      simp only [c0,c1,c2,c3,c4,c5,c6,c7]
      ring)
  obtain ⟨h10,h9,h8,h7,h6,h5⟩ := rows
  have hu : u = 0 := (mul_eq_zero.mp (show 2*u = 0 from h10)).resolve_left (by decide)
  simp only [c2,c3,c4,c5,c6,c7,hu,zero_pow (by decide : 2 ≠ 0),zero_mul,mul_zero,
    add_zero,zero_add] at h9 h8 h7 h6 h5
  have ha : A = -(2*v) := by
    calc
      _ = A + 2*v - 2*v := by ring
      _ = _ := by rw [h9,zero_sub]
  have hb : B = -(2*w) := by
    calc
      _ = B + 2*w - 2*w := by ring
      _ = _ := by rw [h8,zero_sub]
  rw [ha] at h7
  rw [ha,hb] at h6 h5
  have hz : 2*z - 3*v^2 = 0 := by
    calc
      _ = -(2*v)*(2*v) + (v^2+2*z) := by ring
      _ = 0 := h7
  have product : (-6:F)*(v*w) = 0 := by
    calc
      _ = -(2*w)*(2*v) + -(2*v)*(2*w) + 2*w*v := by ring
      _ = 0 := h6
  have last : (-3:F)*w^2 + (-5:F)*v^3 = 0 := by
    calc
      _ = (-(2*w)*(2*w) + -(2*v)*(v^2+2*z) + (w^2+2*z*v)) +
        v*(2*z-3*v^2) := by ring
      _ = 0 := by rw [h5,hz]; ring
  have vw := (mul_eq_zero.mp product).resolve_left (show (-6:F) ≠ 0 by decide)
  have both : v = 0 ∧ w = 0 := by
    rcases mul_eq_zero.mp vw with hv | hw
    · refine ⟨hv,?_⟩
      by_contra notzero
      apply mul_ne_zero (show (-3:F) ≠ 0 by decide) (pow_ne_zero 2 notzero)
      simpa [hv] using last
    · refine ⟨?_,hw⟩
      by_contra notzero
      apply mul_ne_zero (show (-5:F) ≠ 0 by decide) (pow_ne_zero 3 notzero)
      simpa [hw] using last
  simp [ha,hb,both.1,both.2]

end Cyc22.LengthInterface.Erasure.Moving.Patch.Support.Flags.Split.Quartic
end
