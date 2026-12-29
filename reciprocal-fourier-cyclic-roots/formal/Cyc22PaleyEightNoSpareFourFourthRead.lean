module

public import Cyc22PaleyEightNoSpareFourSpine

import Mathlib.Algebra.BigOperators.Ring.Finset

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace FourCut

open FiveCut

/-- Coefficients in the three surviving even powers of the chosen
row key. The signed mark d is not replaced by its square. -/
abbrev z₀ (q e : F) := 4*(3*q^2+3*e)
/-- Quadratic displacement expression in the four-cut moment constraints. -/
abbrev z₂ (d q u e : F) :=
  84*d^2*q - 28*d*u + 36*(3*q^2+3*e) + 5*(3*q^2+4*e)
/-- Quartic displacement expression in the four-cut moment constraints. -/
abbrev z₄ (d q u e : F) :=
  6*d^4 + 378*d^2*q - 4*d*u + 81*(3*q^2+3*e) - (3*q^2+4*e)

theorem fourth_at (t : Quartet) (d x : F) :
    (polyAt t spine d x).coeff 4 =
      z₀ (FiveCut.profile t).q (FiveCut.profile t).e * weight spine x +
      z₂ d (FiveCut.profile t).q (FiveCut.profile t).u (FiveCut.profile t).e *
        (x^2 * weight spine x) +
      z₄ d (FiveCut.profile t).q (FiveCut.profile t).u (FiveCut.profile t).e *
        (x^4 * weight spine x) := by
  rw [value_at,term4,spine_q,spine_u,spine_e]
  unfold z₀ z₂ z₄
  ring

theorem fourth_diff (d u e : F) :
    z₂ d (2*d^2) u e - z₄ d (2*d^2) u e = 5*d^4-2*d*u-e := by
  unfold z₂ z₄
  linear_combination (-97*d^4-2*d*u-10*e)*(by decide : (11:F) = 0)

theorem fourth_read {Y : Keys} {t : Quartet} {d : F}
    (h : Marked Y spine t d)
    (z : powerAt Y spine 0 = 0) (ne : powerAt Y spine 2 ≠ 0)
    (v : powerAt Y spine 4 = -powerAt Y spine 2)
    (q : (FiveCut.profile t).q = 2*d^2) :
    5*d^4-2*d*(FiveCut.profile t).u-(FiveCut.profile t).e = 0 := by
  have b := h 4 (by decide)
  simp only [fourth_at,Finset.sum_add_distrib,← Finset.mul_sum] at b
  simp only [powerAt,pow_zero,one_mul] at z v
  rw [z,v,mul_zero,zero_add,mul_neg,← sub_eq_add_neg,← sub_mul] at b
  change (z₂ d (FiveCut.profile t).q (FiveCut.profile t).u (FiveCut.profile t).e -
    z₄ d (FiveCut.profile t).q (FiveCut.profile t).u (FiveCut.profile t).e) *
      powerAt Y spine 2 = 0 at b
  rw [q,fourth_diff] at b
  exact (mul_eq_zero.mp b).resolve_right ne

end FourCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
