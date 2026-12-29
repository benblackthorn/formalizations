module

public import Cyc22PaleyEightNoSpareRepeatAffine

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

namespace Repeated

open FiveCut FourCut

variable {Q : Keys} {z w : F} {t v : Quartet} {L M : F}

/-- Reduce the fourth signed equation using the power sums forced
by the third equation. Neither omission nor frequency is evaluated. -/
theorem Omit.skew (i : Omit Q z t)
    (a : moment Q 1 = 0) (p : moment Q 2 = 8)
    (g : top (phase t) (Repeated.square t) (Repeated.cube t)*M +
      nextAt (phase t) (Repeated.square t) (Repeated.cube t)*L = 0) :
    (8*phase t+4*moment Q 3)*M + (8*phase t-4*moment Q 3)*L = 0 := by
  rw [top,nextAt,i.square,i.cube,i.column,a,p] at g
  linear_combination g -
    ((82*(phase t)^3 + 6*phase t - 2*moment Q 3)*M +
    (-120*(phase t)^3 + 8*phase t + 2*moment Q 3)*L)*(by decide : (11:F) = 0)

theorem third_moment {e m : CentralFold.TripleJets.Labels} (r : Edges e m)
    (h : powerAt (Sites e) m 1 = 0) (k : powerAt (Sites e) m 2 = 0)
    (d : phase t ≠ phase v)
    (a : (8*phase t+4*moment Q 3)*center3 e + (8*phase t-4*moment Q 3)*center3 m = 0)
    (b : (8*phase v+4*moment Q 3)*center3 e + (8*phase v-4*moment Q 3)*center3 m = 0) :
    moment Q 3 = 0 := by
  have f : center3 e = -center3 m := by
    apply mul_left_cancel₀ (mul_ne_zero (by decide : (8:F) ≠ 0) (sub_ne_zero.mpr d))
    linear_combination a - b
  have z : center3 m ≠ 0 := by
    intro u
    exact r.distinct_totals u (by rw [f,u,neg_zero]) h k
  rw [f] at a
  apply mul_left_cancel₀ (mul_ne_zero (by decide : (8:F) ≠ 0) z)
  linear_combination -a

end Repeated

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
