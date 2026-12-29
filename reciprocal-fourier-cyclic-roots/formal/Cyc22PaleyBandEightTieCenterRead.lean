module

public import Cyc22PaleyBandEightTieFifth
import Mathlib.Algebra.Polynomial.Coeff

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFour

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix SevenFive

open Polynomial

open BandSeven.Parity

private theorem fourth_read (s a e f u w : F) :
    (1 + C 2*(C u*X+C (w-s*u))*poly4 (-s) a e f).coeff 4 = 2*w := by
  have he : (1 + C 2*(C u*X+C (w-s*u))*poly4 (-s) a e f) =
      C (2*u)*X^5 + C (2*w)*X^4 + C (2*(u*a+(w-s*u)*s))*X^3 +
      C (2*(u*e+(w-s*u)*a))*X^2 + C (2*(u*f+(w-s*u)*e))*X +
      C (1+2*(w-s*u)*f) := by
    simp only [poly4,map_add,map_mul,map_sub,map_neg,map_ofNat,map_one]
    ring
  rw [he]
  simp [-map_mul,-map_sub,-map_add,-map_neg]

private theorem fourth_pow (e z : F) :
    (C e*(X-C z)^5).coeff 4 = -5*e*z := by
  have he : C e*(X-C z)^5 =
      C e*X^5 + C (-5*e*z)*X^4 + C (10*e*z^2)*X^3 + C (-10*e*z^3)*X^2 +
        C (5*e*z^4)*X + C (-e*z^5) := by
    simp only [map_mul,map_neg,map_pow,map_ofNat]
    ring
  rw [he]
  simp [-map_mul,-map_neg,-map_pow]

theorem forced_center {h : Three} {n c : Panel} {z e : F}
    (hs : h.total = 0) (hd : Disjoint h.sites n.points)
    (hc : c.points = (h.sites ∪ n.points)ᶜ)
    (h₁ : tide h n.points 1 = 0) (h₃ : tide h n.points 3 = 0)
    (he : e = 1 ∨ e = -1) (hm : color h n c = C e*(X-C z)^5) : z = 0 := by
  have hn : e ≠ 0 := by rcases he with rfl|rfl <;> decide
  have hnum : numerator h n =
      C (tide h n.points 2)*X+C (tide h n.points 3-n.total*tide h n.points 2) := by
    simp [numerator,poly2,h₁]
  have hq := congrArg (fun G : F[X] => G.coeff 4) hm
  rw [color,hnum,marker_four,opposite_sums hs hd hc,fourth_read,fourth_pow] at hq
  apply mul_left_cancel₀ (mul_ne_zero (show (-5:F) ≠ 0 by decide) hn)
  linear_combination 2*h₃ - hq

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
