module

public import Cyc22PaleyBandEightTieMarkers
import Mathlib.Algebra.Polynomial.Derivative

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

variable {n : Panel} {h : Three}

/-- Cubic expression from division at the selected residue. -/
@[expose] def divided (n : Panel) (t i : F) :=
  t^3 + (i-n.total)*t^2 + (i^2-n.total*i+qa n)*t +
    (i^3-n.total*i^2+qa n*i+qb n)

theorem divided_same (n : Panel) (t : F) :
    divided n t t = (derivative (marker n.points)).eval t := by
  rw [marker_four,poly4,show (X:F[X])^4 = X*X*X*X by ring,
    show (X:F[X])^3 = X*X*X by ring,pow_two]
  simp only [map_add,map_sub,derivative_mul,derivative_X,derivative_C,
    eval_add,eval_mul,eval_sub,eval_C,eval_X,eval_zero,eval_one,divided]
  ring

theorem divided_other {t i : F} (ht : t ∈ n.points) (hi : i ∈ n.points)
    (ne : i ≠ t) : divided n t i = 0 := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  unfold divided
  linear_combination quartic n hi - quartic n ht

/-- Quadratic numerator constructed from the cubic pulse moments. -/
@[expose] def numerator (h : Three) (n : Panel) :=
  poly2 (tide h n.points 1) (tide h n.points 2-n.total*tide h n.points 1)
    (tide h n.points 3-n.total*tide h n.points 2+qa n*tide h n.points 1)

theorem sum_divided (h : Three) (n : Panel) (t : F) :
    (∑ i ∈ n.points, SevenFive.pulse h i*divided n t i) =
    (t^3-n.total*t^2+qa n*t+qb n)*tide h n.points 0+
      (numerator h n).eval t := by
  simp only [numerator,poly2,eval_add,eval_mul,eval_pow,eval_C,eval_X,tide,n.sum,
    divided]
  ring

theorem numerator_at (h₀ : tide h n.points 0 = 0) {t : F} (ht : t ∈ n.points) :
    (numerator h n).eval t = SevenFive.pulse h t*(derivative (marker n.points)).eval t := by
  have he := sum_divided h n t
  rw [h₀,mul_zero,zero_add,Finset.sum_eq_single_of_mem t ht
    (fun i hi hn => by rw [divided_other ht hi hn,mul_zero]),divided_same] at he
  exact he.symm

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
