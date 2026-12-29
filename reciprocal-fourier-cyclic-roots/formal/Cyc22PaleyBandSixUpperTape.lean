module

public import Cyc22PaleyBandSixUpperLow

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace BandSix

open SixField

namespace Upper

open IntegralJet

namespace Reduce

/-- Exact coefficients at a single grade for the two signed polynomials. -/
structure Slice (f g : Tape) (j : ℕ)
    (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 : F) : Prop where
  f0 : f j 0 = a0
  f1 : f j 1 = a1
  f2 : f j 2 = a2
  f3 : f j 3 = a3
  f4 : f j 4 = a4
  f5 : f j 5 = a5
  f6 : f j 6 = a6
  f7 : f j 7 = a7
  f8 : f j 8 = a8
  f9 : f j 9 = a9
  g0 : g j 0 = b0
  g1 : g j 1 = b1
  g2 : g j 2 = b2
  g3 : g j 3 = b3
  g4 : g j 4 = b4
  g5 : g j 5 = b5
  g6 : g j 6 = b6
  g7 : g j 7 = b7
  g8 : g j 8 = b8
  g9 : g j 9 = b9

/-- Integer polynomial certificate, valid only in characteristic eleven. -/
theorem eleven {x y : F} (q : F) (h : x-y = 11*q) : x = y := by
  apply sub_eq_zero.mp
  rw [h,show (11:F)=0 by decide,zero_mul]

end Reduce

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
