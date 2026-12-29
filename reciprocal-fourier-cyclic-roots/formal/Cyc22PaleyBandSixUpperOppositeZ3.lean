module

public import Cyc22PaleyBandSixUpperOppositeZ2

public section

open Legendre.Kary.Signed.C22PrimeNewton renaming factorial_unit → factorial_ne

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

namespace Reduce.OppositeZ

theorem grade3 {P N : Keys} {f g : Tape} {m b : F}
    (hp : Three P (4+0) (0+5))
    (hn : Three N (4-0) (0-5))
    (t : FourLaw P N m (1+m^2) (-m-m^3+b) (-2+m^2+m^4+2*m*b) f g) :
    Slice f g 3 (4*m-3*b) 0 (-m+4*m^3-2*b) 0 (m+m^3-2*b) 0 (m+b) 0 0 0 0 (3*m-5*m^3-5*b) 0
      (3*m) 0 0 0 0 0 0 := by
  have p0 := grade0 hp hn t
  have p1 := grade1 hp hn t
  have p2 := grade2 hp hn t
  have f3 : f 3 3 = 0 := t.x.first 3 (by decide)
  have f4 : f 3 4 = m+m^3-2*b := by
    apply mul_left_cancel₀ (factorial_ne (k := 4) (by decide))
    rewrite [t.x.step 3 (by decide) 4 (by decide) (by decide)]
    change m*(6*f 2 3) - (1+m^2)*(2*f 1 2) - (-m-m^3+b)*(1*f 0 1) - (-2+m^2+m^4+2*m*b)*0 =
      (2:F)*(m+m^3-2*b)
    rewrite [p2.f3,p1.f2,p0.f1]
    ring
  have f5 : f 3 5 = 0 := by
    apply mul_left_cancel₀ (factorial_ne (k := 5) (by decide))
    rewrite [t.x.step 3 (by decide) 5 (by decide) (by decide)]
    change m*(2*f 2 4) - (1+m^2)*(6*f 1 3) - (-m-m^3+b)*(2*f 0 2) - (-2+m^2+m^4+2*m*b)*0 =
      (10:F)*0
    rewrite [p2.f4,p1.f3,p0.f2]
    ring
  have f6 : f 3 6 = m+b := by
    apply mul_left_cancel₀ (factorial_ne (k := 6) (by decide))
    rewrite [t.x.step 3 (by decide) 6 (by decide) (by decide)]
    change m*(10*f 2 5) - (1+m^2)*(2*f 1 4) - (-m-m^3+b)*(6*f 0 3) - (-2+m^2+m^4+2*m*b)*0 =
      (5:F)*(m+b)
    rewrite [p2.f5,p1.f4,p0.f3]
    refine eleven (-5*m-b) ?_
    ring
  have f7 : f 3 7 = 0 := t.x.far 3 7 (by decide)
  have f8 : f 3 8 = 0 := t.x.far 3 8 (by decide)
  have f9 : f 3 9 = 0 := t.x.far 3 9 (by decide)
  have g2 : g 3 2 = 0 := by
    apply mul_left_cancel₀ (factorial_ne (k := 2) (by decide))
    rewrite [t.y.step 3 (by decide) 2 (by decide) (by decide)]
    change (1*g 1 0) =
      (2:F)*0
    rewrite [p1.g0]
    ring
  have g3 : g 3 3 = 3*m := by
    apply mul_left_cancel₀ (factorial_ne (k := 3) (by decide))
    rewrite [t.y.step 3 (by decide) 3 (by decide) (by decide)]
    change (1*g 1 1) =
      (6:F)*(3*m)
    rewrite [p1.g1]
    refine eleven (-2*m) ?_
    ring
  have g4 : g 3 4 = 0 := by
    apply mul_left_cancel₀ (factorial_ne (k := 4) (by decide))
    rewrite [t.y.step 3 (by decide) 4 (by decide) (by decide)]
    change (2*g 1 2) =
      (2:F)*0
    rewrite [p1.g2]
    ring
  have g5 : g 3 5 = 0 := t.y.far 3 5 (by decide)
  have g6 : g 3 6 = 0 := t.y.far 3 6 (by decide)
  have g7 : g 3 7 = 0 := t.y.far 3 7 (by decide)
  have g8 : g 3 8 = 0 := t.y.far 3 8 (by decide)
  have g9 : g 3 9 = 0 := t.y.far 3 9 (by decide)
  obtain ⟨u0,u1,u2,v0,v1,_⟩ := low hp hn t 3 (by decide)
  simp only [r0,r1,r2,q3,q4,q5,q6,q7,plusStrip,minusStrip,
    f3,f4,f5,f6,f7,f8,f9,g3,g4,g5,g6,g7,g8,g9] at u0 u1 u2 v0 v1
  have f0 : f 3 0 = 4*m-3*b := by
    rewrite [u0]
    refine eleven (-44*m-27*b) ?_
    ring
  have f1 : f 3 1 = 0 := by
    rewrite [u1]
    ring
  have f2 : f 3 2 = -m+4*m^3-2*b := by
    rewrite [u2]
    refine eleven (-13*m+4*m^3-26*b) ?_
    ring
  have g0 : g 3 0 = 0 := by
    rewrite [v0]
    ring
  have g1 : g 3 1 = 3*m-5*m^3-5*b := by
    rewrite [v1]
    refine eleven (51*m-5*m^3+55*b) ?_
    ring
  exact ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,g0,g1,g2,g3,g4,g5,g6,g7,g8,g9⟩

end Reduce.OppositeZ

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
