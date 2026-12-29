module

public import Cyc22PaleyBandSixUpperOppositeZ4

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

theorem grade5 {P N : Keys} {f g : Tape} {m b : F}
    (hp : Three P (4+0) (0+5))
    (hn : Three N (4-0) (0-5))
    (t : FourLaw P N m (1+m^2) (-m-m^3+b) (-2+m^2+m^4+2*m*b) f g) :
    Slice f g 5 (m+5*m^3+4*b+3*m^2*b) 0 (5*m-5*m^3+5*m^5-3*b-3*m^2*b) 0
      (-3*m+4*m^3-4*m^5-5*b+2*m^2*b) 0 (2*m+m^3-3*m^5+3*b-5*m^2*b) 0
      (-5*m+m^3+m^5-2*b+5*m^2*b) 0 0 (m+4*m^3+m^5+2*b-2*m^2*b) 0 (-5*m+m^3+b) 0 (4*m) 0 0 0
      0 := by
  have p1 := grade1 hp hn t
  have p2 := grade2 hp hn t
  have p3 := grade3 hp hn t
  have p4 := grade4 hp hn t
  have f3 : f 5 3 = 0 := t.x.first 5 (by decide)
  have f4 : f 5 4 = -3*m+4*m^3-4*m^5-5*b+2*m^2*b := by
    apply mul_left_cancel₀ (factorial_ne (k := 4) (by decide))
    rewrite [t.x.step 5 (by decide) 4 (by decide) (by decide)]
    change m*(6*f 4 3) - (1+m^2)*(2*f 3 2) - (-m-m^3+b)*(1*f 2 1) - (-2+m^2+m^4+2*m*b)*(1*f 1 0) =
      (2:F)*(-3*m+4*m^3-4*m^5-5*b+2*m^2*b)
    rewrite [p4.f3,p3.f2,p2.f1,p1.f0]
    refine eleven (m-m^3+b) ?_
    ring
  have f5 : f 5 5 = 0 := by
    apply mul_left_cancel₀ (factorial_ne (k := 5) (by decide))
    rewrite [t.x.step 5 (by decide) 5 (by decide) (by decide)]
    change m*(2*f 4 4) - (1+m^2)*(6*f 3 3) - (-m-m^3+b)*(2*f 2 2) - (-2+m^2+m^4+2*m*b)*(1*f 1 1) =
      (10:F)*0
    rewrite [p4.f4,p3.f3,p2.f2,p1.f1]
    ring
  have f6 : f 5 6 = 2*m+m^3-3*m^5+3*b-5*m^2*b := by
    apply mul_left_cancel₀ (factorial_ne (k := 6) (by decide))
    rewrite [t.x.step 5 (by decide) 6 (by decide) (by decide)]
    change m*(10*f 4 5) - (1+m^2)*(2*f 3 4) - (-m-m^3+b)*(6*f 2 3) - (-2+m^2+m^4+2*m*b)*(2*f 1 2) =
      (5:F)*(2*m+m^3-3*m^5+3*b-5*m^2*b)
    rewrite [p4.f5,p3.f4,p2.f3,p1.f2]
    refine eleven (2*m-m^3+m^5-b+5*m^2*b) ?_
    ring
  have f7 : f 5 7 = 0 := by
    apply mul_left_cancel₀ (factorial_ne (k := 7) (by decide))
    rewrite [t.x.step 5 (by decide) 7 (by decide) (by decide)]
    change m*(5*f 4 6) - (1+m^2)*(10*f 3 5) - (-m-m^3+b)*(2*f 2 4) - (-2+m^2+m^4+2*m*b)*(6*f 1 3) =
      (2:F)*0
    rewrite [p4.f6,p3.f5,p2.f4,p1.f3]
    ring
  have f8 : f 5 8 = -5*m+m^3+m^5-2*b+5*m^2*b := by
    apply mul_left_cancel₀ (factorial_ne (k := 8) (by decide))
    rewrite [t.x.step 5 (by decide) 8 (by decide) (by decide)]
    change m*(2*f 4 7) - (1+m^2)*(5*f 3 6) - (-m-m^3+b)*(10*f 2 5) - (-2+m^2+m^4+2*m*b)*(2*f 1 4) =
      (5:F)*(-5*m+m^3+m^5-2*b+5*m^2*b)
    rewrite [p4.f7,p3.f6,p2.f5,p1.f4]
    refine eleven (-2*m-6*m^3-m^5+5*b-4*m^2*b) ?_
    ring
  have f9 : f 5 9 = 0 := t.x.far 5 9 (by decide)
  have g2 : g 5 2 = 0 := by
    apply mul_left_cancel₀ (factorial_ne (k := 2) (by decide))
    rewrite [t.y.step 5 (by decide) 2 (by decide) (by decide)]
    change (1*g 3 0) =
      (2:F)*0
    rewrite [p3.g0]
    ring
  have g3 : g 5 3 = -5*m+m^3+b := by
    apply mul_left_cancel₀ (factorial_ne (k := 3) (by decide))
    rewrite [t.y.step 5 (by decide) 3 (by decide) (by decide)]
    change (1*g 3 1) =
      (6:F)*(-5*m+m^3+b)
    rewrite [p3.g1]
    refine eleven (3*m-m^3-b) ?_
    ring
  have g4 : g 5 4 = 0 := by
    apply mul_left_cancel₀ (factorial_ne (k := 4) (by decide))
    rewrite [t.y.step 5 (by decide) 4 (by decide) (by decide)]
    change (2*g 3 2) =
      (2:F)*0
    rewrite [p3.g2]
    ring
  have g5 : g 5 5 = 4*m := by
    apply mul_left_cancel₀ (factorial_ne (k := 5) (by decide))
    rewrite [t.y.step 5 (by decide) 5 (by decide) (by decide)]
    change (6*g 3 3) =
      (10:F)*(4*m)
    rewrite [p3.g3]
    refine eleven (-2*m) ?_
    ring
  have g6 : g 5 6 = 0 := by
    apply mul_left_cancel₀ (factorial_ne (k := 6) (by decide))
    rewrite [t.y.step 5 (by decide) 6 (by decide) (by decide)]
    change (2*g 3 4) =
      (5:F)*0
    rewrite [p3.g4]
    ring
  have g7 : g 5 7 = 0 := t.y.far 5 7 (by decide)
  have g8 : g 5 8 = 0 := t.y.far 5 8 (by decide)
  have g9 : g 5 9 = 0 := t.y.far 5 9 (by decide)
  obtain ⟨u0,u1,u2,v0,v1,_⟩ := low hp hn t 5 (by decide)
  simp only [r0,r1,r2,q3,q4,q5,q6,q7,plusStrip,minusStrip,
    f3,f4,f5,f6,f7,f8,f9,g3,g4,g5,g6,g7,g8,g9] at u0 u1 u2 v0 v1
  have f0 : f 5 0 = m+5*m^3+4*b+3*m^2*b := by
    rewrite [u0]
    refine eleven (-1031*m+185*m^3+300*m^5-524*b+1227*m^2*b) ?_
    ring
  have f1 : f 5 1 = 0 := by
    rewrite [u1]
    ring
  have f2 : f 5 2 = 5*m-5*m^3+5*m^5-3*b-3*m^2*b := by
    rewrite [u2]
    refine eleven (-283*m+43*m^3+77*m^5-159*b+309*m^2*b) ?_
    ring
  have g0 : g 5 0 = 0 := by
    rewrite [v0]
    ring
  have g1 : g 5 1 = m+4*m^3+m^5+2*b-2*m^2*b := by
    rewrite [v1]
    refine eleven (1321*m-236*m^3-371*m^5+686*b-1538*m^2*b) ?_
    ring
  exact ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,g0,g1,g2,g3,g4,g5,g6,g7,g8,g9⟩

end Reduce.OppositeZ

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
