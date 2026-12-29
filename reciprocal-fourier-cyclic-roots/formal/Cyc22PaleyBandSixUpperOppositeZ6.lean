module

public import Cyc22PaleyBandSixUpperOppositeZ5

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

theorem grade6 {P N : Keys} {f g : Tape} {m b : F}
    (hp : Three P (4+0) (0+5))
    (hn : Three N (4-0) (0-5))
    (t : FourLaw P N m (1+m^2) (-m-m^3+b) (-2+m^2+m^4+2*m*b) f g) :
    Slice f g 6 0 (-4+m^2+5*m^4+5*m^6+m*b-3*m^3*b-b^2) 0 0 0 (5-4*m*b-3*m^3*b-4*b^2) 0
      (-4+2*m^2-m^4-m^6-5*m*b-3*m^3*b+2*b^2) 0 (3+m^2+5*m^4+5*m^6+4*m*b-m^3*b-5*b^2)
      (-4+2*m^2-m^4-m^6-4*m^3*b-5*b^2) 0 (4*m*b) 0 5 0 (-1) 0 0 0 ∧
      (5*m^2+3*m^4+3*m^6+3*m^3*b+2*b^2) = 0 := by
  have p2 := grade2 hp hn t
  have p3 := grade3 hp hn t
  have p4 := grade4 hp hn t
  have p5 := grade5 hp hn t
  have f3 : f 6 3 = 0 := t.x.first 6 (by decide)
  have f4 : f 6 4 = 0 := by
    apply mul_left_cancel₀ (factorial_ne (k := 4) (by decide))
    rewrite [t.x.step 6 (by decide) 4 (by decide) (by decide)]
    change m*(6*f 5 3) - (1+m^2)*(2*f 4 2) - (-m-m^3+b)*(1*f 3 1) - (-2+m^2+m^4+2*m*b)*(1*f 2 0) =
      (2:F)*0
    rewrite [p5.f3,p4.f2,p3.f1,p2.f0]
    ring
  have f5 : f 6 5 = 5-4*m*b-3*m^3*b-4*b^2 := by
    apply mul_left_cancel₀ (factorial_ne (k := 5) (by decide))
    rewrite [t.x.step 6 (by decide) 5 (by decide) (by decide)]
    change m*(2*f 5 4) - (1+m^2)*(6*f 4 3) - (-m-m^3+b)*(2*f 3 2) - (-2+m^2+m^4+2*m*b)*(1*f 2 1) =
      (10:F)*(5-4*m*b-3*m^3*b-4*b^2)
    rewrite [p5.f4,p4.f3,p3.f2,p2.f1]
    refine eleven (-4-m^2+m^4+2*m*b+2*m^3*b+4*b^2) ?_
    ring
  have f6 : f 6 6 = 0 := by
    apply mul_left_cancel₀ (factorial_ne (k := 6) (by decide))
    rewrite [t.x.step 6 (by decide) 6 (by decide) (by decide)]
    change m*(10*f 5 5) - (1+m^2)*(2*f 4 4) - (-m-m^3+b)*(6*f 3 3) - (-2+m^2+m^4+2*m*b)*(2*f 2 2) =
      (5:F)*0
    rewrite [p5.f5,p4.f4,p3.f3,p2.f2]
    ring
  have f7 : f 6 7 = -4+2*m^2-m^4-m^6-5*m*b-3*m^3*b+2*b^2 := by
    apply mul_left_cancel₀ (factorial_ne (k := 7) (by decide))
    rewrite [t.x.step 6 (by decide) 7 (by decide) (by decide)]
    change m*(5*f 5 6) - (1+m^2)*(10*f 4 5) - (-m-m^3+b)*(2*f 3 4) - (-2+m^2+m^4+2*m*b)*(6*f 2 3) =
      (2:F)*(-4+2*m^2-m^4-m^6-5*m*b-3*m^3*b+2*b^2)
    rewrite [p5.f6,p4.f5,p3.f4,p2.f3]
    refine eleven (-2-2*m^2+m^4-m^6-m*b-5*m^3*b) ?_
    ring
  have f8 : f 6 8 = 0 := by
    apply mul_left_cancel₀ (factorial_ne (k := 8) (by decide))
    rewrite [t.x.step 6 (by decide) 8 (by decide) (by decide)]
    change m*(2*f 5 7) - (1+m^2)*(5*f 4 6) - (-m-m^3+b)*(10*f 3 5) - (-2+m^2+m^4+2*m*b)*(2*f 2 4) =
      (5:F)*0
    rewrite [p5.f7,p4.f6,p3.f5,p2.f4]
    ring
  have f9 : f 6 9 = 3+m^2+5*m^4+5*m^6+4*m*b-m^3*b-5*b^2 := by
    apply mul_left_cancel₀ (factorial_ne (k := 9) (by decide))
    rewrite [t.x.step 6 (by decide) 9 (by decide) (by decide)]
    change m*(5*f 5 8) - (1+m^2)*(2*f 4 7) - (-m-m^3+b)*(5*f 3 6) - (-2+m^2+m^4+2*m*b)*(10*f 2 5) =
      (1:F)*(3+m^2+5*m^4+5*m^6+4*m*b-m^3*b-5*b^2)
    rewrite [p5.f8,p4.f7,p3.f6,p2.f5]
    refine eleven (-9+3*m^2+5*m^4+8*m*b+3*m^3*b) ?_
    ring
  have g2 : g 6 2 = 4*m*b := by
    apply mul_left_cancel₀ (factorial_ne (k := 2) (by decide))
    rewrite [t.y.step 6 (by decide) 2 (by decide) (by decide)]
    change (1*g 4 0) =
      (2:F)*(4*m*b)
    rewrite [p4.g0]
    refine eleven (-m*b) ?_
    ring
  have g3 : g 6 3 = 0 := by
    apply mul_left_cancel₀ (factorial_ne (k := 3) (by decide))
    rewrite [t.y.step 6 (by decide) 3 (by decide) (by decide)]
    change (1*g 4 1) =
      (6:F)*0
    rewrite [p4.g1]
    ring
  have g4 : g 6 4 = 5 := by
    apply mul_left_cancel₀ (factorial_ne (k := 4) (by decide))
    rewrite [t.y.step 6 (by decide) 4 (by decide) (by decide)]
    change (2*g 4 2) =
      (2:F)*5
    rewrite [p4.g2]
    ring
  have g5 : g 6 5 = 0 := by
    apply mul_left_cancel₀ (factorial_ne (k := 5) (by decide))
    rewrite [t.y.step 6 (by decide) 5 (by decide) (by decide)]
    change (6*g 4 3) =
      (10:F)*0
    rewrite [p4.g3]
    ring
  have g6 : g 6 6 = -1 := by
    apply mul_left_cancel₀ (factorial_ne (k := 6) (by decide))
    rewrite [t.y.step 6 (by decide) 6 (by decide) (by decide)]
    change (2*g 4 4) =
      (5:F)*(-1)
    rewrite [p4.g4]
    refine eleven 1 ?_
    ring
  have g7 : g 6 7 = 0 := by
    apply mul_left_cancel₀ (factorial_ne (k := 7) (by decide))
    rewrite [t.y.step 6 (by decide) 7 (by decide) (by decide)]
    change (10*g 4 5) =
      (2:F)*0
    rewrite [p4.g5]
    ring
  have g8 : g 6 8 = 0 := t.y.far 6 8 (by decide)
  have g9 : g 6 9 = 0 := t.y.far 6 9 (by decide)
  obtain ⟨u0,u1,u2,v0,v1,hz⟩ := low hp hn t 6 (by decide)
  simp only [r0,r1,r2,q3,q4,q5,q6,q7,plusStrip,minusStrip,
    f3,f4,f5,f6,f7,f8,f9,g2,g3,g4,g5,g6,g7,g8,g9] at u0 u1 u2 v0 v1 hz
  have f0 : f 6 0 = 0 := by
    rewrite [u0]
    ring
  have f1 : f 6 1 = -4+m^2+5*m^4+5*m^6+m*b-3*m^3*b-b^2 := by
    rewrite [u1]
    refine eleven (-184+133*m^2+197*m^4+197*m^6+49*m*b-123*m^3*b-85*b^2) ?_
    ring
  have f2 : f 6 2 = 0 := by
    rewrite [u2]
    ring
  have g0 : g 6 0 = -4+2*m^2-m^4-m^6-4*m^3*b-5*b^2 := by
    rewrite [v0]
    refine eleven (1124+38*m^2+1151*m^4+1151*m^6+1200*m*b-16*m^3*b-1325*b^2) ?_
    ring
  have g1 : g 6 1 = 0 := by
    rewrite [v1]
    ring
  refine ⟨?_,?_⟩
  · exact ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,g0,g1,g2,g3,g4,g5,g6,g7,g8,g9⟩
  · refine Eq.trans (Eq.symm ?_) hz
    refine eleven (-948-175*m^2-1353*m^4-1353*m^6-1244*m*b+147*m^3*b+1418*b^2) ?_
    ring

end Reduce.OppositeZ

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
