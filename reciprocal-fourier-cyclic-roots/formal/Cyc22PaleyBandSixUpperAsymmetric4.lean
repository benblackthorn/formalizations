module

public import Cyc22PaleyBandSixUpperAsymmetric3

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

namespace Reduce.Asymmetric

theorem grade4 {P N : Keys} {f g : Tape} {b B C : F}
    (hp : Three P (0+C) (B+(-B)))
    (hn : Three N (0-C) (B-(-B)))
    (t : FourLaw P N 0 1 b 0 f g) :
    Slice f g 4 (-4*B*C^2) (5*B^2) (-B*C) 0 (-5*B) 0 0 3 0 0 (4*B*C^2) (-5*B^2+4*C^3)
      (2*B*C) 0 (-5*B) (-C) 0 0 0 0 := by
  have p0 := grade0 hp hn t
  have p1 := grade1 hp hn t
  have p2 := grade2 hp hn t
  have p3 := grade3 hp hn t
  have f3 : f 4 3 = 0 := t.x.first 4 (by decide)
  have f4 : f 4 4 = -5*B := by
    apply mul_left_cancel₀ (factorial_ne (k := 4) (by decide))
    rewrite [t.x.step 4 (by decide) 4 (by decide) (by decide)]
    change 0*(6*f 3 3) - 1*(2*f 2 2) - b*(1*f 1 1) - 0*(1*f 0 0) =
      (2:F)*(-5*B)
    rewrite [p3.f3,p2.f2,p1.f1,p0.f0]
    ring
  have f5 : f 4 5 = 0 := by
    apply mul_left_cancel₀ (factorial_ne (k := 5) (by decide))
    rewrite [t.x.step 4 (by decide) 5 (by decide) (by decide)]
    change 0*(2*f 3 4) - 1*(6*f 2 3) - b*(2*f 1 2) - 0*(1*f 0 1) =
      (10:F)*0
    rewrite [p3.f4,p2.f3,p1.f2,p0.f1]
    ring
  have f6 : f 4 6 = 0 := by
    apply mul_left_cancel₀ (factorial_ne (k := 6) (by decide))
    rewrite [t.x.step 4 (by decide) 6 (by decide) (by decide)]
    change 0*(10*f 3 5) - 1*(2*f 2 4) - b*(6*f 1 3) - 0*(2*f 0 2) =
      (5:F)*0
    rewrite [p3.f5,p2.f4,p1.f3,p0.f2]
    ring
  have f7 : f 4 7 = 3 := by
    apply mul_left_cancel₀ (factorial_ne (k := 7) (by decide))
    rewrite [t.x.step 4 (by decide) 7 (by decide) (by decide)]
    change 0*(5*f 3 6) - 1*(10*f 2 5) - b*(2*f 1 4) - 0*(6*f 0 3) =
      (2:F)*3
    rewrite [p3.f6,p2.f5,p1.f4,p0.f3]
    refine eleven 4 ?_
    ring
  have f8 : f 4 8 = 0 := t.x.far 4 8 (by decide)
  have f9 : f 4 9 = 0 := t.x.far 4 9 (by decide)
  have g2 : g 4 2 = 2*B*C := by
    apply mul_left_cancel₀ (factorial_ne (k := 2) (by decide))
    rewrite [t.y.step 4 (by decide) 2 (by decide) (by decide)]
    change (1*g 2 0) =
      (2:F)*(2*B*C)
    rewrite [p2.g0]
    ring
  have g3 : g 4 3 = 0 := by
    apply mul_left_cancel₀ (factorial_ne (k := 3) (by decide))
    rewrite [t.y.step 4 (by decide) 3 (by decide) (by decide)]
    change (1*g 2 1) =
      (6:F)*0
    rewrite [p2.g1]
    ring
  have g4 : g 4 4 = -5*B := by
    apply mul_left_cancel₀ (factorial_ne (k := 4) (by decide))
    rewrite [t.y.step 4 (by decide) 4 (by decide) (by decide)]
    change (2*g 2 2) =
      (2:F)*(-5*B)
    rewrite [p2.g2]
    ring
  have g5 : g 4 5 = -C := by
    apply mul_left_cancel₀ (factorial_ne (k := 5) (by decide))
    rewrite [t.y.step 4 (by decide) 5 (by decide) (by decide)]
    change (6*g 2 3) =
      (10:F)*(-C)
    rewrite [p2.g3]
    refine eleven (2*C) ?_
    ring
  have g6 : g 4 6 = 0 := t.y.far 4 6 (by decide)
  have g7 : g 4 7 = 0 := t.y.far 4 7 (by decide)
  have g8 : g 4 8 = 0 := t.y.far 4 8 (by decide)
  have g9 : g 4 9 = 0 := t.y.far 4 9 (by decide)
  obtain ⟨u0,u1,u2,v0,v1,_⟩ := low hp hn t 4 (by decide)
  simp only [r0,r1,r2,q3,q4,q5,q6,q7,plusStrip,minusStrip,
    f3,f4,f5,f6,f7,f8,f9,g3,g4,g5,g6,g7,g8,g9] at u0 u1 u2 v0 v1
  have f0 : f 4 0 = -4*B*C^2 := by
    rewrite [u0]
    refine eleven (-4*B*C^2) ?_
    ring
  have f1 : f 4 1 = 5*B^2 := by
    rewrite [u1]
    refine eleven (-7*B^2) ?_
    ring
  have f2 : f 4 2 = -B*C := by
    rewrite [u2]
    refine eleven (-13*B*C) ?_
    ring
  have g0 : g 4 0 = 4*B*C^2 := by
    rewrite [v0]
    refine eleven (4*B*C^2) ?_
    ring
  have g1 : g 4 1 = -5*B^2+4*C^3 := by
    rewrite [v1]
    refine eleven (7*B^2+4*C^3) ?_
    ring
  exact ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,g0,g1,g2,g3,g4,g5,g6,g7,g8,g9⟩

end Reduce.Asymmetric

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
