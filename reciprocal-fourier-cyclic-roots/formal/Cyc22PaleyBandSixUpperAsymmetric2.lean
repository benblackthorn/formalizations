module

public import Cyc22PaleyBandSixUpperAsymmetric1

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

theorem grade2 {P N : Keys} {f g : Tape} {b B C : F}
    (hp : Three P (0+C) (B+(-B)))
    (hn : Three N (0-C) (B-(-B)))
    (t : FourLaw P N 0 1 b 0 f g) :
    Slice f g 2 (-4*B*C) (-4*C^2) (5*B) 0 0 (-5) 0 0 0 0 (4*B*C) 0 (-5*B) (2*C) 0 0 0 0 0 0
      := by
  have p0 := grade0 hp hn t
  have p1 := grade1 hp hn t
  have f3 : f 2 3 = 0 := t.x.first 2 (by decide)
  have f4 : f 2 4 = 0 := by
    apply mul_left_cancel₀ (factorial_ne (k := 4) (by decide))
    rewrite [t.x.step 2 (by decide) 4 (by decide) (by decide)]
    change 0*(6*f 1 3) - 1*(2*f 0 2) - b*0 - 0*0 =
      (2:F)*0
    rewrite [p1.f3,p0.f2]
    ring
  have f5 : f 2 5 = -5 := by
    apply mul_left_cancel₀ (factorial_ne (k := 5) (by decide))
    rewrite [t.x.step 2 (by decide) 5 (by decide) (by decide)]
    change 0*(2*f 1 4) - 1*(6*f 0 3) - b*0 - 0*0 =
      (10:F)*(-5)
    rewrite [p1.f4,p0.f3]
    refine eleven 4 ?_
    ring
  have f6 : f 2 6 = 0 := t.x.far 2 6 (by decide)
  have f7 : f 2 7 = 0 := t.x.far 2 7 (by decide)
  have f8 : f 2 8 = 0 := t.x.far 2 8 (by decide)
  have f9 : f 2 9 = 0 := t.x.far 2 9 (by decide)
  have g2 : g 2 2 = -5*B := by
    apply mul_left_cancel₀ (factorial_ne (k := 2) (by decide))
    rewrite [t.y.step 2 (by decide) 2 (by decide) (by decide)]
    change (1*g 0 0) =
      (2:F)*(-5*B)
    rewrite [p0.g0]
    refine eleven B ?_
    ring
  have g3 : g 2 3 = 2*C := by
    apply mul_left_cancel₀ (factorial_ne (k := 3) (by decide))
    rewrite [t.y.step 2 (by decide) 3 (by decide) (by decide)]
    change (1*g 0 1) =
      (6:F)*(2*C)
    rewrite [p0.g1]
    refine eleven (-C) ?_
    ring
  have g4 : g 2 4 = 0 := t.y.far 2 4 (by decide)
  have g5 : g 2 5 = 0 := t.y.far 2 5 (by decide)
  have g6 : g 2 6 = 0 := t.y.far 2 6 (by decide)
  have g7 : g 2 7 = 0 := t.y.far 2 7 (by decide)
  have g8 : g 2 8 = 0 := t.y.far 2 8 (by decide)
  have g9 : g 2 9 = 0 := t.y.far 2 9 (by decide)
  obtain ⟨u0,u1,u2,v0,v1,_⟩ := low hp hn t 2 (by decide)
  simp only [r0,r1,r2,q3,q4,q5,q6,q7,plusStrip,minusStrip,
    f3,f4,f5,f6,f7,f8,f9,g3,g4,g5,g6,g7,g8,g9] at u0 u1 u2 v0 v1
  have f0 : f 2 0 = -4*B*C := by
    rewrite [u0]
    refine eleven (8*B*C) ?_
    ring
  have f1 : f 2 1 = -4*C^2 := by
    rewrite [u1]
    refine eleven (8*C^2) ?_
    ring
  have f2 : f 2 2 = 5*B := by
    rewrite [u2]
    refine eleven (5*B) ?_
    ring
  have g0 : g 2 0 = 4*B*C := by
    rewrite [v0]
    refine eleven (-8*B*C) ?_
    ring
  have g1 : g 2 1 = 0 := by
    rewrite [v1]
    ring
  exact ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,g0,g1,g2,g3,g4,g5,g6,g7,g8,g9⟩

end Reduce.Asymmetric

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
