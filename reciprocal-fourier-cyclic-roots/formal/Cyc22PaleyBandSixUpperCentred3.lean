module

public import Cyc22PaleyBandSixUpperCentred2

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

namespace Reduce.Centred

theorem grade3 {P N : Keys} {f g : Tape} {a b c A B C D : F}
    (hp : Three P (A+C) (B+D))
    (hn : Three N (A-C) (B-D))
    (t : FourLaw P N 0 a b c f g) :
    Slice f g 3 (-b*B^2-b*D^2) (-3*b*A*B+2*b*C*D) (4*b*A^2-b*C^2) 0 (5*b*A) 0 b 0 0 0
      (-2*b*B*D) (2*b*B*C-3*b*A*D) 0 0 0 0 0 0 0 0 ∧ (3*b*A*C) = 0 := by
  have p0 := grade0 hp hn t
  have p1 := grade1 hp hn t
  have p2 := (grade2 hp hn t).1
  have f3 : f 3 3 = 0 := t.x.first 3 (by decide)
  have f4 : f 3 4 = 5*b*A := by
    apply mul_left_cancel₀ (factorial_ne (k := 4) (by decide))
    rewrite [t.x.step 3 (by decide) 4 (by decide) (by decide)]
    change 0*(6*f 2 3) - a*(2*f 1 2) - b*(1*f 0 1) - c*0 =
      (2:F)*(5*b*A)
    rewrite [p2.f3,p1.f2,p0.f1]
    refine eleven (-b*A) ?_
    ring
  have f5 : f 3 5 = 0 := by
    apply mul_left_cancel₀ (factorial_ne (k := 5) (by decide))
    rewrite [t.x.step 3 (by decide) 5 (by decide) (by decide)]
    change 0*(2*f 2 4) - a*(6*f 1 3) - b*(2*f 0 2) - c*0 =
      (10:F)*0
    rewrite [p2.f4,p1.f3,p0.f2]
    ring
  have f6 : f 3 6 = b := by
    apply mul_left_cancel₀ (factorial_ne (k := 6) (by decide))
    rewrite [t.x.step 3 (by decide) 6 (by decide) (by decide)]
    change 0*(10*f 2 5) - a*(2*f 1 4) - b*(6*f 0 3) - c*0 =
      (5:F)*b
    rewrite [p2.f5,p1.f4,p0.f3]
    refine eleven (-b) ?_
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
  have g3 : g 3 3 = 0 := by
    apply mul_left_cancel₀ (factorial_ne (k := 3) (by decide))
    rewrite [t.y.step 3 (by decide) 3 (by decide) (by decide)]
    change (1*g 1 1) =
      (6:F)*0
    rewrite [p1.g1]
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
  obtain ⟨u0,u1,u2,v0,v1,hz⟩ := low hp hn t 3 (by decide)
  simp only [r0,r1,r2,q3,q4,q5,q6,q7,plusStrip,minusStrip,
    f3,f4,f5,f6,f7,f8,f9,g2,g3,g4,g5,g6,g7,g8,g9] at u0 u1 u2 v0 v1 hz
  have f0 : f 3 0 = -b*B^2-b*D^2 := by
    rewrite [u0]
    refine eleven (-b*B^2-b*D^2) ?_
    ring
  have f1 : f 3 1 = -3*b*A*B+2*b*C*D := by
    rewrite [u1]
    refine eleven (-3*b*A*B+2*b*C*D) ?_
    ring
  have f2 : f 3 2 = 4*b*A^2-b*C^2 := by
    rewrite [u2]
    refine eleven (4*b*A^2-b*C^2) ?_
    ring
  have g0 : g 3 0 = -2*b*B*D := by
    rewrite [v0]
    refine eleven (-2*b*B*D) ?_
    ring
  have g1 : g 3 1 = 2*b*B*C-3*b*A*D := by
    rewrite [v1]
    refine eleven (2*b*B*C-3*b*A*D) ?_
    ring
  refine ⟨?_,?_⟩
  · exact ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,g0,g1,g2,g3,g4,g5,g6,g7,g8,g9⟩
  · refine Eq.trans (Eq.symm ?_) hz
    refine eleven (3*b*A*C) ?_
    ring

end Reduce.Centred

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
