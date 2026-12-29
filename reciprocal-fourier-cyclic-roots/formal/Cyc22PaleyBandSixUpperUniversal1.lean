module

public import Cyc22PaleyBandSixUpperUniversal0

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

namespace Reduce.Universal

theorem grade1 {P N : Keys} {f g : Tape} {m a b c A B C D : F}
    (hp : Three P (A+C) (B+D))
    (hn : Three N (A-C) (B-D))
    (t : FourLaw P N m a b c f g) :
    Slice f g 1 0 (-3*m*B) (3*m*A) 0 (3*m) 0 0 0 0 0 0 (-3*m*D) 0 0 0 0 0 0 0 0 ∧
      (3*m*C) = 0 := by
  have p0 := grade0 hp hn t
  have f3 : f 1 3 = 0 := t.x.first 1 (by decide)
  have f4 : f 1 4 = 3*m := by
    apply mul_left_cancel₀ (factorial_ne (k := 4) (by decide))
    rewrite [t.x.step 1 (by decide) 4 (by decide) (by decide)]
    change m*(6*f 0 3) - a*0 - b*0 - c*0 =
      (2:F)*(3*m)
    rewrite [p0.f3]
    ring
  have f5 : f 1 5 = 0 := t.x.far 1 5 (by decide)
  have f6 : f 1 6 = 0 := t.x.far 1 6 (by decide)
  have f7 : f 1 7 = 0 := t.x.far 1 7 (by decide)
  have f8 : f 1 8 = 0 := t.x.far 1 8 (by decide)
  have f9 : f 1 9 = 0 := t.x.far 1 9 (by decide)
  have g2 : g 1 2 = 0 := by
    apply mul_left_cancel₀ (factorial_ne (k := 2) (by decide))
    rewrite [t.y.step 1 (by decide) 2 (by decide) (by decide)]
    change 0 =
      (2:F)*0
    ring
  have g3 : g 1 3 = 0 := t.y.far 1 3 (by decide)
  have g4 : g 1 4 = 0 := t.y.far 1 4 (by decide)
  have g5 : g 1 5 = 0 := t.y.far 1 5 (by decide)
  have g6 : g 1 6 = 0 := t.y.far 1 6 (by decide)
  have g7 : g 1 7 = 0 := t.y.far 1 7 (by decide)
  have g8 : g 1 8 = 0 := t.y.far 1 8 (by decide)
  have g9 : g 1 9 = 0 := t.y.far 1 9 (by decide)
  obtain ⟨u0,u1,u2,v0,v1,hz⟩ := low hp hn t 1 (by decide)
  simp only [r0,r1,r2,q3,q4,q5,q6,q7,plusStrip,minusStrip,
    f3,f4,f5,f6,f7,f8,f9,g2,g3,g4,g5,g6,g7,g8,g9] at u0 u1 u2 v0 v1 hz
  have f0 : f 1 0 = 0 := by
    rewrite [u0]
    ring
  have f1 : f 1 1 = -3*m*B := by
    rewrite [u1]
    refine eleven (-3*m*B) ?_
    ring
  have f2 : f 1 2 = 3*m*A := by
    rewrite [u2]
    refine eleven (3*m*A) ?_
    ring
  have g0 : g 1 0 = 0 := by
    rewrite [v0]
    ring
  have g1 : g 1 1 = -3*m*D := by
    rewrite [v1]
    refine eleven (-3*m*D) ?_
    ring
  refine ⟨?_,?_⟩
  · exact ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,g0,g1,g2,g3,g4,g5,g6,g7,g8,g9⟩
  · refine Eq.trans (Eq.symm ?_) hz
    refine eleven (3*m*C) ?_
    ring

end Reduce.Universal

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
