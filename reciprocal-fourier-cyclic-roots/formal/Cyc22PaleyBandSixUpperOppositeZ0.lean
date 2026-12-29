module

public import Cyc22PaleyBandSixUpperTape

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

namespace Reduce.OppositeZ

theorem grade0 {P N : Keys} {f g : Tape} {m b : F}
    (hp : Three P (4+0) (0+5))
    (hn : Three N (4-0) (0-5))
    (t : FourLaw P N m (1+m^2) (-m-m^3+b) (-2+m^2+m^4+2*m*b) f g) :
    Slice f g 0 0 4 0 1 0 0 0 0 0 0 (-5) 0 0 0 0 0 0 0 0 0 := by
  have f3 : f 0 3 = 1 := t.x.first 0 (by decide)
  have f4 : f 0 4 = 0 := t.x.far 0 4 (by decide)
  have f5 : f 0 5 = 0 := t.x.far 0 5 (by decide)
  have f6 : f 0 6 = 0 := t.x.far 0 6 (by decide)
  have f7 : f 0 7 = 0 := t.x.far 0 7 (by decide)
  have f8 : f 0 8 = 0 := t.x.far 0 8 (by decide)
  have f9 : f 0 9 = 0 := t.x.far 0 9 (by decide)
  have g2 : g 0 2 = 0 := t.y.far 0 2 (by decide)
  have g3 : g 0 3 = 0 := t.y.far 0 3 (by decide)
  have g4 : g 0 4 = 0 := t.y.far 0 4 (by decide)
  have g5 : g 0 5 = 0 := t.y.far 0 5 (by decide)
  have g6 : g 0 6 = 0 := t.y.far 0 6 (by decide)
  have g7 : g 0 7 = 0 := t.y.far 0 7 (by decide)
  have g8 : g 0 8 = 0 := t.y.far 0 8 (by decide)
  have g9 : g 0 9 = 0 := t.y.far 0 9 (by decide)
  obtain ⟨u0,u1,u2,v0,v1,_⟩ := low hp hn t 0 (by decide)
  simp only [r0,r1,r2,q3,q4,q5,q6,q7,plusStrip,minusStrip,
    f3,f4,f5,f6,f7,f8,f9,g3,g4,g5,g6,g7,g8,g9] at u0 u1 u2 v0 v1
  have f0 : f 0 0 = 0 := by
    rewrite [u0]
    ring
  have f1 : f 0 1 = 4 := by
    rewrite [u1]
    refine eleven 4 ?_
    ring
  have f2 : f 0 2 = 0 := by
    rewrite [u2]
    ring
  have g0 : g 0 0 = -5 := by
    rewrite [v0]
    refine eleven (-5) ?_
    ring
  have g1 : g 0 1 = 0 := by
    rewrite [v1]
    ring
  exact ⟨f0,f1,f2,f3,f4,f5,f6,f7,f8,f9,g0,g1,g2,g3,g4,g5,g6,g7,g8,g9⟩

end Reduce.OppositeZ

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
