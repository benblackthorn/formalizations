module

public import Cyc22PaleyBandSixUpperSeventh
public import Cyc22PaleyBandSixUpperOpposite2
public import Cyc22PaleyBandSixUpperOppositeA4
public import Cyc22PaleyBandSixUpperOppositeZ6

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

private theorem fourth_step (m b c : F)
    (e : -5+2*m^2+2*m^4+5*m*b+3*c = 0) :
    c = -2+m^2+m^4+2*m*(b+m+m^3) := by
  apply sub_eq_zero.mp
  refine (mul_eq_zero.mp (show 3*(c-(-2+m^2+m^4+2*m*(b+m+m^3))) = 0 from ?_)).resolve_left
    (by decide : (3:F) ≠ 0)
  calc
    _ = (-5+2*m^2+2*m^4+5*m*b+3*c) + 11*(1-m^2-m^4-m*b) := by ring
    _ = 0 := by rw [e,show (11:F)=0 by decide]; ring

/-- The centred signed triples are opposite, in their given order.
The long set on the row side must contain all four selected roots. -/
theorem opposite_cut {M P N : Keys} {m a b c : F} {f g : Tape}
    (hm : M.card = 4) (x : Quartic M m a b c)
    (hp : Three P (4+0) (0+5)) (hn : Three N (4-0) (0-5))
    (t : FourLaw P N m a b c f g) :
    ∀ v ∈ M, v*(v^2-1)*(v^2-9) = 0 := by
  have h₂ := (Opposite.grade2 hp hn t).2
  have ha : a = 1+m^2 := by
    apply sub_eq_zero.mp
    have e : 3*(a-(1+m^2)) = 0 := by
      rw [← h₂]
      ring
    exact (mul_eq_zero.mp e).resolve_left (by decide : (3:F) ≠ 0)
  subst a
  have hc := fourth_step m b c (OppositeA.grade4 hp hn t).2
  let z := b+m+m^3
  have hb : b = -m-m^3+z := by dsimp [z]; ring
  change c = -2+m^2+m^4+2*m*z at hc
  rw [hb,hc] at x t
  exact long_factor hm x (OppositeZ.grade6 hp hn t).2

end Reduce

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
