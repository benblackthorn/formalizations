module

public import Cyc22PaleyBandSixUpperFlip
public import Cyc22PaleyBandSixUpperAsymmetric5
public import Cyc22PaleyBandSixUpperOppositePair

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

variable {P N : Keys} {u z b : F} {f g : Tape}

theorem first_axial (p : Three P u 0) (n : Three N (-u) z) (hz : z ≠ 0)
    (t : FourLaw P N 0 1 b 0 f g) : b = 0 := by
  obtain ⟨l,hl,hv,hw⟩ := scale n hz
  have hu : u = -(4*l^2) := by rw [← hv,neg_neg]
  let B : F := -3*l^3
  have hp : Three P (0+u) (B+(-B)) := by rw [zero_add,add_neg_cancel]; exact p
  have hn : Three N (0-u) (B-(-B)) := by
    have e : B-(-B) = z := by
      calc
        _ = (-6:F)*l^3 := by dsimp [B]; ring
        _ = _ := by rw [show (-6:F)=5 by decide,← hw]
    rw [zero_sub,e]
    exact n
  have o := (Asymmetric.grade5 hp hn t).2
  have e : b*((-19:F)*l^6) = 0 := by
    calc
      _ = 5*b*B^2+b*u^3 := by rw [hu]; dsimp [B]; ring
      _ = 0 := o
  exact (mul_eq_zero.mp e).resolve_right
    (mul_ne_zero (by decide : (-19:F) ≠ 0) (pow_ne_zero 6 hl))

/-- Either signed placement of a zero product is impossible when b
is nonzero. Two nonzero products would require −1 to be a square. -/
theorem fifth_cut {w : F} (p : Three P u w) (n : Three N (-u) z)
    (t : FourLaw P N 0 1 b 0 f g) : b = 0 := by
  by_cases hw : w = 0
  · subst w
    by_cases hz : z = 0
    · subst z
      exact (axial_sum p n (add_neg_cancel u)).elim
    exact first_axial p n hz t
  by_cases hz : z = 0
  · subst z
    have p' : Three P (-(-u)) w := by rw [neg_neg]; exact p
    exact first_axial n p' hw (flip t)
  exact (skew_sum p n hw hz (add_neg_cancel u)).elim

end Reduce

end Upper

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
