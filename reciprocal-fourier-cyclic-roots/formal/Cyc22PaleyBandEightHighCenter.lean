module

public import Cyc22PaleyBandEightHighMean

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenSix

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField

open Polynomial IntegralJet

open BandSeven.Parity

variable {p : Panel} {H : Keys} {u : IntegralDual p.points}
  {b : F[X]} {v : ↥H → F[X]} {A B C d : F}

/-- The obstruction at grade two uses two different frequency rows.
The nonzero quadratic coefficient is supplied on the actual frame. -/
theorem Inlet.holes_center (P : Inlet u H (dyad d) b v) (hc : Roots H A B C)
    (hd : d ≠ 0) (ha : Disjoint H (dyad d)) (hq : qa p ≠ 0) :
    A = 0 ∧ C = 0 := by
  have hs := P.center hc hd ha
  obtain ⟨a₁,a₂,_,h₃⟩ := factors p u
  have he := P.grade2 (r := 2) (by decide)
  have hf := P.grade2 (r := 3) (by decide)
  rw [show 2+1 = 3 from rfl,show 2+2 = 4 from rfl,P.third_one hc hd,a₂] at he
  rw [show 3+2 = 5 from rfl,P.fifth hc hd (j := 0) (by decide),
    P.third hc hd (j := 2) (by decide),P.low (r := 1) (j := 2) (by decide),
    a₁,hs,(h₃ hs).1] at hf
  have hw : A = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (show (4:F) ≠ 0 by decide) hq)
      (P.live hc hd ha))
    linear_combination A*he - hf
  exact ⟨hw,by rw [P.constant hc hd,hw,neg_zero,zero_mul]⟩

theorem Inlet.sixth (P : Inlet u H (dyad d) b v) (hc : Roots H 0 B 0)
    (hd : d ≠ 0) :
    mixAt (dyad d) b v 6 0 = (d^2-B)*mixAt (dyad d) b v 4 0 := by
  have he := recur hc hd b v 3 0
  rw [P.opposite hc hd] at he
  linear_combination he - d^2 * P.four hc hd

theorem Inlet.last (P : Inlet u H (dyad d) b v) (hc : Roots H 0 B 0)
    (hd : d ≠ 0) (ha : Disjoint H (dyad d)) :
    qb p = 0 ∨ d^2 + 4*B = 0 := by
  have hs := P.center hc hd ha
  obtain ⟨a₁,_,a₃,h₃⟩ := factors p u
  have he := P.grade3 (r := 1) (by decide)
  have hf := P.grade3 (r := 3) (by decide)
  rw [show 1+1 = 2 from rfl,show 1+2 = 3 from rfl,show 1+3 = 4 from rfl,
    amp_gap (by decide : 0 < 1) (show 1+1 < p.points.card by rw [p.card]; decide),
    P.third_one hc hd,a₃] at he
  rw [show 3+2 = 5 from rfl,show 3+3 = 6 from rfl,
    P.fifth hc hd (j := 1) (by decide),P.sixth hc hd,
    P.third hc hd (j := 3) (by decide),a₁,hs,(h₃ hs).2] at hf
  apply mul_eq_zero.mp
  apply mul_right_cancel₀ (P.live hc hd ha)
  have char11 : (11 : F) = 0 := by decide
  linear_combination hf + B*he +
    B * qb p * mixAt (dyad d) b v 4 0 * char11

end SevenSix

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
