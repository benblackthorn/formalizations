module

public import Cyc22PaleyBandEightFifthGradeFour

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFive

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix

open Polynomial IntegralJet

variable {p : BandSeven.Parity.Panel} {h n : Three} {u : IntegralDual p.points}
  {b : F[X]} {v : ↥h.sites → F[X]}

theorem amp04 (p : BandSeven.Parity.Panel) (u : IntegralDual p.points) :
    amp u 0 4 = 6*(-qc p) := by
  have lo (n : ℕ) (hn : n < 4) :
      slot u 0 n = if (0:ℕ) = n then 1 else 0 :=
    slot_low (by rw [p.card]; decide) (by rw [p.card]; exact hn)
  have hs : slot u 0 4 = -qc p := by
    rw [show 4 = 0+4 from rfl,reduction]
    simp +decide [lo]
  unfold slot at hs
  rw [amp_eq (show 0 < p.points.card by rw [p.card]; decide)
    (by decide : 0+4 < 11),show 0+4 = 4 from rfl,hs]
  exact congrArg (· * (-qc p)) (by apply (div_eq_iff _).mpr <;> decide)

theorem r04 (P : Inlet u h.sites n.sites b v) (hs : h.total = 0) :
    mixAt n.sites b v 0 4 = 6*qc p*(b.coeff 0*flux h n 1) := by
  have he := grade4 P (r := 0) (by decide)
  rw [amp_gap (by decide : 0 < 1) (show 0+1 < p.points.card by rw [p.card]; decide),
    amp_gap (by decide : 0 < 2) (show 0+2 < p.points.card by rw [p.card]; decide),
    amp_gap (by decide : 0 < 3) (show 0+3 < p.points.card by rw [p.card]; decide),
    show 0+4 = 4 from rfl,fourth P hs (j := 0) (by decide),amp04] at he
  linear_combination he

theorem r14 (P : Inlet u h.sites n.sites b v) (hs : h.total = 0)
    (h₂ : flux h n 2 = 0) :
    mixAt n.sites b v 1 4 = 6*qb p*(b.coeff 1*flux h n 1) := by
  have he := grade4 P (r := 1) (by decide)
  rw [amp_gap (by decide : 0 < 1) (show 1+1 < p.points.card by rw [p.card]; decide),
    amp_gap (by decide : 0 < 2) (show 1+2 < p.points.card by rw [p.card]; decide),
    show 1+3 = 4 from rfl,show 1+4 = 5 from rfl,fourth P hs (j := 1) (by decide),
    fifth P hs (j := 0) (by decide),(factors p u).2.2.1,h₂] at he
  linear_combination he

end SevenFive

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
