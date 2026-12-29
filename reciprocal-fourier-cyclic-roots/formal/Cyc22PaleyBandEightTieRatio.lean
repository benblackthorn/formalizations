module

import Cyc22RestNonsquare
public import Cyc22PaleyBandEightTieModes

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.AdjFold.TwoDouble
  renaming tenth_power → power_ten

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace BandEight

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenFour

open BandSeven BandSeven.Single BandSeven.Single.Factor SevenField SevenSix SevenFive

variable {p b s a v w r f g k : F}

theorem squares_separate (hp : p ≠ 0) (v : F) : p^2+v^2 ≠ 0 := by
  intro he
  have hv : v ≠ 0 := by
    intro hz
    rw [hz,zero_pow (by decide : 2 ≠ 0),add_zero] at he
    exact pow_ne_zero 2 hp he
  have hu := congrArg (fun x : F => x^5) (eq_neg_of_add_eq_zero_left he)
  change (p^2)^5 = (-v^2)^5 at hu
  rw [show (p^2)^5=p^10 by ring,show (-v^2)^5= -(v^10) by ring,
    power_ten hp,power_ten hv] at hu
  exact (show (1:F) ≠ -1 by decide) hu

theorem row_center_relation (d : TopFive p b s a v w r f g)
    (h : Residues s a v w r f g k) (n : NewtonZero p b s a v w r) (hs : s ≠ 0) :
    6*k+s^2-5*p = 0 := by
  unfold NewtonZero at n
  apply mul_left_cancel₀ hs
  have char11 : (11 : F) = 0 := by decide
  linear_combination -2*n - 3*s*d.six - 3*d.five + 6*h.cubic -
    b*char11

theorem mixed_relation (d : TopFive p b s a v w r f g)
    (h : Residues s a v w r f g k) (hm : 6*k+s^2-5*p = 0) :
    (5*w+b)*s^2+(b-7*w)*p = 0 := by
  linear_combination 6*d.three - 6*s*h.square - 6*v*h.cubic + 3*w*d.six +
    6*k*d.five + (2*w+b)*hm

theorem nonzero_center (d : TopFive p b s a v w r f g)
    (m : Mode b p w k) (h : b ≠ 0) : s ≠ 0 := by
  intro hz
  have hh := d.five
  rw [hz] at hh
  rcases m with he|he|⟨he,_⟩ <;> rw [he] at hh
  · apply mul_ne_zero (show (7:F) ≠ 0 by decide) h
    linear_combination hh
  · apply mul_ne_zero (show (-5:F) ≠ 0 by decide) h
    linear_combination hh
  · apply mul_ne_zero (show (3:F) ≠ 0 by decide) h
    linear_combination hh

end SevenFour

end BandEight

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
