module

import Cyc22DigitsLabelCentralFlatQuadSevenAlong
public import Cyc22PaleyEightNoSpareThreeCross

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

noncomputable section

namespace C22Incidence.EightField

namespace NoSpare

open CentralFold CentralFold.TripleJets

open CentralFold.QuadJets CentralFold.QuadJets.Seven.Exterior

namespace ThreeCut

open FiveCut FourCut

/-- Keep only the appended frequency's phase after paying the common
three-key factor on both sides. -/
abbrev strip (x : Quartet) (m : CentralFold.TripleJets.Labels) (v : F) :=
  termAt (datum (slots x)) (datum (border m v)) (v * mean (slots x))

theorem one_strip (x : Quartet) (m : CentralFold.TripleJets.Labels) (v : F) :
    rephased x (center3 m) (border m v) = Polynomial.C (weight m v) * strip x m v := by
  rw [rephased,mass_border,add_sub_cancel_left,balanced,strip,termAt,weight]
  ring

theorem two_strips (x y : Quartet) (m : CentralFold.TripleJets.Labels) (v w : F) :
    rephased x (center3 m) (border m v) * rephased y (center3 m) (border m w) =
    Polynomial.C (weight m v * weight m w) * (strip x m v * strip y m w) := by
  rw [one_strip,one_strip]
  conv_rhs => rw [map_mul]
  exact mul_mul_mul_comm (Polynomial.C (weight m v)) (strip x m v)
    (Polynomial.C (weight m w)) (strip y m w)

/-- Relative coefficients of a *product of minors*. Both use the same
complex character and the same lift for each row quartet. -/
abbrev Readings (x y : Quartet) (m : CentralFold.TripleJets.Labels) (v w : F) :=
  ∀ n, n ≤ 6 →
    (strip x m v * strip y m w).coeff n = (strip x m w * strip y m v).coeff n

variable {q : C22ProjectiveRoot} {x y : Quartet} {m : CentralFold.TripleJets.Labels} {v w : F}

theorem read_cross (hx : Separated x) (hy : Separated y)
    (hm : Clean m) (hv : v ∉ Sites m) (hw : w ∉ Sites m)
    (h : Cross q x y m v w) : Readings x y m v w := by
  have a := complete_gate q hx (center3 m)
  have b := complete_gate q hy (center3 m)
  have l := (a (border m v)).mul (b (border m w))
  have r := (a (border m w)).mul (b (border m v))
  have e := normalize_products (u := fee q x (center3 m))
    (t := fee q y (center3 m)) h
  unfold minor at e
  rw [e,two_strips] at l
  rw [two_strips,mul_comm (weight m w) (weight m v)] at r
  intro n hn
  have t := l.compare r hn
  rw [Polynomial.coeff_C_mul,Polynomial.coeff_C_mul] at t
  exact mul_left_cancel₀ (mul_ne_zero (live_weight hm hv) (live_weight hm hw)) t

theorem means_agree (h : Readings x y m v w) (e : v ≠ w) :
    mean (slots x) = mean (slots y) := by
  have a := h 1 (by decide)
  rw [Polynomial.mul_coeff_one (strip x m v) (strip y m w),
    Polynomial.mul_coeff_one (strip x m w) (strip y m v)] at a
  simp only [strip,term1,term0,one_mul,mul_one] at a
  apply mul_left_cancel₀ (sub_ne_zero.mpr e)
  linear_combination a

end ThreeCut

end NoSpare

end C22Incidence.EightField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
