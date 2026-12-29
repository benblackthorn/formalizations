module

public import Cyc22DigitsLabelCentralFlatQuadSevenCenteredJet

import Mathlib.Data.ZMod.Basic

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

namespace C22Incidence.CentralFold

namespace QuadJets

open TripleJets
open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)
attribute [local instance] primeFact

namespace Seven

namespace Exterior

open Sixth

/-- The frequency-dependent phase is restored after centering both
blocks. Only the reader determinant is constant across the sum. -/
abbrev gauged (y : Quartet) (x : Row F) :=
  exponential (mass x * mean (slots y)) * raw (translate y) (centered x)

theorem gauged_gate (q : C22ProjectiveRoot) {y : Quartet} (hy : Separated y) :
    Gate q (slots y) (lens q (translate y)).det (gauged y) := by
  intro x
  rw [center_patch,mul_assoc,← translate_slots]
  exact (Enc.wave q _).mul (lens_det q (translate_ok hy) _)

theorem exponential_jet (a : F) : Trio (exponential a) 1 a (a^2/2) := by
  unfold exponential
  constructor
  · rw [packet_get _ (by decide : 0 ≤ 6)]
    simp
  · rw [packet_get _ (by decide : 1 ≤ 6)]
    simp
  rw [packet_get _ (by decide : 2 ≤ 6)]
  norm_num [Nat.factorial]

theorem scale_pair (x y : F) :
    x^2/2 + y^2/2 + x*y = (x+y)^2/2 := by
  have h : (2:F) ≠ 0 := by decide
  field_simp
  ring

theorem gauged_jet {y : Quartet} (hy : Separated y) (x : Row F) :
    Trio (gauged y x) (vand x) (vand x * (mass x * mean (slots y)))
      (vand x * ((mass x * mean (slots y))^2/2 + 7*(datum (slots y)).q*(datum x).q)) := by
  have hm : mass (slots (translate y)) = 0 := by rw [translate_slots,centered_mass]
  have hu := centered_jet (centered_mass x) (translate_ok hy) hm
  rw [translate_slots,vand_center] at hu
  have he := (exponential_jet (mass x * mean (slots y))).mul hu
  unfold gauged raw datum
  convert he using 1 <;> ring

/-- Difference of two arguments weighted by the key totals. -/
abbrev line (Y T : Keys) (a b : F) := Low.total Y * a - Low.total T * b

/-- Quadratic expression weighted by the spreads of the two key sets. -/
abbrev curve (Y T : Keys) (a b c d : F) :=
  Low.spread Y * (4*c - a^2) + Low.spread T * (4*d - b^2) + 15 * (line Y T a b)^2

theorem four_center (x : Row F) :
    4*(datum x).q = 4*(moments x).q - (mass x)^2 := by
  simp only [centered,mean,mass,Fin.sum_univ_four]
  have h : (4:F) ≠ 0 := by decide
  field_simp
  ring

theorem Indexed.power_eq {y : Row F} {Y : Keys} (h : Indexed y Y) (hy : Y.card = 4) :
    (moments y).q = Low.second Y := by
  simp only [Low.second]
  rw [← h,Finset.sum_image (h.inj hy)]

theorem Indexed.four {y : Row F} {Y : Keys} (h : Indexed y Y) (hy : Y.card = 4) :
    4 * (datum y).q = Low.spread Y := by
  rw [four_center,h.power_eq hy,h.mass_eq hy,Low.spread]

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
