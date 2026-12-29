module

public import Cyc22DigitsLabelCentralFlatQuadSevenSchurSixthFactor

import Mathlib.Tactic.IntervalCases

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

theorem det_schur (A B : Triple) {n : ℕ} (hn : n ≤ 6) :
    (reducedGrid A B).det.coeff n = schur A B n := by
  rw [small_get A B hn]
  interval_cases n
  · exact coefficient0 A B
  · exact coefficient1 A B
  · exact coefficient2 A B
  · exact coefficient3 A B
  · exact coefficient4 A B
  · exact coefficient5 A B
  exact coefficient6 A B

/-- The centered determinant with its actual ordered Vandermonde. -/
abbrev balanced (y : Quartet) (x : Row F) :=
  Polynomial.C (vand x) * packet (schur (datum (slots y)) (datum x))

theorem balanced_read (q : C22ProjectiveRoot) {y : Quartet} (hy : Separated y)
    (x : Row F) :
    Enc q ((patch q (centered x) (centered (slots y))).det *
      (lens q (translate y)).det) (balanced y x) := by
  have hm : mass (slots (translate y)) = 0 := by rw [translate_slots,centered_mass]
  have e := lens_det q (translate_ok hy) (centered x)
  rw [det_factor (centered_mass x) (translate_ok hy) hm,vand_center,translate_slots] at e
  refine e.congr ?_
  intro n hn
  rw [balanced,Polynomial.coeff_C_mul,Polynomial.coeff_C_mul,det_schur _ _ hn,
    packet_get _ hn]

/-- Remove the phase of the fixed frequency sum u, never that of
the new shared variables. -/
abbrev rephased (y : Quartet) (u : F) (x : Row F) :=
  exponential ((mass x-u) * mean (slots y)) * balanced y x

/-- Centered wave phase times the determinant of the translated lens. -/
abbrev fee (q : C22ProjectiveRoot) (y : Quartet) (u : F) :=
  capWave q (-(u * mean (slots y))) * (lens q (translate y)).det

theorem complete_gate (q : C22ProjectiveRoot) {y : Quartet} (hy : Separated y)
    (u : F) : Gate q (slots y) (fee q y u) (rephased y u) := by
  intro x
  have e : (patch q x (slots y)).det * fee q y u =
      capWave q ((mass x-u) * mean (slots y)) *
      ((patch q (centered x) (centered (slots y))).det * (lens q (translate y)).det) := by
    rw [center_patch,fee,sub_mul,sub_eq_add_neg,capWave_add]
    ring
  rw [e]
  exact (Enc.wave q _).mul (balanced_read q hy x)

theorem complete_back (q : C22ProjectiveRoot) {t : Quartet} (ht : Separated t)
    (u : F) :
    Gate q (-slots t) (fee q (opposite t) u) (rephased (opposite t) u) := by
  rw [← opposite_slots]
  exact complete_gate q (opposite_ok ht) u

end Exterior

end Seven

end QuadJets

end C22Incidence.CentralFold

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement
