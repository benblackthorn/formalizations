module

import Cyc22SixSingleCircle
public import Cyc22PaleySixFieldCommon
public import Cyc22PaleyFourPulses

public section

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne.SixSingle
  renaming wave_separates → capWave_injective

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

/-- Wave at an integer multiple of a residue. -/
@[expose] def rotor (q : C22ProjectiveRoot) (t j : F) : ℂ := capWave q (j*t)

/-- Difference of rotor values at opposite indices. -/
@[expose] def sine (q : C22ProjectiveRoot) (t j : F) : ℂ :=
  rotor q t j - rotor q t (-j)

theorem first_sine (q : C22ProjectiveRoot) {t : F} (ht : t ≠ 0) : sine q t 1 ≠ 0 := by
  intro h
  have he : (1:F)*t = (-1)*t := capWave_injective q (sub_eq_zero.mp h)
  exact (show (1:F) ≠ -1 by decide) (mul_right_cancel₀ ht he)

/-- Single scaled pulse with sine amplitude and compensating translation phase. -/
@[expose] def atom (q : C22ProjectiveRoot) (k l z d i j : F) : Signal :=
  fourPulse (k+i*l) (sine q (l*d) j * capWave q (-(z*(k+i*l))))

/-- Exact evaluation on the label z+rd, with its original phase prefactor. -/
theorem atom_wave (q : C22ProjectiveRoot) (k l z d i j r : F) :
    ft q (atom q k l z d i j) (z+r*d) =
      capWave q (r*d*k) * (rotor q (l*d) (j+r*i) - rotor q (l*d) (-j+r*i)) := by
  have he : -(z*(k+i*l))+(z+r*d)*(k+i*l) = r*d*k+r*i*(l*d) := by ring
  rw [atom,four_pulse_ft,mul_assoc,← capWave_add,he,capWave_add]
  simp only [sine,rotor,add_mul,capWave_add]
  ring

/-- Signed combination of atoms on the even row triple. -/
@[expose] def evenWord (q : C22ProjectiveRoot) (k l z d : F) : Signal :=
  atom q k l z d 4 5 - atom q k l z d 0 1 - atom q k l z d 5 4

/-- Signed combination of atoms on the odd row triple. -/
@[expose] def oddWord (q : C22ProjectiveRoot) (k l z d : F) : Signal :=
  atom q k l z d 1 4 - atom q k l z d 2 5 + atom q k l z d 6 1

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
