module

public import Cyc22PaleySixFieldAtom
public import Cyc22PaleySevenFourChecks

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SevenField.FourRow

open SixField

variable (q : C22ProjectiveRoot) (k l z d s : F)

/-- Point pulse at a scaled offset with translation phase removed. -/
@[expose] def bead (i : F) (a : ℂ) : Signal :=
  fourPulse (k+i*l) (a * capWave q (-(z*(k+i*l))))

theorem bead_wave (i : F) (a : ℂ) :
    ft q (bead q k l z i a) (z+s*d) = capWave q (s*d*k) * (a * SixField.rotor q (l*d) (s*i)) := by
  rw [bead,four_pulse_ft,mul_assoc,← capWave_add,
    show -(z*(k+i*l))+(z+s*d)*(k+i*l) = s*d*k+s*i*(l*d) by ring,capWave_add,SixField.rotor]
  ring

/-- Unit term minus the rotor contributions at the paired rim offsets. -/
@[expose] def rim (t : F) : ℂ := 1 - SixField.rotor q t 2 - SixField.rotor q t (-2)

/-- Rim expression augmented by the next pair of rotor terms. -/
@[expose] def belt (t : F) : ℂ := rim q t + SixField.rotor q t 4 + SixField.rotor q t (-4)

/-- Unit term plus a pair of rotor contributions. -/
@[expose] def hub (t : F) : ℂ :=
  1 + SixField.rotor q t 4 + SixField.rotor q t (-4) +
    SixField.rotor q t 8 + SixField.rotor q t (-8)

/-- First signal assembled from weighted pulses at the selected offsets. -/
@[expose] def firstWord : Signal :=
  bead q k l z 5 (rim q (l*d)) + bead q k l z (-5) (rim q (l*d)) +
    bead q k l z 3 (belt q (l*d)) + bead q k l z (-3) (belt q (l*d))

/-- Middle signal assembled from the central pulse and the hub weights. -/
@[expose] def middleWord : Signal :=
  bead q k l z 0 1 + bead q k l z 1 (hub q (l*d)) + bead q k l z (-1) (hub q (l*d))

theorem first_wave :
    ft q (firstWord q k l z d) (z+s*d) =
      capWave q (s*d*k)*firstScore (SixField.rotor q (l*d)) s := by
  simp only [firstWord,ft_add,Pi.add_apply,bead_wave,belt,rim,firstScore,bright,dark,readAt,
    SixField.rotor,add_mul,capWave_add]
  ring

theorem middle_wave :
    ft q (middleWord q k l z d) (z+s*d) =
      capWave q (s*d*k)*secondScore (SixField.rotor q (l*d)) s := by
  simp only [middleWord,ft_add,Pi.add_apply,bead_wave,hub,secondScore,smallWord,readAt,
    SixField.rotor,add_mul,mul_zero,zero_mul,capWave_add,capWave_zero]
  ring

end SevenField.FourRow

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
