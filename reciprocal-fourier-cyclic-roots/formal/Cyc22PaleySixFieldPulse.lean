module

import Cyc22SevenActual
public import Cyc22PaleyFourPulses

public section

set_option autoImplicit false

namespace Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence

open scoped BigOperators
open Legendre.Kary.Signed.Laurent.FourierNewton

noncomputable section

open Legendre.Kary.Signed.C22PrimeNewton (F primeFact)

attribute [local instance] primeFact

namespace SixField

open Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence.SevenOne
  renaming wave_nat → pulse_pow

/-- Sum of point pulses with the prescribed amplitudes on successive sites. -/
@[expose] def pulseBank (n : ℕ) (a b c d e : ℂ) : Signal :=
  fourPulse 0 a + fourPulse 1 b + fourPulse 2 c + fourPulse n d + fourPulse 4 e

theorem pulse_read (q : C22ProjectiveRoot) (v : F) (n : ℕ) (a b c d e : ℂ) :
    ft q (pulseBank n a b c d e) v =
      a+b*capWave q v+c*capWave q v^2+d*capWave q v^n+e*capWave q v^4 := by
  have h₂ : capWave q (v*2) = capWave q v^2 := by simpa using pulse_pow q v 2
  have h₄ : capWave q (v*4) = capWave q v^4 := by simpa using pulse_pow q v 4
  simp only [pulseBank,ft_add,Pi.add_apply,four_pulse_ft,mul_zero,mul_one,capWave_zero,
    h₂,h₄,pulse_pow]

theorem pulse_support (n : ℕ) (a b c d e : ℂ) :
    Within {0,1,2,(n : F),4} (pulseBank n a b c d e) := by
  intro u hu
  by_contra hn
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn
  obtain ⟨h₀,h₁,h₂,hd,h₄⟩ := hn
  exact hu (by simp [pulseBank,fourPulse,SevenOne.point,h₀,h₁,h₂,hd,h₄])

end SixField

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
