module

public import Cyc22PaleyBandSixBalancedPeriods
public import Cyc22PaleyBandSixResidueLive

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

namespace Balanced

open Skew (node node_wave rot_mul rot_one)

/-- Even evaluation at triple scale less the even evaluation at unit scale. -/
@[expose] def weight (f : F → ℂ) (i : F) :=
  -(f ((-1)*i) + f (1*i)) + (f ((-3)*i) + f (3*i))

variable (q : C22ProjectiveRoot) (s k h d : F)

theorem weight_wave (a r i : F) :
    weight (rotor q a) i * rotor q a (r*i) =
      -(rotor q a ((r-1)*i) + rotor q a ((r+1)*i)) +
        (rotor q a ((r-3)*i) + rotor q a ((r+3)*i)) := by
  rw [weight,add_mul,neg_mul,add_mul,add_mul,rot_mul,rot_mul,rot_mul,rot_mul,
    show (-1)*i+r*i = (r-1)*i by ring,show 1*i+r*i = (r+1)*i by ring,
    show (-3)*i+r*i = (r-3)*i by ring,show 3*i+r*i = (r+3)*i by ring]

theorem weight_ne {a : F} (ha : a ≠ 0) : weight (rotor q a) 1 ≠ 0 := by
  have hi := Residues.phase_inj q ha
  have he : rotor q a (-3) ≠ rotor q a (-1) :=
    fun h => (show (-3:F) ≠ -1 by decide) (hi h)
  have hf : rotor q a 4 ≠ 1 := by
    rw [← rot_one q a]
    exact fun h => (show (4:F) ≠ 0 by decide) (hi h)
  have hw := mul_ne_zero (sub_ne_zero.mpr he) (sub_ne_zero.mpr (Ne.symm hf))
  rw [mul_sub,mul_one,sub_mul,rot_mul,rot_mul,
    show (-3:F)+4 = 1 by decide,show (-1:F)+4 = 3 by decide] at hw
  intro hz
  simp only [weight,mul_one] at hz
  apply hw
  linear_combination hz

/-- Node weighted by the balanced difference of rotor values. -/
@[expose] def pulseAt (i : F) := node q s k h i (weight (rotor q (h*d)) i)

/-- Sum of balanced pulses on the chosen residue directions. -/
@[expose] def voice :=
  pulseAt q s k h d 1 + pulseAt q s k h d 3 + pulseAt q s k h d 9 +
  pulseAt q s k h d 5 + pulseAt q s k h d 4

theorem voice_wave (r : F) :
    ft q (voice q s k h d) (k+r*d) =
      capWave q (r*d*s) * value (rotor q (h*d)) r := by
  simp only [voice,pulseAt,ft_add,Pi.add_apply,node_wave,weight_wave,value,Residues.period]
  ring

end Balanced

end BandSix

end

end Legendre.Kary.Signed.Cyclic22Shore.PhysicalArrangement.C22Incidence
